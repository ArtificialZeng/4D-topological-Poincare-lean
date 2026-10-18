"""Git-backed scheduler. Agent output is a proposal, never a verification receipt."""
import contextlib
import datetime as dt
import fcntl
import hashlib
import json
import os
from pathlib import Path
import re
import signal
import subprocess
import sys
import time
import uuid

STATES = {'READY','CLAIMED','IN_PROGRESS','SUBMITTED','PEER_REVIEWED','VERIFIED',
          'MERGED','BLOCKED','RETRYABLE_ERROR','NEEDS_HUMAN'}
EDGES = {
 'BLOCKED': {'READY','SUBMITTED','NEEDS_HUMAN'},
 'READY': {'CLAIMED','BLOCKED','NEEDS_HUMAN'},
 'CLAIMED': {'IN_PROGRESS','RETRYABLE_ERROR','BLOCKED'},
 'IN_PROGRESS': {'SUBMITTED','RETRYABLE_ERROR','BLOCKED','NEEDS_HUMAN'},
 'SUBMITTED': {'PEER_REVIEWED','RETRYABLE_ERROR','BLOCKED','NEEDS_HUMAN'},
 'PEER_REVIEWED': {'VERIFIED','RETRYABLE_ERROR','BLOCKED','NEEDS_HUMAN'},
 'VERIFIED': {'MERGED','RETRYABLE_ERROR','BLOCKED','NEEDS_HUMAN'},
 'RETRYABLE_ERROR': {'READY','SUBMITTED','BLOCKED','NEEDS_HUMAN'},
 'MERGED': set(), 'NEEDS_HUMAN': set()}
SHA = re.compile(r'^[0-9a-f]{40}$')
ID = re.compile(r'^[A-Za-z][A-Za-z0-9_-]*$')

def now(): return dt.datetime.now(dt.timezone.utc).isoformat()
def digest(path): return hashlib.sha256(Path(path).read_bytes()).hexdigest()
def atomic(path, data):
    path=Path(path); path.parent.mkdir(parents=True,exist_ok=True)
    tmp=path.with_name(path.name+'.'+uuid.uuid4().hex+'.tmp')
    tmp.write_text(json.dumps(data,ensure_ascii=False,indent=2)+'\n')
    os.replace(tmp,path)
def git(root,*args,check=True):
    p=subprocess.run(['git',*args],cwd=root,text=True,capture_output=True,timeout=90)
    if check and p.returncode: raise RuntimeError(p.stderr.strip() or p.stdout.strip())
    return p.stdout.strip()
def safe_relative(p):
    v=Path(p)
    return bool(p) and not v.is_absolute() and '..' not in v.parts and '.git' not in v.parts
def overlaps(a,b):
    return any(x.rstrip('/')==y.rstrip('/') or x.startswith(y.rstrip('/')+'/') or
               y.startswith(x.rstrip('/')+'/') for x in a for y in b)
def transition(task,target,reason):
    old=task['state']
    if target not in EDGES.get(old,set()): raise ValueError(f'illegal state transition {old} -> {target}')
    task['state']=target; task['next_step']=reason; task['updated_at']=now()
    task.setdefault('history',[]).append({'from':old,'to':target,'reason':reason,'at':now()})
def ready(task,tasks):
    return bool(task.get('spec_approved')) and all(
        d in tasks and tasks[d]['state'] in {'VERIFIED','MERGED'} for d in task['dependencies'])
def parse_answer(raw):
    """Extract structured final output, never tool/quoted intermediate assertions."""
    candidates=[]
    try:
        d=json.loads(raw)
        if isinstance(d,dict):
            if 'verdict' in d or 'candidate_sha' in d or 'outcome' in d: return d
            if isinstance(d.get('result'),str): candidates.append(d['result'])
            if isinstance(d.get('structured_output'),dict): return d['structured_output']
    except ValueError: pass
    for line in raw.splitlines():
        try:
            d=json.loads(line); item=d.get('item',{})
            if d.get('type')=='item.completed' and item.get('type')=='agent_message': candidates.append(item.get('text',''))
            if d.get('type')=='result': candidates.append(d.get('result',''))
        except (ValueError,AttributeError): pass
    candidates.append(raw)
    for x in reversed(candidates):
        x=x.strip()
        if x.startswith('```'): x='\n'.join(x.splitlines()[1:-1])
        try:
            d=json.loads(x)
            if isinstance(d,dict): return d
        except ValueError: pass
    raise ValueError('No structured final result; ordinary prose cannot pass a gate')

class Engine:
    def __init__(self,config_path):
        self.config_path=Path(config_path).resolve(); self.cfg=json.loads(self.config_path.read_text())
        self.root=Path(self.cfg['root']).resolve()
        common=Path(git(self.root,'rev-parse','--git-common-dir'))
        self.common=(self.root/common).resolve() if not common.is_absolute() else common
        self.runtime=self.common/'proof-orchestrator'; self.runtime.mkdir(exist_ok=True)
        self.cfg['runtime_dir']=str(self.runtime)
        self.statepath=self.root/'coord/orchestrator/state.json'
        self.state=json.loads(self.statepath.read_text()) if self.statepath.exists() else {
            'version':1,'tasks':{},'jobs':{},'workers':{},'events':[], 'milestones':[],
            'human_reports':[], 'enabled':False,'daily_calls':{}}
        self.changed=False
    @contextlib.contextmanager
    def lock(self):
        with (self.runtime/'scheduler.lock').open('a+') as f:
            fcntl.flock(f,fcntl.LOCK_EX|fcntl.LOCK_NB)
            # Reload after locking: never replace another invocation's transitions.
            if self.statepath.exists(): self.state=json.loads(self.statepath.read_text())
            yield
    def event(self,kind,**data):
        self.state['events'].append({'at':now(),'kind':kind,**data}); self.changed=True
    def report(self,category,subject,detail):
        key=hashlib.sha256((category+subject).encode()).hexdigest()[:16]
        if any(x['id']==key for x in self.state['human_reports']): return
        rec={'id':key,'category':category,'subject':subject,'detail':detail,'at':now(),'status':'OPEN'}
        self.state['human_reports'].append(rec)
        atomic(self.root/f'coord/human/{key}.json',rec); self.event('human_escalation',**rec)
        if self.cfg.get('desktop_notifications') and sys.platform=='darwin':
            script='on run argv\ndisplay notification (item 2 of argv) with title (item 1 of argv)\nend run'
            subprocess.run(['/usr/bin/osascript','-e',script,'Freedman 4D: '+category,subject],
                           capture_output=True,timeout=10)
    def save(self,commit=True):
        if not self.changed: return
        self.state['updated_at']=now(); atomic(self.statepath,self.state)
        self.write_status()
        if commit:
            paths=['coord/orchestrator/state.json','coord/STATUS.md','coord/human',
                   'coord/orchestrator/receipts','coord/orchestrator/milestones','coord/handoffs/auto']
            paths=[p for p in paths if (self.root/p).exists()]
            # Never accidentally include somebody else's staged work.
            if git(self.root,'diff','--cached','--name-only'):
                raise RuntimeError('Foreign staged changes: journal saved, automatic commit refused')
            git(self.root,'add','--',*paths)
            if git(self.root,'diff','--cached','--name-only'):
                git(self.root,'-c','user.name=Proof orchestrator','-c','user.email=orchestrator@local.invalid',
                    'commit','-q','-m','coord: persist proof scheduler transitions and receipts')
        self.changed=False
    def handoff(self,t,stage,detail):
        p=self.root/'coord/handoffs/auto'/f"{t['id']}-{stage}.md"
        p.parent.mkdir(parents=True,exist_ok=True)
        p.write_text(f"# {t['id']} — {stage}\n\nOwner: {t['owner']}\n\nProof commit: `{t.get('candidate_sha')}`\n\n"
                     f"State: {t['state']}\n\n{detail}\n\n"
                     "Author, peer, kernel and integration statuses are separate. Original Poincaré theorem remains incomplete.\n")
        self.changed=True
    def write_status(self):
        rows=['# Freedman 4D orchestration status','',f'Updated: {now()}',
              f"Scheduler enabled: {self.state['enabled']}. Original theorem complete: **false**.",'',
              '| Worker | Availability | Reason |','|---|---|---|']
        for n,w in self.state['workers'].items(): rows.append(f"| {n} | {w.get('status','UNKNOWN')} | {w.get('reason','')} |")
        rows += ['', '| Task | Owner | State | Next step |','|---|---|---|---|']
        for t in self.state['tasks'].values(): rows.append(f"| {t['id']} | {t['owner']} | {t['state']} | {t.get('next_step','').replace('|','/')} |")
        rows+=['',f"Active jobs: {len(self.state['jobs'])}. Milestones: {len(self.state['milestones'])}.",
               '','L3 kernel closure and human expert semantic confirmation are separate fields.',
               'Full historical dependency caches are inherited, not freshly rebuilt by the scoped gate.',
               'CLI logs (local only): '+str(self.runtime),
               '','Human escalation reports:']
        rows += [f"- {r['category']}: {r['subject']} — {r['detail']}" for r in self.state['human_reports'] if r['status']=='OPEN'] or ['- None.']
        (self.root/'coord/STATUS.md').write_text('\n'.join(rows)+'\n')
    def add_task(self,t):
        t=dict(t)
        for k in ['id','owner','theorem_statement','mathematical_source','dependencies','allowed_paths','sources','state']:
            if k not in t: raise ValueError('missing task field '+k)
        if not ID.fullmatch(t['id']) or t['owner'] not in {'codex','claude'}: raise ValueError('bad id/owner')
        if t['id'] in self.state['tasks']: raise ValueError('duplicate task')
        if t['state'] not in STATES or not all(safe_relative(p) for p in t['allowed_paths']+t['sources']): raise ValueError('bad state/path')
        if not t['theorem_statement'].strip() or not t['mathematical_source'].strip(): raise ValueError('empty specification')
        def reaches(current,target,seen):
            if current==target: return True
            if current in seen: return False
            seen.add(current)
            return any(reaches(d,target,seen) for d in self.state['tasks'].get(current,{}).get('dependencies',[]))
        if any(reaches(d,t['id'],set()) for d in t['dependencies']): raise ValueError('Cyclic proof dependency')
        t.setdefault('attempts',{});t.setdefault('history',[]);t.setdefault('spec_approved',False)
        if t['state']=='READY' and not ready(t,self.state['tasks']): raise ValueError('unverified dependencies')
        self.state['tasks'][t['id']]=t;self.event('task_registered',task=t['id'])
    def preflight(self):
        if git(self.root,'branch','--show-current')!='integration': raise RuntimeError('Scheduler must own integration worktree')
        locations=[Path(c['worktree']).resolve() for c in self.cfg['agents'].values()]
        if self.root in locations or len(set(locations))!=len(locations): raise RuntimeError('Worker directories must be distinct and separate from integration')
        for agent,c in self.cfg['agents'].items():
            w=Path(c['worktree'])
            if not w.exists(): raise RuntimeError('Missing dedicated automatic worktree '+str(w))
            common=Path(git(w,'rev-parse','--git-common-dir')); common=(w/common).resolve() if not common.is_absolute() else common
            if common!=self.common: raise RuntimeError('Worker uses different Git repository')
            if git(w,'branch','--show-current')!=c['branch']: raise RuntimeError('Wrong worker branch')
    def probe(self):
        from .workers import capability_probe
        for a in self.cfg['agents']:
            p=capability_probe(a,self.cfg)
            self.state['workers'][a]={'status':'PROBE_REQUIRED' if p.get('available') else 'PAUSED',
                                      'reason':p.get('reason','Model access must be tested'), 'capability':p,'checked_at':now()}
        self.event('capability_checked')
    def worker_available(self,a):
        return self.state['workers'].get(a,{}).get('status')=='AVAILABLE'
    def busy(self,a): return any(j.get('agent')==a for j in self.state['jobs'].values())
    def quota_ok(self,a):
        day=now()[:10]; return self.state['daily_calls'].get(day,{}).get(a,0)<self.cfg['daily_calls_per_worker']
    def prepare_worktree(self,a,task,kind):
        w=Path(self.cfg['agents'][a]['worktree'])
        dirty=git(w,'status','--porcelain')
        if dirty:
            if kind in {'review','diagnostic'}: return w  # read only; immutable review still uses git show
            paths=set(git(w,'diff','--name-only','HEAD','--').splitlines())
            paths.update(git(w,'ls-files','--others','--exclude-standard').splitlines())
            if task.get('attempts',{}).get('proof',0)>0 and paths and all(overlaps([p],task['allowed_paths']) for p in paths):
                return w  # same task resumes its own preserved scoped work; no checkout/reset
            raise RuntimeError('Automatic worktree dirty; preserve edits and diagnose')
        # A prior worker commit need not be an ancestor of integration. No reset or forced branch move.
        base=git(self.root,'rev-parse','HEAD')
        if kind=='proof' and task.get('candidate_sha'): base=task['candidate_sha']
        head=git(w,'rev-parse','HEAD')
        if head!=base:
            p=subprocess.run(['git','merge-base','--is-ancestor',head,base],cwd=w,capture_output=True)
            if p.returncode==0: git(w,'merge','--ff-only',base)
            elif kind=='proof':
                # Keep all commits, only a conflict-free merge in this dedicated worker tree.
                raise RuntimeError('Worker branch diverged; diagnostic integration required, no reset')
        return w
    def prompt(self,t,kind,a):
        common=('You are an equal core proof engineer, not a subordinate. Obey AGENTS.md, CLAUDE.md and '
                'docs/GOAL_AND_RULES.md. Work only in this dedicated automatic worktree. Never touch other '
                'worktrees or desktop sessions, change permissions, push, reset --hard, clean -fd, or use '
                'paid APIs/account switching. No sorry/admit/axiom/unsafe shortcuts. Ordinary failure is a '
                'recorded outcome, never proof. Return one final JSON object, no markdown.\n')
        if kind=='diagnostic':
            return common+'''Read the failed task and its Git evidence. Do not edit files or change its theorem.
Return {"outcome":"DIAGNOSED", "reason":"root cause with evidence", "next_step":"bounded repair or independent alternative",
"safe_to_retry_same_spec":false,"needs_human":false,"category":"C"}. Set safe_to_retry_same_spec true only for a concrete
new bounded repair preserving the exact task specification and write scope. Set needs_human true only if the documented independent attempts are exhausted,
a major specification is false, or an actual safety/resource issue exists.\n'''+json.dumps(t,ensure_ascii=False)
        if kind=='review':
            return common+f'''Reciprocal mathematical review of {t['id']} authored by {t['owner']}.
Read immutable commit {t['candidate_sha']} using git show, its task contract, exact theorem, sources,
dependency provenance and proof body. Do not modify files. Check hidden assumptions, vacuity, consumer
alignment and original mathematical meaning. Existing author compilation is not peer acceptance.
Fresh Lean gate is run separately by the orchestrator. Return
{{"verdict":"PASS or FAIL or BLOCKED", "candidate_sha":"{t['candidate_sha']}",
"reviewer":"{a}", "semantic_checked":true, "reason":"specific evidence and limitations",
"issues":[], "spec_change_required":false}}.
Task:\n'''+json.dumps(t,ensure_ascii=False)
        return common+'''Implement the precise task below within allowed_paths only. Read other branch handoffs
first; do not duplicate their in-progress files. You own mathematical design within the agreed contract.
Run actual Lean and all-owned audit via tools/lean_check.py. Commit only scoped code/evidence with your
own machine attribution, then a handoff referring to proof SHA. No integration edits. If permissions
prevent commit or tools, report it; do not bypass them. A spec change must be proposed, not silently used.
Return {"outcome":"SUBMITTED or BLOCKED", "candidate_sha":"40hex if submitted",
"base_sha":"parent before your proof commit", "reason":"...", "next_step":"..."}.
Do not include unrelated commits in the proof commit.\nTask:\n'''+json.dumps(t,ensure_ascii=False)
    def launch(self,t,kind,a):
        if self.busy(a) or not self.quota_ok(a): return False
        if len(self.state['jobs'])>=self.cfg['max_concurrency']: return False
        for j in self.state['jobs'].values():
            other=self.state['tasks'][j['task']]
            if kind=='proof' and j['kind']=='proof' and overlaps(t['allowed_paths'],other['allowed_paths']): return False
        w=self.prepare_worktree(a,t,kind)
        jobid=t['id']+'-'+kind+'-'+uuid.uuid4().hex[:10]; out=self.runtime/'jobs'/jobid;out.mkdir(parents=True)
        (out/'prompt.txt').write_text(self.prompt(t,kind,a))
        job={'id':jobid,'task':t['id'],'kind':kind,'agent':a,'cwd':str(w),'out':str(out),'created':now(),
             'candidate_sha':t.get('candidate_sha'),'start_head':git(w,'rev-parse','HEAD'),
             'deadline':time.time()+self.cfg['worker_timeout_seconds']+60}
        atomic(out/'job.json',job)
        # Persist the lease before spawning. A crash cannot silently lose an active job.
        self.state['jobs'][jobid]=job
        day=now()[:10]; bucket=self.state['daily_calls'].setdefault(day,{})
        bucket[a]=bucket.get(a,0)+1
        if kind in {'proof','diagnostic'}:
            transition(t,'CLAIMED','Automatic isolated worker lease acquired')
            transition(t,'IN_PROGRESS','Bounded worker lease persisted before spawn')
        self.event('job_leased',task=t['id'],job=jobid)
        self.save()
        argv=[sys.executable,str(self.root/'tools/orchestrate.py'),'--config',str(self.config_path),'run-job',jobid]
        with (out/'runner.log').open('w') as f:
            p=subprocess.Popen(argv,stdin=subprocess.DEVNULL,stdout=f,stderr=f,start_new_session=True)
        job['pid']=p.pid;self.state['jobs'][jobid]=job
        self.event('job_started',task=t['id'],job=jobid,agent=a,job_kind=kind)
        return True
    def failure(self,t,kind,reason,classification='error'):
        key=kind; n=t['attempts'].get(key,0)+1;t['attempts'][key]=n
        if n>=self.cfg['max_attempts']:
            if t['state']!='BLOCKED': transition(t,'BLOCKED','Retry limit reached; diagnostic queued')
            if not t.get('diagnostic_only'): self.diagnostic(t,reason)
        else:
            transition(t,'RETRYABLE_ERROR',reason)
            t['retry_after']=time.time()+self.cfg['retry_backoff_seconds']*n
            t['retry_stage']=kind
        self.event('job_failed',task=t['id'],stage=kind,reason=reason,classification=classification)
    def diagnostic(self,t,reason):
        did='DIAG-'+t['id']
        if did not in self.state['tasks']:
            self.add_task({'id':did,'owner':t['owner'],'state':'BLOCKED','spec_approved':False,
                'theorem_statement':'Diagnose repeated failure without changing mathematical specification: '+t['id'],
                'mathematical_source':t['mathematical_source'],'dependencies':[], 'allowed_paths':['coord/diagnostics/'+did],
                'sources':[], 'kind':'diagnostic','parent_task':t['id'],'next_step':reason,
                'diagnostic_only':True})
            d=self.state['tasks'][did];d['spec_approved']=True
            transition(d,'READY','One bounded diagnostic; no mathematical acceptance or milestone')
    def complete_jobs(self):
        for jid,j in list(self.state['jobs'].items()):
            result=Path(j['out'])/'result.json'
            if not result.exists():
                # The runner itself bounds all children. Do not signal a possibly reused PID on restart.
                if time.time()>j['deadline']:
                    self.report('D','Unresolved worker lease '+jid,'No completion receipt after deadline; preserve worktree and verify process identity before restarting.')
                continue
            r=json.loads(result.read_text());t=self.state['tasks'][j['task']]
            del self.state['jobs'][jid];self.changed=True
            cls=r.get('classification','error')
            if cls in {'auth','quota','permission','model','authentication','authentication_required','quota_exhausted','permission_denied','model_unavailable'}:
                self.state['workers'][j['agent']]['status']='PAUSED'
                self.state['workers'][j['agent']]['reason']=cls
                self.failure(t,j['kind'],'Worker paused: '+cls,cls);continue
            if r.get('exit_code')!=0 or cls!='success':
                self.failure(t,j['kind'],r.get('error',cls),cls);continue
            try:
                answer=r['answer']
                if j['kind']=='diagnostic':
                    if answer.get('outcome')!='DIAGNOSED': raise ValueError('Invalid diagnostic result')
                    transition(t,'BLOCKED','Diagnostic completed; no proof result claimed')
                    t['diagnosis']=answer
                    parent=self.state['tasks'][t['parent_task']];parent['diagnosis']=answer
                    if answer.get('needs_human'):
                        self.report(answer.get('category','C'),parent['id'],answer.get('reason',''))
                    else:
                        parent['next_step']=answer.get('next_step','Review diagnostic findings')
                        if answer.get('safe_to_retry_same_spec') is True and not parent.get('diagnostic_retry_used') and ready(parent,self.state['tasks']):
                            parent['diagnostic_retry_used']=True;parent['attempts']['proof']=0
                            transition(parent,'READY','One independently diagnosed repair round under the unchanged contract')
                    atomic(self.root/f'coord/orchestrator/receipts/{jid}.json',answer)
                elif j['kind']=='review':
                    if answer.get('candidate_sha')!=j['candidate_sha'] or answer.get('reviewer')!=j['agent']: raise ValueError('Wrong review identity/SHA')
                    if answer.get('spec_change_required'):
                        transition(t,'NEEDS_HUMAN','Major theorem specification challenged by peer')
                        self.report('B',t['id'],answer.get('reason','Specification dispute'));continue
                    if answer.get('verdict')!='PASS' or answer.get('semantic_checked') is not True:
                        self.failure(t,'proof','Peer review: '+answer.get('reason','not accepted'))
                        t['peer_feedback']=answer;continue
                    answer['runner_job']=jid;answer['status']='PASS';answer['owner']=t['owner'];t['review']=answer
                    atomic(self.root/f'coord/orchestrator/receipts/{jid}.json',answer)
                    transition(t,'PEER_REVIEWED','Opposite engineer accepted exact committed statement and proof')
                    self.handoff(t,'peer-review',f"Reviewer: {j['agent']}\n\n{answer.get('reason','')}\n\nKernel gate: pending independent execution.")
                else:
                    if answer.get('outcome')!='SUBMITTED':
                        transition(t,'BLOCKED',answer.get('reason','Worker could not complete exact contract'))
                        t['next_step']=answer.get('next_step',t['next_step']);continue
                    sha=answer.get('candidate_sha','');base=answer.get('base_sha','')
                    if not SHA.fullmatch(sha) or not SHA.fullmatch(base): raise ValueError('Missing exact committed proof SHA')
                    if base!=j['start_head']: raise ValueError('Submission base differs from the scheduler-owned starting commit')
                    if git(j['cwd'],'rev-parse',sha)!=sha: raise ValueError('Unknown candidate')
                    t['candidate_sha']=sha;t['base_sha']=base
                    t['sources']=[p for p in git(j['cwd'],'diff','--name-only',base,sha,'--').splitlines() if p.endswith('.lean')]
                    t.pop('review',None);t.pop('validation',None)
                    transition(t,'SUBMITTED','Committed proof submitted for opposite-agent semantic review')
                self.event('job_completed',task=t['id'],job=jid)
            except (ValueError,KeyError) as ex: self.failure(t,j['kind'],str(ex))
    def validate_and_merge(self,t):
        from .validation import run_lean_gate,validate_candidate,probe_cherry_pick
        if not ready(t,self.state['tasks']):
            transition(t,'BLOCKED','Peer checked, but prerequisite acceptance still open');self.changed=True;return
        candidate=t['candidate_sha']
        receipt=t['validation'] if t['state']=='VERIFIED' else run_lean_gate(str(self.root),candidate,t,self.cfg)
        if any('Resource budget' in str(x) for x in receipt.get('errors',[])):
            transition(t,'BLOCKED','Verification resource budget reached')
            self.report('E','Verification resource budget',str(receipt.get('errors')));return
        check=validate_candidate(str(self.root),candidate,t['base_sha'],t['allowed_paths'],t['review'],receipt,t['owner'])
        t['validation']=receipt
        atomic(self.root/f"coord/orchestrator/receipts/{t['id']}-kernel.json",receipt)
        if check.get('status')!='PASS': self.failure(t,'proof',json.dumps(check));return
        if t['state']!='VERIFIED':
            transition(t,'VERIFIED','Exact SHA passed independent Lean kernel/all-owned and semantic gates')
            self.event('verified',task=t['id'],candidate_sha=candidate)
        self.save()  # durable boundary before any merge operation
        before=git(self.root,'rev-parse','HEAD')
        if git(self.root,'status','--porcelain'):
            transition(t,'BLOCKED','Integration worktree has unrelated modifications; no merge');self.changed=True;return
        assembled=probe_cherry_pick(str(self.root),candidate,t['base_sha'],self.cfg)
        if assembled.get('status')!='PASS':
            transition(t,'BLOCKED','Integration conflict preserved in isolated probe');t['merge_probe']=assembled;self.changed=True;return
        merged_sha=assembled['assembled_sha']
        union_task={**t,'candidate_sha':merged_sha,'base_sha':before}
        union=run_lean_gate(str(self.root),merged_sha,union_task,self.cfg)
        if union.get('status')!='PASS':
            transition(t,'BLOCKED','Assembled integration kernel gate failed');t['union_validation']=union;self.changed=True;return
        if git(self.root,'rev-parse','HEAD')!=before or git(self.root,'status','--porcelain'):
            transition(t,'BLOCKED','Integration advanced during gate; retry without overwrite');self.changed=True;return
        git(self.root,'merge','--ff-only',merged_sha)
        transition(t,'MERGED','Conflict-free exact assembled tree passed kernel gate and fast-forwarded')
        t['integration_sha']=merged_sha;t['union_validation']=union
        level=t.get('milestone_level','L1')
        # L3 is unavailable until complete dependency provenance is independently audited.
        if level=='L3' and not (t.get('dependency_closure_complete') and receipt.get('dependency_closure_complete')): level='L2'
        m={'task':t['id'],'level':level,'candidate_sha':candidate,'integration_sha':merged_sha,
           'peer_review':t['review'],'kernel_verified':True,'human_expert_semantic_confirmation':False,
           'original_theorem_complete':False,'at':now()}
        self.state['milestones'].append(m);atomic(self.root/f"coord/orchestrator/milestones/{t['id']}.json",m)
        self.handoff(t,'merged',f"Integration commit: `{merged_sha}`\n\nKernel and all-owned axiom checks: PASS on candidate and assembled commit.\n\nMilestone: {level}. Human expert semantic confirmation: not recorded.")
        self.event('merged',task=t['id'],sha=merged_sha,level=level)
    def tick(self):
        self.preflight();self.complete_jobs()
        if (self.runtime/'pause-request').exists() and self.state['enabled']:
            self.state['enabled']=False;self.event('scheduler_draining')
        if not self.state['enabled']: self.save();return
        for t in list(self.state['tasks'].values()):
            if t['state']=='RETRYABLE_ERROR' and time.time()>=t.get('retry_after',0):
                target='SUBMITTED' if t.get('retry_stage')=='review' else 'READY'
                if target=='READY' and not ready(t,self.state['tasks']): target='BLOCKED'
                transition(t,target,'Bounded retry backoff elapsed');self.changed=True
            if t['state']=='BLOCKED' and t.get('auto_unblock') and ready(t,self.state['tasks']):
                transition(t,'SUBMITTED' if t.get('candidate_sha') else 'READY','Prerequisite gates closed');self.changed=True
            if t['state'] in {'PEER_REVIEWED','VERIFIED'}: self.validate_and_merge(t)
        self.save()
        for t in list(self.state['tasks'].values()):
            if any(j['task']==t['id'] for j in self.state['jobs'].values()): continue
            if t['state']=='SUBMITTED': a='claude' if t['owner']=='codex' else 'codex';kind='review'
            elif t['state']=='READY' and ready(t,self.state['tasks']): a=t['owner'];kind='diagnostic' if t.get('diagnostic_only') else 'proof'
            else: continue
            if not self.worker_available(a): continue
            try: self.launch(t,kind,a)
            except RuntimeError as ex:
                transition(t,'BLOCKED',str(ex));self.event('dispatch_blocked',task=t['id'],reason=str(ex))
        self.save()

def run_job(engine,jid):
    from .workers import build_command,run_bounded,capability_probe
    if not ID.fullmatch(jid): raise ValueError('unsafe job id')
    out=engine.runtime/'jobs'/jid;j=json.loads((out/'job.json').read_text())
    # A lifetime lock, distinct from scheduler transitions, survives scheduler restarts.
    with (engine.runtime/(j['agent']+'.lock')).open('a+') as lock:
        fcntl.flock(lock,fcntl.LOCK_EX|fcntl.LOCK_NB)
        capability=capability_probe(j['agent'],engine.cfg)
        if not capability.get('available'):
            atomic(out/'result.json',{'exit_code':1,'classification':'authentication_required',
                                     'error':capability.get('reason'),'capability':capability})
            return
        final=out/'final.json'
        argv=build_command(j['agent'],engine.cfg,out/'prompt.txt',final,mode=j['kind'])
        r=run_bounded(argv,j['cwd'],out,engine.cfg['worker_timeout_seconds'])
        try:
            raw=final.read_text() if final.exists() else Path(r.get('stdout_path',out/'stdout.log')).read_text()
            r['answer']=parse_answer(raw)
        except Exception as ex: r['answer_parse_error']=str(ex)
        atomic(out/'result.json',r)
