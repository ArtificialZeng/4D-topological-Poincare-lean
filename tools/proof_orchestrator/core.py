"""Git-backed scheduler. Agent output is a proposal, never a verification receipt."""
import contextlib
import copy
import datetime as dt
import fcntl
import hashlib
import json
import os
from pathlib import Path
import re
import signal
import stat
import subprocess
import sys
import time
import uuid

STATES = {'READY','CLAIMED','IN_PROGRESS','SUBMITTED','PEER_REVIEWED','VERIFIED',
          'MERGED','BLOCKED','RETRYABLE_ERROR','NEEDS_HUMAN'}
EDGES = {
 'BLOCKED': {'READY','SUBMITTED','PEER_REVIEWED','NEEDS_HUMAN'},
 'READY': {'CLAIMED','BLOCKED','NEEDS_HUMAN'},
 'CLAIMED': {'IN_PROGRESS','RETRYABLE_ERROR','BLOCKED'},
 'IN_PROGRESS': {'SUBMITTED','RETRYABLE_ERROR','BLOCKED','NEEDS_HUMAN'},
 'SUBMITTED': {'READY','PEER_REVIEWED','RETRYABLE_ERROR','BLOCKED','NEEDS_HUMAN'},
 'PEER_REVIEWED': {'VERIFIED','RETRYABLE_ERROR','BLOCKED','NEEDS_HUMAN'},
 'VERIFIED': {'MERGED','RETRYABLE_ERROR','BLOCKED','NEEDS_HUMAN'},
 'RETRYABLE_ERROR': {'READY','SUBMITTED','BLOCKED','NEEDS_HUMAN'},
 'MERGED': set(), 'NEEDS_HUMAN': set()}
SHA = re.compile(r'^[0-9a-f]{40}$')
ID = re.compile(r'^[A-Za-z][A-Za-z0-9_-]*$')
REGISTER_STATES = {'BLOCKED', 'READY', 'SUBMITTED'}
ACCEPTANCE_FIELDS = {'review', 'validation', 'union_validation', 'acceptance',
                     'acceptance_receipt', 'integration_sha', 'migration'}
CONTRACT_FIELDS = ('id', 'owner', 'theorem_statement', 'mathematical_source',
                   'dependencies', 'allowed_paths', 'sources', 'environment',
                   'contract', 'contract_sha256', 'theorem_declaration', 'exact_lean_statement',
                   'submission_kind', 'proposal_sources', 'desired_sources')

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
    def normalized(p):
        p=p.rstrip('/')
        return p[:-3].rstrip('/') if p.endswith('/**') else p
    return any(x==y or x.startswith(y+'/') or y.startswith(x+'/')
               for x in map(normalized,a) for y in map(normalized,b))
def transition(task,target,reason):
    old=task['state']
    if target not in EDGES.get(old,set()): raise ValueError(f'illegal state transition {old} -> {target}')
    task['state']=target; task['next_step']=reason; task['updated_at']=now()
    task.setdefault('history',[]).append({'from':old,'to':target,'reason':reason,'at':now()})
def _json_digest(value):
    return hashlib.sha256(json.dumps(value, sort_keys=True, ensure_ascii=False,
                                     separators=(',', ':')).encode()).hexdigest()

def contract_digest(task):
    payload={key: task.get(key) for key in CONTRACT_FIELDS}
    # Preserve every old unkeyed acceptance digest exactly.
    if task.get('obligation_key') is not None: payload['obligation_key']=task['obligation_key']
    return _json_digest(payload)

def _read_bound(path, sha256, parent):
    from .validation import _no_symlink
    path, parent = Path(path), Path(parent)
    if not path.is_absolute() or not isinstance(sha256, str) or not re.fullmatch('[0-9a-f]{64}', sha256):
        raise ValueError('Missing exact acceptance artifact hash')
    _no_symlink(path, parent)
    payload = path.read_bytes()
    if hashlib.sha256(payload).hexdigest() != sha256:
        raise ValueError('Acceptance artifact hash mismatch')
    value = json.loads(payload)
    if not isinstance(value, dict): raise ValueError('Malformed acceptance artifact')
    return value

def _kernel_binding(receipt, candidate, base, runtime):
    if not isinstance(receipt, dict): return False
    payload = _read_bound(receipt.get('receipt_path', ''), receipt.get('receipt_sha256'), runtime)
    claimed = {k:v for k,v in receipt.items() if k not in {'receipt_path', 'receipt_sha256'}}
    schema_ok = (payload.get('schema') == 'proof-orchestrator/lean-gate/v1'
                 or (payload.get('schema') == 'proof-orchestrator/lean-gate/v2'
                     and payload.get('backend') == 'git_blob_snapshot'
                     and payload.get('source_compiled_from_git_snapshot') is True
                     and payload.get('snapshot_verified_after') is True))
    return (payload == claimed and schema_ok
            and payload.get('status') == 'PASS' and payload.get('candidate_sha') == candidate
            and payload.get('base_sha') == base and payload.get('kernel', {}).get('status') == 'PASS'
            and payload.get('axioms', {}).get('all_owned') is True
            and payload.get('axioms', {}).get('safety_checked') is True)

def _accepted(task, runtime):
    """Read an acceptance issued by the trusted gate path, never a state label."""
    if runtime is None or task.get('state') not in {'VERIFIED', 'MERGED'}: return False
    if task.get('development_holds',{}).get(task.get('id'),{}).get(task.get('candidate_sha')):
        return False
    candidate, base = task.get('candidate_sha', ''), task.get('base_sha', '')
    if not isinstance(candidate, str) or not SHA.fullmatch(candidate) or not isinstance(base, str) or not SHA.fullmatch(base):
        return False
    anchor = task.get('acceptance', {})
    payload = _read_bound(anchor.get('path', ''), anchor.get('sha256'), Path(runtime) / 'acceptances')
    if (payload.get('schema') != 'proof-orchestrator/acceptance/v1'
        or payload.get('task_id') != task.get('id') or payload.get('owner') != task.get('owner')
        or payload.get('candidate_sha') != candidate or payload.get('base_sha') != base
        or payload.get('accepted_state') != task.get('state')
        or payload.get('contract_sha256') != contract_digest(task)
        or task.get('spec_approved') is not True): return False
    review = task.get('review', {})
    if (review.get('status') != 'PASS' or review.get('candidate_sha') != candidate
        or review.get('owner') != task.get('owner') or review.get('semantic_checked') is not True
        or review.get('reviewer') not in {'codex', 'claude'}
        or review.get('reviewer') == task.get('owner')
        or payload.get('review_sha256') != _json_digest(review)): return False
    kernel = task.get('validation', {})
    if (payload.get('kernel_receipt_sha256') != kernel.get('receipt_sha256')
        or not _kernel_binding(kernel, candidate, base, runtime)): return False
    if task.get('state') == 'MERGED':
        integration = task.get('integration_sha', '')
        union = task.get('union_validation', {})
        if (not isinstance(integration, str) or not SHA.fullmatch(integration)
            or payload.get('integration_sha') != integration
            or payload.get('union_receipt_sha256') != union.get('receipt_sha256')
            or not _kernel_binding(union, integration, union.get('base_sha'), runtime)): return False
    return True

def ready(task, tasks, runtime=None):
    """A trusted runtime is mandatory to resolve any accepted prerequisite.

    Old journals with bare VERIFIED/MERGED labels fail closed until the explicit
    receipt-checked migration path seals them. This does not reclassify proofs.
    """
    if task.get('spec_approved') is not True or not isinstance(task.get('dependencies'), list): return False
    checked, active = set(), set()
    def visit(name):
        if name in active or name not in tasks: return False
        if name in checked: return True
        node = tasks[name]
        if not _accepted(node, runtime): return False
        active.add(name)
        deps = node.get('dependencies', [])
        if not isinstance(deps, list) or not all(visit(d) for d in deps): return False
        payload = _read_bound(node['acceptance']['path'], node['acceptance']['sha256'], Path(runtime) / 'acceptances')
        expected = [{'id': d, 'candidate_sha': tasks[d].get('candidate_sha'),
                     'acceptance_sha256': tasks[d].get('acceptance', {}).get('sha256')} for d in deps]
        if payload.get('dependencies') != expected: return False
        active.remove(name); checked.add(name); return True
    try:
        return all(isinstance(d, str) and visit(d) for d in task['dependencies'])
    except (OSError, ValueError, TypeError, KeyError, AttributeError):
        return False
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
            if isinstance(d,dict) and any(k in d for k in ('verdict','candidate_sha','outcome')):
                return d
        except ValueError: pass
    raise ValueError('No structured final result; ordinary prose cannot pass a gate')

def worker_slots(config, agent):
    """Execution slots share one engineer identity, quota and task registry."""
    primary = config['agents'][agent]
    result = {agent: primary}
    for slot in config.get('codex_slots', []) if agent == 'codex' else []:
        ident = slot.get('id', '')
        if (not re.fullmatch(r'codex-[a-z0-9]+', ident) or ident in result
                or set(slot) != {'id', 'worktree', 'branch'}):
            raise ValueError('Invalid or duplicate Codex execution slot')
        result[ident] = {**primary, 'worktree': slot['worktree'], 'branch': slot['branch']}
    return result


def slot_config(config, agent, slot):
    """A slot may change only its directory/branch, never model/auth/permissions."""
    selected = worker_slots(config, agent).get(slot)
    if selected is None:
        raise ValueError('Unconfigured worker slot')
    return {**config, 'agents': {**config['agents'], agent: selected}}


class Engine:
    def __init__(self,config_path):
        self.config_path=Path(config_path).resolve(); self.cfg=json.loads(self.config_path.read_text())
        self.root=Path(self.cfg['root']).resolve()
        common=Path(git(self.root,'rev-parse','--git-common-dir'))
        self.common=(self.root/common).resolve() if not common.is_absolute() else common
        self.cfg['git_common_dir']=str(self.common)
        self.runtime=self.common/'proof-orchestrator'; self.runtime.mkdir(exist_ok=True)
        self.cfg['runtime_dir']=str(self.runtime)
        self.statepath=self.root/'coord/orchestrator/state.json'
        self.state=json.loads(self.statepath.read_text()) if self.statepath.exists() else {
            'version':1,'tasks':{},'jobs':{},'workers':{},'events':[], 'milestones':[],
            'human_reports':[], 'enabled':False,'daily_calls':{}, 'obligations':{}}
        self.changed=False
    def ready(self, task):
        return ready(task, self.state['tasks'], self.runtime)
    def development_ready(self, task):
        """Development may use exact author-compiled candidates; acceptance stays strict."""
        if self.state.get('validation_cadence', {}).get('mode') != 'milestone_based':
            return self.ready(task)
        from .fast_lane import development_ready
        return development_ready(self, task)
    def review_due(self, task):
        if self.state.get('validation_cadence', {}).get('mode') != 'milestone_based':
            return True
        return (task.get('proposal_only') is True
                or task.get('submission_kind') == 'task_proposal'
                or task.get('milestone_review_requested') is True
                or bool(task.get('concrete_correctness_concern')))
    def claiming_allowed(self):
        """Durable stop intent wins even while the scheduler lock is occupied."""
        if (self.runtime/'pause-request').exists():
            if self.state.get('enabled'):
                self.state['enabled']=False;self.event('scheduler_draining')
            return False
        return self.state.get('enabled') is True
    def _seal_acceptance(self, task):
        """Private gate-only operation; never called by ordinary registration."""
        if task.get('state') not in {'VERIFIED','MERGED'} or not self.ready(task):
            raise ValueError('Cannot seal acceptance before dependency/spec gates close')
        kernel=task['validation']
        payload={'schema':'proof-orchestrator/acceptance/v1','task_id':task['id'],
                 'owner':task['owner'],'candidate_sha':task['candidate_sha'],'base_sha':task['base_sha'],
                 'accepted_state':task['state'],'contract_sha256':contract_digest(task),
                 'review_sha256':_json_digest(task['review']),
                 'kernel_receipt_sha256':kernel['receipt_sha256'],
                 'dependencies':[{'id':d,'candidate_sha':self.state['tasks'][d].get('candidate_sha'),
                                  'acceptance_sha256':self.state['tasks'][d]['acceptance']['sha256']}
                                 for d in task['dependencies']], 'at':now()}
        if task['state']=='MERGED':
            payload.update(integration_sha=task['integration_sha'],
                           union_receipt_sha256=task['union_validation']['receipt_sha256'])
        path=self.runtime/'acceptances'/(task['id']+'-'+uuid.uuid4().hex+'.json')
        atomic(path,payload)
        task['acceptance']={'path':str(path),'sha256':digest(path)}
        self.changed=True
    def migrate_accepted_task(self, task, manifest_path, manifest_sha256):
        """Explicit operator migration, bound to real current-schema receipts.

        Opaque historical ROOT_ACCEPTED labels are deliberately unsupported.
        A migrations/*.json manifest must bind exact task/contract/SHA, review,
        native gate, and (for MERGED) assembled-union evidence. This method never
        infers acceptance from a registration field or changes Git refs.
        """
        from .validation import validate_candidate, _anchored_receipt, _git
        t=self._task_schema(task, registration=False)
        if t['state'] not in {'VERIFIED','MERGED'}: raise ValueError('Migration needs an accepted target state')
        if any(j.get('task')==t['id'] for j in self.state['jobs'].values()):
            raise ValueError('Cannot migrate a leased task')
        previous=self.state['tasks'].get(t['id'])
        if previous and contract_digest(previous)!=contract_digest(t):
            raise ValueError('Migration cannot replace the registered contract')
        manifest=_read_bound(manifest_path,manifest_sha256,self.runtime/'migrations')
        expected={'schema':'proof-orchestrator/migration/v1','task_id':t['id'],'owner':t['owner'],
                  'candidate_sha':t.get('candidate_sha'),'base_sha':t.get('base_sha'),
                  'target_state':t['state'],'contract_sha256':contract_digest(t)}
        if any(manifest.get(k)!=v for k,v in expected.items()): raise ValueError('Migration is not bound to this exact task')
        t['review']=manifest['review'];t['validation']=manifest['validation']
        check=validate_candidate(self.root,t['candidate_sha'],t['base_sha'],t['allowed_paths'],
                                 t['review'],t['validation'],t['owner'])
        if check.get('status')!='PASS': raise ValueError('Migration kernel/peer evidence rejected')
        if not self.ready(t): raise ValueError('Migration dependencies remain unaccepted')
        if t['state']=='MERGED':
            t['integration_sha']=manifest['integration_sha'];t['union_validation']=manifest['union_validation']
            union=_anchored_receipt(self.root,t['union_validation'])
            if union.get('candidate_sha')!=t['integration_sha']: raise ValueError('Migration union SHA mismatch')
            if _git(self.root,'merge-base','--is-ancestor',t['integration_sha'],'HEAD',check=False).returncode:
                raise ValueError('Migrated integration commit is not in integration history')
        t['migration']={'path':str(Path(manifest_path)),'sha256':manifest_sha256}
        self.state['tasks'][t['id']]=t
        self._seal_acceptance(t);self.event('task_acceptance_migrated',task=t['id'])
        return copy.deepcopy(t['acceptance'])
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
        # Persist the coordinator's timestamped actual-runtime observation across
        # automatic queue saves. Historical task leases are not a process census.
        observed = self.state.get('actual_runtime_observation', {})
        prefix = []
        if observed:
            prefix = ['# Latest actual proof checkpoint', '',
                      'Observed at: ' + observed.get('at', 'unknown'),
                      observed.get('summary', ''), '',
                      '| Actual author | Observed task/state | Evidence |',
                      '|---|---|---|']
            for name, item in observed.get('workers', {}).items():
                clean = lambda value: str(value).replace('|', '/').replace('\n', ' ')
                prefix.append('| ' + clean(name) + ' | ' +
                              clean(item.get('task', '') + ': ' + item.get('state', 'UNKNOWN')) +
                              ' | ' + clean(item.get('evidence', '')) + ' |')
            prefix += ['', 'This is a timestamped observation, not a live process claim. '
                       'Historical scheduler records below may retain superseded tasks.', '', '---', '']
        rows=['# Freedman 4D orchestration status','',f'Updated: {now()}',
              f"Scheduler enabled: {self.state['enabled']}. Original theorem complete: **false**.",'',
              '| Worker | Availability | Last observation | Reason |','|---|---|---|---|']
        for n,w in self.state['workers'].items(): rows.append(f"| {n} | {w.get('status','UNKNOWN')} | {w.get('checked_at','Not recorded')} | {w.get('reason','')} |")
        rows += ['', 'Desktop and collaboration tasks are separate from the CLI slots below. '
                 'An idle CLI slot does not imply its engineer is idle. '
                 'Recorded activity is an observation, not a live process check.', '',
                 '| External task | Engineer | State | Observation / next step |',
                 '|---|---|---|---|']
        for ident,lease in self.state.get('external_reservations',{}).items():
            if lease.get('state',lease.get('status')) in {'IN_PROGRESS','CLAIMED','READY'}:
                detail=lease.get('next_step',lease.get('reason','')).replace('|','/')
                rows.append(f"| {ident} | {lease.get('owner','Unknown')} | {lease.get('state',lease.get('status'))} | {detail} |")
        rows += ['', '| CLI execution slot | Engineer | Worktree | Active task |',
                 '|---|---|---|---|']
        for a in self.cfg.get('agents',{}):
            slots=worker_slots(self.cfg,a)
            slots.update({ident:c for ident,c in self.cfg.get('pull_workers',{}).items()
                          if c.get('owner')==a})
            for slot,c in slots.items():
                # Pull-only engineers (currently DeepSeek) have no primary
                # executable/worktree entry under cfg.agents; their isolated
                # paths live in cfg.pull_workers instead.
                if not isinstance(c.get('worktree'),str) or not c.get('worktree'):
                    continue
                active=[j['task'] for j in self.state['jobs'].values()
                        if j.get('worker_slot',j.get('agent'))==slot]
                active.extend(task for lease in self.state.get('external_reservations',{}).values()
                              if lease.get('pull_claim') and lease.get('status')=='AWAITING_HANDOFF'
                              and lease.get('worker_slot')==slot
                              for task in lease.get('task_ids',[]))
                rows.append(f"| {slot} | {a} | {c['worktree']} | {', '.join(active) or 'Idle'} |")
        rows += ['', '| Task | Owner | State | Next step |','|---|---|---|---|']
        for t in self.state['tasks'].values(): rows.append(f"| {t['id']} | {t['owner']} | {t['state']} | {t.get('next_step','').replace('|','/')} |")
        rows+=['',f"Active scheduler CLI jobs: {len(self.state['jobs'])}. Milestones: {len(self.state['milestones'])}.",
               '','L3 kernel closure and human expert semantic confirmation are separate fields.',
               'Full historical dependency caches are inherited, not freshly rebuilt by the scoped gate.',
               'CLI logs (local only): '+str(self.runtime),
               '','Human escalation reports:']
        for ident,lease in self.state.get('external_reservations',{}).items():
            rows.append(f"External reservation {ident}: {lease.get('status')} — {lease.get('reason','')}")
        rows += [f"- {r['category']}: {r['subject']} — {r['detail']}" for r in self.state['human_reports'] if r['status']=='OPEN'] or ['- None.']
        (self.root/'coord/STATUS.md').write_text('\n'.join(prefix + rows)+'\n')
    def _task_schema(self,t,registration=True):
        if not isinstance(t,dict): raise ValueError('Task must be an object')
        t=copy.deepcopy(t)
        for k in ['id','owner','theorem_statement','mathematical_source','dependencies','allowed_paths','sources','state']:
            if k not in t: raise ValueError('missing task field '+k)
        if not isinstance(t['id'],str) or not ID.fullmatch(t['id']) or not isinstance(t['owner'],str) or t['owner'] not in {'codex','claude'}: raise ValueError('bad id/owner')
        if not isinstance(t['state'],str): raise ValueError('bad state')
        if registration and t['state'] not in REGISTER_STATES: raise ValueError('Registration cannot assert workflow acceptance')
        if registration and ACCEPTANCE_FIELDS.intersection(t): raise ValueError('Registration cannot inject acceptance/gate fields')
        for name in ('dependencies','allowed_paths','sources'):
            if not isinstance(t[name],list) or not all(isinstance(v,str) for v in t[name]): raise ValueError('bad task list '+name)
            if len(set(t[name]))!=len(t[name]): raise ValueError('duplicate task list item '+name)
        if t['state'] not in STATES or not all(safe_relative(p) for p in t['allowed_paths']+t['sources']): raise ValueError('bad state/path')
        if not all(isinstance(t[k],str) and t[k].strip() for k in ('theorem_statement','mathematical_source')): raise ValueError('empty specification')
        if type(t.get('spec_approved',False)) is not bool: raise ValueError('spec_approved must be a boolean')
        if t.get('obligation_key') is not None and (not isinstance(t['obligation_key'],str) or not t['obligation_key'].strip()):
            raise ValueError('obligation_key must be a nonempty string')
        if 'desired_sources' in t:
            if (not isinstance(t['desired_sources'],list) or not t['desired_sources']
                or not all(isinstance(p,str) and safe_relative(p) and p.endswith('.lean') for p in t['desired_sources'])
                or len(set(t['desired_sources']))!=len(t['desired_sources'])): raise ValueError('bad desired proof sources')
        if 'proposal_only' in t and type(t['proposal_only']) is not bool: raise ValueError('proposal_only must be a boolean')
        if t.get('submission_kind') not in {None,'proof_submission','task_proposal'}: raise ValueError('bad submission kind')
        if t['state']=='SUBMITTED':
            if not all(isinstance(t.get(k),str) and SHA.fullmatch(t[k]) for k in ('candidate_sha','base_sha')):
                raise ValueError('SUBMITTED needs exact candidate/base commits')
            if t.get('submission_kind')=='task_proposal':
                if t['sources'] or not t.get('proposal_sources'): raise ValueError('Task proposal is not a proof submission')
            elif not t['sources']: raise ValueError('Proof submission needs actual Lean sources')
        return t
    def add_task(self,t):
        t=self._task_schema(t)
        if t['id'] in self.state['tasks']: raise ValueError('duplicate task')
        def reaches(current,target,seen):
            if current==target: return True
            if current in seen: return False
            seen.add(current)
            return any(reaches(d,target,seen) for d in self.state['tasks'].get(current,{}).get('dependencies',[]))
        if any(reaches(d,t['id'],set()) for d in t['dependencies']): raise ValueError('Cyclic proof dependency')
        t['attempts']={};t['history']=[];t.setdefault('spec_approved',False)
        if t['state']=='READY' and not self.development_ready(t): raise ValueError('unavailable development dependencies')
        self.state['tasks'][t['id']]=t;self.event('task_registered',task=t['id'])
    def preflight(self):
        if git(self.root,'branch','--show-current')!='integration': raise RuntimeError('Scheduler must own integration worktree')
        slots={key:c for a in self.cfg['agents'] for key,c in worker_slots(self.cfg,a).items()}
        locations=[Path(c['worktree']).resolve() for c in slots.values()]
        if self.root in locations or len(set(locations))!=len(locations): raise RuntimeError('Worker directories must be distinct and separate from integration')
        for agent,c in slots.items():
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
    def free_slot(self,a):
        occupied={j.get('worker_slot',j.get('agent')) for j in self.state['jobs'].values()}
        occupied.update(v.get('worker_slot') for v in self.state.get('external_reservations',{}).values()
                        if v.get('status')=='AWAITING_HANDOFF' and v.get('pull_claim'))
        return next((s for s in worker_slots(self.cfg,a) if s not in occupied),None)
    def task_dispatch_allowed(self,t):
        """Recovery allowlist and observed Desktop reservations fail closed.

        An external reservation is not an invented Desktop claim or proof.
        It conservatively excludes tasks/files until a formal Git handoff.
        """
        recovery=self.cfg.get('recovery_task_ids')
        if recovery is not None and t['id'] not in recovery: return False
        key=t.get('obligation_key')
        if key is not None and (not isinstance(key,str) or not key.strip()): return False
        # Explicit identity only, not semantic equivalence. Completed candidates
        # still need their milestone review; this guard prevents new production.
        producing=t.get('state',t.get('status')) not in {'SUBMITTED','PEER_REVIEWED','VERIFIED','MERGED'}
        if key is not None and producing:
            result=self.state.get('obligations',{}).get(key,{})
            if result.get('status') in {'AUTHOR_COMPILED','VERIFIED','MERGED'} and result.get('candidate_sha'):
                return False
            for job in self.state.get('jobs',{}).values():
                active_key=job.get('obligation_key') or self.state['tasks'].get(job.get('task'),{}).get('obligation_key')
                if active_key==key: return False
        for lease in self.state.get('external_reservations',{}).values():
            if lease.get('status')!='AWAITING_HANDOFF': continue
            if key is not None and producing and lease.get('obligation_key')==key: return False
            if t['id'] in lease.get('task_ids',[]): return False
            if overlaps(t['allowed_paths'],lease.get('allowed_paths',[])): return False
        return True
    def quota_ok(self,a):
        day=now()[:10]
        cap=self.cfg.get('agents',{}).get(a,{}).get('daily_calls',self.cfg['daily_calls_per_worker'])
        # Explicit null disables the orchestrator's local call-count ceiling
        # for this worker. Provider authentication, subscription quotas, and
        # billing policy remain outside this local scheduler setting.
        if cap is None: return True
        return self.state['daily_calls'].get(day,{}).get(a,0)<cap
    def _retained_worker_handoff(self,a,head,base,tree,path):
        from .validation import _blob, _git, _tree_entry, _in_scope, _scopes
        parts=path.split('/')
        if (len(parts)!=4 or parts[:2]!=['coord','handoffs'] or parts[3]!='submission.json'
            or not ID.fullmatch(parts[2])):
            raise RuntimeError('Worker merge would retain unaccepted source/code or bookkeeping: '+path)
        t=self.state['tasks'].get(parts[2],{})
        try:
            accepted=(t.get('id')==parts[2] and t.get('owner')==a and t.get('state')=='MERGED'
                      and _accepted(t,self.runtime) and self.ready(t))
        except (OSError,ValueError,TypeError,KeyError,AttributeError):
            accepted=False
        if not accepted: raise RuntimeError('Worker handoff lacks exact sealed merged acceptance: '+path)
        if (_git(self.root,'merge-base','--is-ancestor',t['candidate_sha'],head,check=False).returncode
            or _git(self.root,'merge-base','--is-ancestor',t['integration_sha'],base,check=False).returncode):
            raise RuntimeError('Accepted worker/integration history is not ancestral')
        entry=_tree_entry(self.root,tree,path)
        if (not entry or entry[:2]!=('100644','blob') or _tree_entry(self.root,base,path) is not None
            or entry!=_tree_entry(self.root,head,path)
            or not _in_scope(path,_scopes(t['allowed_paths']))):
            raise RuntimeError('Worker handoff must be a literal scoped new regular file')
        raw=_blob(self.root,tree,path)
        if len(raw)>65536: raise RuntimeError('Worker handoff exceeds bounded metadata size')
        try: envelope=json.loads(raw)
        except (ValueError,UnicodeError): raise RuntimeError('Worker handoff is not JSON')
        binding={'task_id':t['id'],'owner':a,'candidate_sha':t['candidate_sha'],
                 'base_sha':t['base_sha'],'outcome':'SUBMITTED'}
        if not isinstance(envelope,dict) or any(envelope.get(k)!=v for k,v in binding.items()):
            raise RuntimeError('Worker handoff is not bound to the accepted submission')
        return {'path':path,'task':t['id'],'candidate_sha':t['candidate_sha'],
                'sha256':hashlib.sha256(raw).hexdigest()}

    def _assert_worker_writes_preserved(self,w,head,tree):
        from .validation import _blob, _git, _tree_entry
        writes=_git(w,'diff-tree','--no-commit-id','-r','--name-only','-z',head,tree,'--').stdout
        for raw in writes.split(b'\0'):
            if not raw: continue
            name=raw.decode();dest=w/name;parent=w
            for part in Path(name).parts[:-1]:
                parent=parent/part
                if parent.is_symlink() or (parent.exists() and not parent.is_dir()):
                    raise RuntimeError('Worker merge has a physical path obstruction: '+name)
            old=_tree_entry(w,head,name)
            if old is not None:
                # Status may hide WIP under assume-unchanged/skip-worktree.
                # Compare raw bytes, without clean/smudge filters, even for deletion.
                if old[:2] not in [('100644','blob'),('100755','blob')]:
                    raise RuntimeError('Worker changed tracked path is not a regular blob: '+name)
                try:
                    fd=os.open(dest,os.O_RDONLY|os.O_NOFOLLOW|os.O_NONBLOCK)
                    with os.fdopen(fd,'rb') as stream:
                        mode=os.fstat(stream.fileno()).st_mode
                        if (not stat.S_ISREG(mode) or bool(mode&0o111)!=(old[0]=='100755')
                            or stream.read()!=_blob(w,head,name)):
                            raise RuntimeError('Worker changed tracked content/mode differs from HEAD: '+name)
                except OSError as error:
                    raise RuntimeError('Worker changed tracked path cannot be safely read: '+name) from error
            elif dest.exists() or dest.is_symlink():
                raise RuntimeError('Worker merge would overwrite ignored/untracked material: '+name)

    def _reuse_worker_history(self,a,slot,w,head,base):
        """Only reconcile already integrated content plus sealed submission bookkeeping.

        merge-tree may create unreachable preview objects; it never changes the
        index/worktree. The subsequent normal merge preserves both histories.
        """
        from .validation import _common, _git, _repo
        cfg=worker_slots(self.cfg,a)[slot]
        def actual(path,*args): return _git(path,*args).stdout.decode().strip()
        if (not cfg['branch'].startswith('auto/') or _repo(w)!=w.resolve()
            or _common(w)!=self.common or actual(w,'branch','--show-current')!=cfg['branch']
            or actual(self.root,'branch','--show-current')!='integration'):
            raise RuntimeError('Worker reuse requires the exact dedicated automatic branch/repository')
        with (self.runtime/(slot+'.lock')).open('a+') as lock:
            try: fcntl.flock(lock,fcntl.LOCK_EX|fcntl.LOCK_NB)
            except BlockingIOError: raise RuntimeError('Worker slot lock is busy; history preserved')
            def unchanged():
                if not self.claiming_allowed():
                    raise RuntimeError('Durable pause forbids worker history reconciliation')
                busy=any(j.get('worker_slot',j.get('agent'))==slot
                         or (j.get('cwd') and Path(j['cwd']).resolve()==w.resolve())
                         for j in self.state['jobs'].values())
                if (busy or actual(w,'status','--porcelain') or actual(w,'rev-parse','HEAD')!=head
                    or actual(self.root,'rev-parse','HEAD')!=base
                    or actual(w,'branch','--show-current')!=cfg['branch']):
                    raise RuntimeError('Worker reuse needs an idle clean slot and unchanged pinned heads')
                for marker in ['MERGE_HEAD','CHERRY_PICK_HEAD','REVERT_HEAD','rebase-merge','rebase-apply','sequencer']:
                    raw=actual(w,'rev-parse','--git-path',marker);p=Path(raw)
                    if (p if p.is_absolute() else w/p).exists():
                        raise RuntimeError('Unfinished worker Git operation; preserve and diagnose')
            unchanged()
            preview=_git(w,'merge-tree','--write-tree',head,base,check=False)
            if preview.returncode: raise RuntimeError('Worker merge preview conflicts; history and edits preserved')
            tree=preview.stdout.decode().splitlines()[0]
            if not SHA.fullmatch(tree): raise RuntimeError('Invalid native worker merge preview')
            changed=_git(w,'diff-tree','--no-commit-id','-r','--name-only','-z',base,tree,'--').stdout
            retained=[self._retained_worker_handoff(a,head,base,tree,p.decode())
                      for p in changed.split(b'\0') if p]
            unchanged()
            self._assert_worker_writes_preserved(w,head,tree)
            unchanged()
            result=_git(w,'-c','user.name=Proof orchestrator','-c','user.email=orchestrator@local.invalid',
                        'merge','--no-edit','--no-autostash','--no-overwrite-ignore',base,check=False)
            if result.returncode: raise RuntimeError('Worker merge failed; preserve Git state for diagnosis')
            after=actual(w,'rev-parse','HEAD')
            if (actual(w,'rev-parse','HEAD^{tree}')!=tree or actual(w,'status','--porcelain')
                or actual(self.root,'rev-parse','HEAD')!=base or actual(w,'branch','--show-current')!=cfg['branch']
                or any(_git(w,'merge-base','--is-ancestor',old,after,check=False).returncode for old in [head,base])):
                raise RuntimeError('Unexpected worker merge result; retain all history for diagnosis')
            self.event('worker_history_reconciled',worker_slot=slot,previous_head=head,
                       integration_sha=base,merged_head=after,merged_tree=tree,retained_handoffs=retained)

    def prepare_worktree(self,a,task,kind,worker_slot=None):
        if not self.claiming_allowed(): raise RuntimeError('Durable pause forbids a new worker claim')
        w=Path(worker_slots(self.cfg,a)[worker_slot or a]['worktree'])
        dirty=git(w,'status','--porcelain')
        # A development successor can build on this worker's own committed
        # candidates. Do not force it to wait for their integration, or merge
        # over preserved unrelated evidence from a previous task.
        if kind=='proof' and self.state.get('validation_cadence',{}).get('mode')=='milestone_based':
            cfg=worker_slots(self.cfg,a)[worker_slot or a]
            common=Path(git(w,'rev-parse','--git-common-dir'))
            common=(w/common).resolve() if not common.is_absolute() else common.resolve()
            if (not cfg['branch'].startswith('auto/') or common!=self.common
                or git(w,'branch','--show-current')!=cfg['branch']):
                raise RuntimeError('Development continuation needs its configured isolated automatic branch')
            paths=set(git(w,'diff','--name-only','HEAD','--').splitlines())
            paths.update(git(w,'ls-files','--others','--exclude-standard').splitlines())
            if any(overlaps([p],task['allowed_paths']) for p in paths):
                if not (task.get('attempts',{}).get('proof',0)>0 and paths
                        and all(overlaps([p],task['allowed_paths']) for p in paths)):
                    raise RuntimeError('Uncommitted target-scope work preserved; resolve ownership before dispatch')
            return w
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
            if p.returncode==0:
                from .validation import _git
                self._assert_worker_writes_preserved(w,head,base)
                if not self.claiming_allowed() or git(w,'rev-parse','HEAD')!=head:
                    raise RuntimeError('Pause or changed worker HEAD forbids fast-forward')
                _git(w,'merge','--ff-only','--no-autostash','--no-overwrite-ignore',base)
            elif kind=='proof':
                if task.get('candidate_sha'):
                    raise RuntimeError('Worker diverged from an existing candidate; preserve for diagnosis')
                self._reuse_worker_history(a,worker_slot or a,w,head,base)
        return w
    def prompt(self,t,kind,a):
        common=('You are a core proof engineer working on one coordinator-assigned obligation. Obey AGENTS.md, CLAUDE.md and '
                'docs/GOAL_AND_RULES.md. Work only in this dedicated automatic worktree. Never touch other '
                'worktrees or desktop sessions, change permissions, push, reset --hard, clean -fd, or use '
                'paid APIs/account switching. No sorry/admit/axiom/unsafe shortcuts. Ordinary failure is a '
                'recorded outcome, never proof. Do not dump full coord/orchestrator/state.json or kernel receipts; '
                'parse JSON and select only id/state/owner/paths/SHA/next_step for the relevant task, then '
                'read any specific bound artifact separately. Use the assigned task packet and fixed dependency SHAs as '
                'your working context. Read only its named sources, direct imports needed for an actual Lean error, '
                'and handoffs explicitly relevant to this task. Do not inventory the repository, read the whole '
                'Proof DAG, replay historical audits, or choose a new project-wide direction. If a missing '
                'premise or conflicting specification is found, return that exact issue without silently '
                'changing the theorem. Codex owns task allocation and priorities; you own the mathematical '
                'implementation within the contract. Stop at its stated handoff point and continue only a '
                'coordinator-assigned successor. Return one final JSON object, no markdown.\n')
        if kind == 'proof' and self.state.get('validation_cadence', {}).get('mode') == 'milestone_based':
            from .fast_lane import dependency_pins
            common += ('Milestone validation policy: compile your actual target once; fix actual errors. '
                       'Do not run routine independent/all-library/native provenance audits. '
                       'Commit scoped proof and concise successful build evidence. Pending review does '
                       'not prohibit subsequent development. Do not call it final acceptance. '
                       'Use these immutable dependency snapshots (read-only Git/source imports); '
                       'do not modify foreign worktrees or assume they are already merged: '
                       + json.dumps(dependency_pins(self, t), ensure_ascii=False) + '\n'
                       + 'Include author_compile in the final JSON: {candidate_sha, base_sha, '
                         'sources:{repo_relative_lean_path:sha256}, dependency_pins:[{task_id,candidate_sha}], '
                         'build:{command:[argv],cwd:absolute,exit_code:0,finished_at:ISO_time,'
                         'log_path:absolute,log_sha256:sha256}}. This records your actual successful '
                         'build; do not run a second build or all-library audit for this record.\n')
        if kind=='diagnostic':
            return common+'''Read the failed task and its Git evidence. Do not edit files or change its theorem.
Return {"outcome":"DIAGNOSED", "reason":"root cause with evidence", "next_step":"bounded repair or independent alternative",
"safe_to_retry_same_spec":false,"needs_human":false,"category":"C"}. Set safe_to_retry_same_spec true only for a concrete
new bounded repair preserving the exact task specification and write scope. Set needs_human true only if the documented independent attempts are exhausted,
a major specification is false, or an actual safety/resource issue exists.\n'''+json.dumps(t,ensure_ascii=False)
        if kind=='review':
            if t.get('submission_kind')=='task_proposal' or t.get('proposal_only') is True:
                return common+f'''Review only the mathematical task specification authored by {t['owner']}.
Read immutable proposal commit {t['candidate_sha']} and the hash-bound contract/proposal sources.
This is a metadata-only task proposal, with no claimed Lean proof. Check exact input/output, original
mathematical meaning, consumer, dependencies and safe write scope. Do not edit files. A PASS accepts
only the specification; it cannot establish a theorem, close a prerequisite, or authorize a kernel/merge gate.
Return {{"verdict":"PASS or FAIL or BLOCKED", "candidate_sha":"{t['candidate_sha']}",
"reviewer":"{a}", "semantic_checked":true, "spec_accepted":false,
"spec_change_required":false, "reason":"specific evidence", "issues":[]}}.
Set spec_accepted to true only when you independently accept this exact specification.
Task:\n'''+json.dumps(t,ensure_ascii=False)
            return common+f'''Reciprocal mathematical review of {t['id']} authored by {t['owner']}.
Read immutable commit {t['candidate_sha']} using git show, its task contract, exact theorem, sources,
dependency provenance and proof body. Do not modify files. Check hidden assumptions, vacuity, consumer
alignment and original mathematical meaning. Existing author compilation is not peer acceptance.
Fresh Lean gate is run separately by the orchestrator. Return
{{"verdict":"PASS or FAIL or BLOCKED", "candidate_sha":"{t['candidate_sha']}",
"reviewer":"{a}", "semantic_checked":true, "reason":"specific evidence and limitations",
"issues":[], "spec_change_required":false, "spec_accepted":false}}.
If spec_approved is false, set spec_accepted true only after independently accepting the exact task specification.
Task:\n'''+json.dumps(t,ensure_ascii=False)
        return common+'''Implement the precise task below within allowed_paths only. Read only the task-specific pinned handoffs;
do not duplicate in-progress files or scan unrelated branch histories. You own mathematical design within the agreed contract.
Run actual Lean; apply the validation cadence above (milestone policy defers routine all-owned audits). Commit only scoped code/evidence with your
own machine attribution, then a handoff referring to proof SHA. No integration edits. If permissions
prevent commit or tools, report it; do not bypass them. A spec change must be proposed, not silently used.
Return {"outcome":"SUBMITTED or BLOCKED", "candidate_sha":"40hex if submitted",
"base_sha":"parent before your proof commit", "ordered_sources":["every changed Lean source in import/topological order"],
"reason":"...", "next_step":"..."}.
ordered_sources must contain every changed Lean file exactly once, including generated audit readers
such as AllOwned.lean AFTER the new proof modules that they import. Do not use alphabetical order.
Do not include unrelated commits in the proof commit.\nTask:\n'''+json.dumps(t,ensure_ascii=False)
    def launch(self,t,kind,a):
        if not self.claiming_allowed(): return False
        if not self.task_dispatch_allowed(t): return False
        if any(j['task']==t['id'] for j in self.state['jobs'].values()): return False
        slot=self.free_slot(a)
        if slot is None or not self.quota_ok(a): return False
        if len(self.state['jobs'])>=self.cfg['max_concurrency']: return False
        for j in self.state['jobs'].values():
            other=self.state['tasks'][j['task']]
            if kind=='proof' and j['kind']=='proof' and overlaps(t['allowed_paths'],other['allowed_paths']): return False
        w=(self.prepare_worktree(a,t,kind) if slot==a else
           self.prepare_worktree(a,t,kind,worker_slot=slot))
        if not self.claiming_allowed(): return False
        jobid=t['id']+'-'+kind+'-'+uuid.uuid4().hex[:10]; out=self.runtime/'jobs'/jobid;out.mkdir(parents=True)
        (out/'prompt.txt').write_text(self.prompt(t,kind,a))
        job={'id':jobid,'task':t['id'],'kind':kind,'agent':a,'worker_slot':slot,
             'obligation_key':t.get('obligation_key'),
             'worker_branch':worker_slots(self.cfg,a)[slot]['branch'],
             'cwd':str(w),'out':str(out),'created':now(),
             'candidate_sha':t.get('candidate_sha'),'start_head':git(w,'rev-parse','HEAD'),
             'deadline':time.time()+self.cfg['worker_timeout_seconds']+60}
        if kind=='proof' and self.state.get('validation_cadence',{}).get('mode')=='milestone_based':
            from .fast_lane import dependency_pins
            job['dependency_pins']=dependency_pins(self,t)
        if not self.claiming_allowed(): return False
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
            if cls in {'auth','quota','permission','model','authentication','authentication_required','quota_exhausted','permission_denied','model_unavailable','billing_required'}:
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
                        if answer.get('safe_to_retry_same_spec') is True and not parent.get('diagnostic_retry_used') and self.development_ready(parent):
                            parent['diagnostic_retry_used']=True;parent['attempts']['proof']=0
                            transition(parent,'READY','One independently diagnosed repair round under the unchanged contract')
                    atomic(self.root/f'coord/orchestrator/receipts/{jid}.json',answer)
                elif j['kind']=='review':
                    if answer.get('candidate_sha')!=j['candidate_sha'] or answer.get('reviewer')!=j['agent']: raise ValueError('Wrong review identity/SHA')
                    if j['agent']==t['owner'] or j['agent'] not in {'codex','claude'}: raise ValueError('Owner cannot approve own task')
                    if answer.get('spec_change_required'):
                        if self.state.get('validation_cadence',{}).get('mode')=='milestone_based':
                            from .fast_lane import quarantine
                            if t.get('development_candidates'):
                                quarantine(self,t['id'],j['candidate_sha'],answer.get('reason','Specification dispute'),'DISPUTED')
                        transition(t,'NEEDS_HUMAN','Major theorem specification challenged by peer')
                        self.report('B',t['id'],answer.get('reason','Specification dispute'));continue
                    if answer.get('verdict')!='PASS' or answer.get('semantic_checked') is not True:
                        if (answer.get('verdict')=='FAIL' and answer.get('semantic_checked') is True
                            and t.get('development_candidates')):
                            from .fast_lane import quarantine
                            quarantine(self,t['id'],j['candidate_sha'],answer.get('reason','Concrete semantic failure'),'DISPUTED')
                        self.failure(t,'proof','Peer review: '+answer.get('reason','not accepted'))
                        t['peer_feedback']=answer;continue
                    if t.get('spec_approved') is not True:
                        if answer.get('spec_accepted') is not True:
                            transition(t,'BLOCKED','Opposite engineer must explicitly accept the exact specification')
                            t['peer_feedback']=answer;continue
                        t['spec_approved']=True
                    if t.get('submission_kind')=='task_proposal' or t.get('proposal_only') is True:
                        t['proposal_sha']=t['candidate_sha'];t['proposal_base_sha']=t.get('base_sha')
                        t['candidate_sha']=None;t['base_sha']=None;t['spec_review']=copy.deepcopy(answer)
                        t.pop('source_receipts',None)
                        atomic(self.root/f'coord/orchestrator/receipts/{jid}.json',answer)
                        available=self.development_ready(t)
                        if not available: t['auto_unblock']=True
                        transition(t,'READY' if available else 'BLOCKED','Task specification accepted; no proof or kernel result claimed')
                        self.event('task_specification_accepted',task=t['id']);continue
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
                    changed=[p for p in git(j['cwd'],'diff','--name-only',base,sha,'--').splitlines() if p.endswith('.lean')]
                    if not changed: raise ValueError('Proof submission needs actual changed Lean sources')
                    if 'ordered_sources' in answer:
                        sources=answer['ordered_sources']
                        if (not isinstance(sources,list) or not all(isinstance(p,str) for p in sources)
                            or len(set(sources))!=len(sources) or set(sources)!=set(changed)):
                            raise ValueError('ordered_sources must contain exactly every changed Lean source once')
                        sources=list(sources)
                    else:
                        preferred=t.get('desired_sources',[])+t.get('sources',[])
                        sources=list(dict.fromkeys(p for p in preferred+changed if p in set(changed)))
                    t['candidate_sha']=sha;t['base_sha']=base
                    t['sources']=sources
                    if t.get('submission_kind')=='task_proposal' or t.get('proposal_only') is True:
                        t['submission_kind']='proof_submission';t.pop('proposal_only',None)
                        t.pop('auto_unblock',None)
                    t.pop('review',None);t.pop('validation',None)
                    transition(t,'SUBMITTED','Committed proof submitted for opposite-agent semantic review')
                    if self.state.get('validation_cadence',{}).get('mode')=='milestone_based':
                        evidence=answer.get('author_compile')
                        if isinstance(evidence,dict):
                            from .fast_lane import record_author_compiled
                            if (evidence.get('candidate_sha')!=sha or evidence.get('base_sha')!=base
                                or evidence.get('dependency_pins')!=j.get('dependency_pins',[])):
                                raise ValueError('Author build must bind this job and its dependency snapshots')
                            record_author_compiled(self,t['id'],evidence)
                        else:
                            t['next_step']='Supply concise exact-commit successful author_compile record; no repeated review required'
                self.event('job_completed',task=t['id'],job=jid)
            except (ValueError,KeyError) as ex: self.failure(t,j['kind'],str(ex))
    def validate_and_merge(self,t):
        if t.get('development_holds',{}).get(t.get('id'),{}).get(t.get('candidate_sha')):
            if t['state']!='BLOCKED': transition(t,'BLOCKED','Exact candidate is disputed/quarantined')
            self.changed=True;return
        if t.get('submission_kind')=='task_proposal' or t.get('proposal_only') is True:
            transition(t,'BLOCKED','A specification proposal is not a proof and cannot enter the kernel/merge gate')
            self.changed=True;return
        from .validation import run_lean_gate,validate_candidate,probe_cherry_pick
        if t['state']=='VERIFIED':
            try: bound=_accepted(t,self.runtime)
            except (ValueError,OSError,KeyError,TypeError,AttributeError): bound=False
            if not bound:
                transition(t,'BLOCKED','Unbound historical status requires explicit receipt-checked migration');self.changed=True;return
        if not self.ready(t):
            t['auto_unblock']=True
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
            self._seal_acceptance(t)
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
        from .validation import _anchored_receipt
        try:
            if _anchored_receipt(self.root,union).get('candidate_sha')!=merged_sha: raise ValueError('Wrong assembled receipt')
        except (ValueError,OSError,KeyError,TypeError,AttributeError):
            transition(t,'BLOCKED','Assembled kernel receipt is not bound to this union');self.changed=True;return
        if git(self.root,'rev-parse','HEAD')!=before or git(self.root,'status','--porcelain'):
            transition(t,'BLOCKED','Integration advanced during gate; retry without overwrite');self.changed=True;return
        git(self.root,'merge','--ff-only',merged_sha)
        transition(t,'MERGED','Conflict-free exact assembled tree passed kernel gate and fast-forwarded')
        t['integration_sha']=merged_sha;t['union_validation']=union
        self._seal_acceptance(t)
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
        if not self.claiming_allowed(): self.save();return
        self.ingest_committed()
        for t in list(self.state['tasks'].values()):
            if t['state']=='RETRYABLE_ERROR' and time.time()>=t.get('retry_after',0):
                target='SUBMITTED' if t.get('retry_stage')=='review' else 'READY'
                if target=='READY' and not self.development_ready(t): target='BLOCKED'
                transition(t,target,'Bounded retry backoff elapsed');self.changed=True
            if t['state']=='BLOCKED' and t.get('auto_unblock') and (self.ready(t) if t.get('candidate_sha') else self.development_ready(t)):
                candidate=t.get('candidate_sha');review=t.get('review')
                target='SUBMITTED' if candidate else 'READY'
                if (isinstance(candidate,str) and SHA.fullmatch(candidate) and isinstance(review,dict)
                    and review.get('status')=='PASS' and review.get('candidate_sha')==candidate
                    and t.get('owner') in {'codex','claude'} and review.get('owner')==t['owner']
                    and review.get('reviewer') in {'codex','claude'} and review.get('reviewer')!=t['owner']
                    and review.get('semantic_checked') is True): target='PEER_REVIEWED'
                transition(t,target,'Prerequisite gates closed');t.pop('auto_unblock',None);self.changed=True
            if t['state'] in {'PEER_REVIEWED','VERIFIED'}: self.validate_and_merge(t)
        self.save()
        if not self.claiming_allowed(): self.save();return
        for t in list(self.state['tasks'].values()):
            if not self.task_dispatch_allowed(t): continue
            if any(j['task']==t['id'] for j in self.state['jobs'].values()): continue
            if t['state']=='SUBMITTED' and self.review_due(t): a='claude' if t['owner']=='codex' else 'codex';kind='review'
            elif t['state']=='READY' and self.development_ready(t): a=t['owner'];kind='diagnostic' if t.get('diagnostic_only') else 'proof'
            else: continue
            if not self.worker_available(a): continue
            try: self.launch(t,kind,a)
            except RuntimeError as ex:
                transition(t,'BLOCKED',str(ex));self.event('dispatch_blocked',task=t['id'],reason=str(ex))
        self.save()
    def ingest_committed(self):
        if self.cfg.get('intake_enabled') is False: return
        try:
            from .intake import ingest
        except ModuleNotFoundError as exc:
            if exc.name!=__package__+'.intake': raise
            return  # Optional until the separately owned intake module is installed.
        ingest(self)

def run_job(engine,jid):
    from .workers import build_command,run_bounded,capability_probe,worker_environment
    if not ID.fullmatch(jid): raise ValueError('unsafe job id')
    out=engine.runtime/'jobs'/jid;j=json.loads((out/'job.json').read_text())
    slot=j.get('worker_slot',j['agent'])
    cfg=slot_config(engine.cfg,j['agent'],slot)
    # Jobs are published atomically before spawn. A Desktop lease, expired job,
    # or already completed transcript cannot be replayed as a CLI invocation.
    active=json.loads(engine.statepath.read_text()).get('jobs',{}).get(jid)
    without_pid=lambda lease: {k:v for k,v in lease.items() if k!='pid'}
    if (not active or without_pid(active)!=without_pid(j)
            or j.get('transport','cli')!='cli' or (out/'result.json').exists()
            or j.get('deadline',0)<=time.time()
            or ('worker_branch' in j and j['worker_branch']!=cfg['agents'][j['agent']]['branch'])
            or Path(j['out']).resolve()!=out.resolve()
            or Path(j['cwd']).resolve()!=Path(cfg['agents'][j['agent']]['worktree']).resolve()):
        raise ValueError('No live matching CLI lease; Desktop and finished jobs cannot be replayed')
    # A lifetime lock, distinct from scheduler transitions, survives scheduler restarts.
    with (engine.runtime/(slot+'.lock')).open('a+') as lock:
        fcntl.flock(lock,fcntl.LOCK_EX|fcntl.LOCK_NB)
        current=json.loads(engine.statepath.read_text()).get('jobs',{}).get(jid)
        # launch records the runner PID after spawning; that bookkeeping field
        # may legitimately appear between the two reads. All lease identity,
        # task, path, branch and deadline fields must remain exactly unchanged.
        if (not current or without_pid(current)!=without_pid(active)
                or (out/'result.json').exists()):
            raise ValueError('CLI lease completed or changed before lifetime lock')
        capability=capability_probe(j['agent'],cfg)
        if not capability.get('available'):
            transient=capability.get('reason') in {'cli_help_failed','cli_probe_failed','auth_status_timeout'}
            atomic(out/'result.json',{'exit_code':1,'classification':
                                     'local_probe_error' if transient else 'authentication_required',
                                     'error':capability.get('reason'),'capability':capability})
            return
        final=out/'final.json'
        argv=build_command(j['agent'],cfg,out/'prompt.txt',final,mode=j['kind'])
        r=run_bounded(argv,j['cwd'],out,engine.cfg['worker_timeout_seconds'],
                      env=worker_environment(j['agent'],cfg))
        r['authentication']=capability
        try:
            raw=final.read_text() if final.exists() else Path(r.get('stdout_path',out/'stdout.log')).read_text()
            r['answer']=parse_answer(raw)
        except Exception as ex: r['answer_parse_error']=str(ex)
        atomic(out/'result.json',r)
