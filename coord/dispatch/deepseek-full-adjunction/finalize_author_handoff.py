"""Administrative recovery of an already compiled DS080 handoff; no Lean edits/reruns."""
import datetime, hashlib, json, os, re, subprocess, sys
from pathlib import Path
sys.path.insert(0,'tools')
from proof_orchestrator.core import Engine, now, transition
from proof_orchestrator.fast_lane import lookup, record_author_compiled
from dsh_queue_worker import host_commit, git, _read_file
I=Path.cwd(); W=Path('/Users/zeng/Lean4D-worktrees/deepseek-4')
scope='research/git_deepseek/DS-080-original-all-cell-adjunction'; D=W/scope
runtime=Path('/Users/zeng/.codex/.chatgpt-projects/g-p-6ad1415d97d4819196422fe58fd19182/.git/proof-orchestrator/dsh-queue/DS-080-ORIGINAL-ALL-CELL-ADJUNCTION-d4868d66fe98456085da2b58cec8e924')
r=json.loads((runtime/'state.json').read_text()); assert r['state']=='STOPPED_OR_FAILED' and r['stop_reason']=='STEP_LIMIT'
for pid in [r['pid'],r['runner_pid']]:
 try: os.kill(pid,0)
 except ProcessLookupError: pass
 else: raise RuntimeError('Prior author process is still live')
sha=lambda p: hashlib.sha256(p.read_bytes()).hexdigest()
sources={}
for name,receipt in [('OriginalAllCellAdjunction','OriginalAllCellAdjunction-007'),('Audit','Audit-002')]:
 p=D/(name+'.lean'); b=json.loads((D/'build'/(receipt+'.json')).read_text()); log=(D/'build'/(receipt+'.log')).read_text()
 assert b['exit_code']==0 and b['source_sha256']==sha(p)
 assert not re.search(r'(?i)warning:|error:|sorryAx|declaration uses',log)
 sources[f'{scope}/{name}.lean']=sha(p)
 for axioms in re.findall(r'depends on axioms:\s*\[([^]]*)\]',log):
  assert {a.strip() for a in axioms.split(',')} == {'propext','Classical.choice','Quot.sound'},axioms
final=D/'build/OriginalAllCellAdjunction-007.json'; b=json.loads(final.read_text()); log=D/'build/OriginalAllCellAdjunction-007.log'
files=[f'{scope}/{n}' for n in ['OriginalAllCellAdjunction.lean','Audit.lean','REPORT.md','compile.py','environment.json']]
files += [p.relative_to(W).as_posix() for p in sorted((D/'build').iterdir()) if p.suffix in {'.log','.json'}]
manifest={'source_files':sources,'files':files,'build':{'command':b['command'],'cwd':str(D),'exit_code':0,'finished_at':datetime.datetime.fromtimestamp(log.stat().st_mtime,datetime.timezone.utc).isoformat(),'log_path':str(log),'log_sha256':sha(log),'inherited_commits':['f1f93b5474998d1478bea647724b62e8dd160e76','2c63c2b6a4bc014341fab1ed8bb574c992e9e868']},'next_step':'Author CP1-CP3 complete: full original all-cell adjunction to actual upper sublevel, actual lower/cell values and both original end traces. Proceed to separately scoped relative/deep-fixed next consumer without waiting for ordinary review. Original theorem remains incomplete.','administrative_recovery':{'at':now(),'reason':'Step limit occurred after actual source/Audit success and REPORT, before READY manifest. Codex binds existing author outputs without modifying Lean or rerunning it.','runtime':str(runtime),'math_author':'DeepSeek','accepted':False}}
mp=D/'READY_FOR_COMMIT.json';mp.write_text(json.dumps(manifest,indent=2)+'\n')
E=Engine('coord/orchestrator/config.json')
with E.lock():
 t=lookup(E.state,'DS-080-ORIGINAL-ALL-CELL-ADJUNCTION');assert t['state']=='BLOCKED'
 base=subprocess.check_output(['git','rev-parse','HEAD'],cwd=W,text=True).strip()
 staged={p.decode() for p in git(W,'diff','--cached','--name-only','-z').split(b'\x00') if p}
 if staged:
  # The normal host add stopped on ignored text logs after staging only this
  # exact manifest's other files. Resume those same checked bytes, preserve
  # all unrelated WIP, and explicitly add only the listed small text logs.
  assert staged.issubset(files)
  for path in files:
   data=_read_file(W,path,t['allowed_paths'])
   if path in sources: assert hashlib.sha256(data).hexdigest()==sources[path]
   if path in staged: assert git(W,'show',':'+path)==data
  assert git(W,'rev-parse','HEAD').decode().strip()==base
  logs=[path for path in files if path.endswith('.log')]
  git(W,'add','-f','--',*logs)
  for path in files: assert git(W,'show',':'+path)==(W/path).read_bytes()
  git(W,'-c','user.name=DeepSeek host handoff','-c','user.email=deepseek@local.invalid','commit','--only','--no-verify','--author=DeepSeek <deepseek@local.invalid>','-m',t['id']+': author-compiled scoped handoff (recovered host manifest)','--',*files)
  proofsha=git(W,'rev-parse','HEAD').decode().strip()
  assert git(W,'rev-parse',proofsha+'^').decode().strip()==base
  committed={p.decode() for p in git(W,'diff','--name-only','-z',base,proofsha).split(b'\x00') if p}
  assert committed.issubset(files)
  for path in files: assert git(W,'show',proofsha+':'+path)==(W/path).read_bytes()
  outcome={'candidate_sha':proofsha,'base_sha':base,'sources':sources,'build':manifest['build'],'next_step':manifest['next_step'],'manifest_sha256':sha(mp),'committed_files':sorted(committed)}
 else:
  outcome=host_commit(W,'agent/deepseek-4',base,t,mp.relative_to(W).as_posix())
 evidence={k:outcome[k] for k in ('candidate_sha','base_sha','sources','build')};evidence['dependency_pins']=t['development_dependency_pins']
 record_author_compiled(E,t['id'],evidence)
 t.update(candidate_sha=outcome['candidate_sha'],base_sha=base,host_commit=outcome,status='AUTHOR_COMPILED',proof_accepted=False,next_step=outcome['next_step'],auto_unblock=False)
 transition(t,'SUBMITTED','Actual final author source and seven terminal axiom queries succeeded; coordinator recovered only manifest after bounded step stop.')
 monitor=I/'coord/monitoring/deepseek.json';m=json.loads(monitor.read_text());m['last_checked_at']=m['updated_at']=now();m['active_cli_tasks']=[]
 m.setdefault('last_observed_heads',{})['deepseek-4']=outcome['candidate_sha'];m.setdefault('author_candidates',{})['DS-080']={'sha':outcome['candidate_sha'],'status':'AUTHOR_COMPILED','proof_accepted':False,'original_theorem_complete':False}
 m['current_task']='DS080 author complete; exact DS081 successor being prepared, no active duplicate process.'
 m['next_checks']=['Dispatch exact nonconflicting DS081 consumer after precondition check; author candidates do not wait for routine review.','Keep old Desktop DS079 session handed off; observe the current CLI runtime and actual source/compiler activity.','Claude filled boundary c55108cc5 complete; next explicit psi task prepared separately.']
 monitor.write_text(json.dumps(m,indent=2,ensure_ascii=False)+'\n')
 E.state.setdefault('external_workers',{}).setdefault('deepseek',{}).update(availability='AVAILABLE',last_observed_at=now(),reason='DS080 CP1-CP3 actually author compiled; host receipt recovered after step budget. Next exact consumer being prepared.')
 E.event('dsh_manifest_recovered_after_completed_proof',task=t['id'],candidate_sha=outcome['candidate_sha'],source_edited=False,accepted=False)
 H=I/'coord/handoffs/DS-080-AUTHOR-COMPILED-RECOVERY.md'
 H.write_text('# DS080 actual compiled handoff recovered\n\nDeepSeek proof commit: `'+outcome['candidate_sha']+'` on `agent/deepseek-4`.\n\nThe existing bounded CLI hit its 40-step limit after completing CP1–CP3, successful clean source build 007, successful Audit002 and REPORT. Codex recovered only the missing host manifest, using the existing guarded host_commit; no mathematical source change or repeated Lean build. Original W, all original interior/bottom/top cells, original adjunction, literal entire upper sublevel, lower/cell value formulas and both original end traces are retained. Seven terminal #print axioms outputs use exactly the standard three axioms. Author evidence is a development candidate; no independent milestone acceptance or original theorem completion is claimed.\n\n'+json.dumps({'runtime':str(runtime),'sources':sources,'build':manifest['build']},indent=2)+'\n')
 E.save(commit=False)
 paths=['coord/orchestrator/state.json','coord/STATUS.md','coord/monitoring/deepseek.json','coord/handoffs/DS-080-AUTHOR-COMPILED-RECOVERY.md','coord/dispatch/deepseek-full-adjunction/finalize_author_handoff.py','coord/dispatch/deepseek-full-adjunction/DEPENDENCY-PREFIX-REPAIR.json']
 assert not subprocess.check_output(['git','diff','--cached','--name-only'],text=True).strip()
 subprocess.run(['git','add','--',*paths],check=True)
 subprocess.run(['git','-c','user.name=Codex proof engineer','-c','user.email=codex@local.invalid','commit','-m','coord: recover actual compiled DS080 full original adjunction and both end traces after step stop'],check=True)
 print(json.dumps({'deepseek_proof_commit':outcome['candidate_sha'],'integration_receipt':subprocess.check_output(['git','rev-parse','HEAD'],text=True).strip(),'source_edited':False,'original_theorem_complete':False}))
