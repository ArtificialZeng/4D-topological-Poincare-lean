#!/usr/bin/env python3
"""Compile actual worktree sources into isolated outputs and audit all owned constants.
Dependency caches are read-only. This is an author gate, not semantic peer approval.
"""
import argparse,datetime,hashlib,json,os,re,subprocess,sys
from pathlib import Path
ap=argparse.ArgumentParser();ap.add_argument('--task',required=True);ap.add_argument('--environment');ap.add_argument('sources',nargs='+');a=ap.parse_args()
r=Path(__file__).resolve().parents[1];cfg=json.loads((r/'coord/LOCAL_ENVIRONMENT.json').read_text());old=Path(cfg['legacy_root'])
sha=lambda p:hashlib.sha256(Path(p).read_bytes()).hexdigest()
start_commit=subprocess.check_output(['git','rev-parse','HEAD'],cwd=r,text=True).strip()
driver_sha_at_start=sha(__file__)
assert re.fullmatch(r'[A-Za-z][A-Za-z0-9_-]*',a.task), 'Task ID must be one safe path component'
stamp=datetime.datetime.now(datetime.timezone.utc).strftime('%Y%m%dT%H%M%SZ')
out=(r/'.lake/collaboration'/a.task/stamp).resolve();obj=out/'objects'
evidence=(r/'coord/milestones'/a.task/stamp).resolve()
assert out.is_relative_to(r) and evidence.is_relative_to(r), 'Output path escapes owning worktree'
obj.mkdir(parents=True,exist_ok=False);evidence.mkdir(parents=True,exist_ok=False)
if a.environment:
 ecfg=json.loads((r/a.environment).read_text());paths=ecfg['LEAN_PATH'].split(':');dependency_scope=ecfg.get('scope','Caller supplied dependency environment; independently review its provenance.')
else:
 paths=[str(old/'stable435/formal/.lake/build/lib/lean'),str(old/'stable435/differential-geometry/.lake/build/lib/lean')]
 paths += [str(p/'.lake/build/lib/lean') for p in sorted((old/'stable435/formal/.lake/packages').iterdir()) if p.is_dir()]
 dependency_scope='Pinned original canonical/native caches; each new mathematical input still needs source/provenance review.'
env=os.environ.copy();env.pop('LEAN_SYSROOT',None);env.pop('LEAN_SRC_PATH',None);env['LEAN_PATH']=':'.join([str(obj),str(Path(cfg['lean']).parent.parent/'lib/lean'),*paths])
tool=cfg['lean'];version=subprocess.check_output([tool,'--version'],text=True,env=env).strip();assert 'version 4.35.0,' in version,version
sources=[];runs=[];mods=[]
for rel in a.sources:
 p=(r/rel).resolve();assert p.is_relative_to(r),('not owning worktree source',str(p));assert p.suffix=='.lean'
 m=p.stem;assert re.fullmatch(r'[A-Za-z_][A-Za-z0-9_]*',m) and m not in mods,m;mods.append(m)
 rec={'path':str(p.relative_to(r)),'sha256':sha(p),'module':m};sources.append(rec)
 cmd=[tool,'-DautoImplicit=false','-DmaxHeartbeats=8000000','--root='+str(p.parent),str(p),'-o',str(obj/(m+'.olean'))]
 pr=subprocess.run(cmd,cwd=p.parent,env=env,text=True,capture_output=True);log=pr.stdout+pr.stderr;(evidence/(m+'.txt')).write_text(log)
 runs.append({'module':m,'command':cmd,'cwd':str(p.parent),'exit_code':pr.returncode,'diagnostics':log})
 if pr.returncode or "declaration uses 'sorry'" in log or 'sorryAx' in log:
  (evidence/'verification.json').write_text(json.dumps({'status':'COMPILE_FAILED','sources':sources,'runs':runs},indent=2)+'\n');print(log);sys.exit(1)
 assert sha(p)==rec['sha256'],'source changed while compiling'
audit=''.join('import '+m+'\n' for m in mods)+'import Lean\nopen Lean Elab Command in\nrun_cmd do\n let env := (← getEnv).setExporting false\n let targets : Array Name := #['+','.join('`'+m for m in mods)+']\n'+''' let allowed : Array Name := #[`propext, `Classical.choice, `Quot.sound]
 for m in env.header.moduleNames do
  liftIO <| IO.println s!"LOAD\\t{m}\\t{← findOLean m}"
 for (n,ci) in env.constants.toList do
  if let some i := env.getModuleIdxFor? n then
   let owner := env.header.moduleNames[i.toNat]!
   if targets.contains owner then
    if ci.isAxiom || ci.isUnsafe || ci.isPartial || (Lean.Compiler.getImplementedBy? env n).isSome then
     throwError "Rejected declaration {n}"
    let axs ← collectAxioms n
    unless axs.all allowed.contains do throwError "Bad axioms {n}: {axs}"
    liftIO <| IO.println s!"DECL\\t{owner}\\t{n}\\t{n.isInternalDetail}\\t{isPrivateName n}\\t{axs.toList}"
'''
(evidence/'AllOwned.lean').write_text(audit)
pr=subprocess.run([tool,'--stdin'],input=audit,cwd=r,env=env,text=True,capture_output=True);log=pr.stdout+pr.stderr;(evidence/'axioms.txt').write_text(log)
lines=[l for l in log.splitlines() if l.startswith('DECL\t')]
loaders=[l.split('\t',2)[1:] for l in log.splitlines() if l.startswith('LOAD\t')]
(evidence/'actual-loader.json').write_text(json.dumps(loaders,indent=2)+'\n')
objects={str(p.relative_to(r)):sha(p) for p in obj.iterdir() if p.is_file()}
for rec in sources:
 assert sha(r/rec['path'])==rec['sha256'], 'Source changed during batch audit'
status='AUTHOR_KERNEL_PASS_PENDING_PEER' if pr.returncode==0 and lines else 'AXIOM_AUDIT_FAILED'
report={'status':status,'task':a.task,'worktree':str(r),'branch':subprocess.check_output(['git','branch','--show-current'],cwd=r,text=True).strip(),'source_commit_at_start':start_commit,'driver_sha256_at_start':driver_sha_at_start,'source_commit_at_end':subprocess.check_output(['git','rev-parse','HEAD'],cwd=r,text=True).strip(),'target_object_hashes':objects,'loaded_module_count':len(loaders),'dependency_cache_hash_lock':'Not provided by this scoped driver; inherit only with separate verified provenance receipt','tool_version':version,'tool_sha256':sha(tool),'sources':sources,'runs':runs,'all_owned_count':len(lines),'axiom_audit_exit':pr.returncode,'allowed_axioms':['propext','Classical.choice','Quot.sound'],'dependency_scope':dependency_scope,'objects':str(obj),'source_compiled_from_own_worktree':True,'outputs_isolated':True,'peer_review_complete':False,'full_original_theorem_proved':False}
(evidence/'verification.json').write_text(json.dumps(report,ensure_ascii=False,indent=2)+'\n');print(json.dumps({'status':status,'all_owned':len(lines),'evidence':str(evidence)},ensure_ascii=False));sys.exit(0 if status.startswith('AUTHOR_KERNEL_PASS') else 1)
