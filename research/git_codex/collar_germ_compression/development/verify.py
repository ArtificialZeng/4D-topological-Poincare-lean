from pathlib import Path
import os,json,hashlib,subprocess,datetime
w=Path(__file__).resolve().parents[1];d=w/'development';cfg=json.loads((d/'environment.json').read_text());source=w/'CollarGermCompression.lean';obj=d/'fresh-objects';obj.mkdir(exist_ok=False)
sha=lambda p:hashlib.sha256(Path(p).read_bytes()).hexdigest()
paths=[str(obj)]+[p for p in cfg['LEAN_PATH'].split(':') if not Path(p).is_relative_to(w)]
env=os.environ.copy();env['LEAN_PATH']=':'.join(paths);env.pop('LEAN_SYSROOT',None)
start=sha(source);r=subprocess.run([cfg['lean'],'-DmaxHeartbeats=3000000','--root='+str(w),str(source),'-o',str(obj/'CollarGermCompression.olean')],env=env,cwd=w,text=True,capture_output=True)
(d/'fresh-compile.log').write_text(r.stdout+r.stderr)
assert r.returncode==0,(r.stdout+r.stderr)
assert not (r.stdout+r.stderr).strip(),r.stdout+r.stderr
code='''import CollarGermCompression
import Lean
open Lean Elab Command in
run_cmd do
 let env := (← getEnv).setExporting false
 let allowed : Array Name := #[`propext, `Classical.choice, `Quot.sound]
 for m in env.header.moduleNames do
  liftIO <| IO.println s!"LOAD\\t{m}\\t{← findOLean m}"
 for (n,ci) in env.constants.toList do
  if let some i := env.getModuleIdxFor? n then
   if env.header.moduleNames[i.toNat]! == `CollarGermCompression then
    if ci.isAxiom || ci.isUnsafe || ci.isPartial || (Lean.Compiler.getImplementedBy? env n).isSome then
     throwError "Rejected {n}"
    let axs ← collectAxioms n
    unless axs.all allowed.contains do throwError "Bad axioms {n}: {axs}"
    liftIO <| IO.println s!"DECL\\t{n}\\t{n.isInternalDetail}\\t{isPrivateName n}\\t{axs.toList}"
'''
(d/'AllOwned.lean').write_text(code)
a=subprocess.run([cfg['lean'],'--stdin'],input=code,env=env,cwd=w,text=True,capture_output=True);(d/'axioms.log').write_text(a.stdout+a.stderr)
assert a.returncode==0,(a.stdout+a.stderr)
loaders=[l.split('\t',2)[1:] for l in a.stdout.splitlines() if l.startswith('LOAD\t')];decls=[l.split('\t')[1:] for l in a.stdout.splitlines() if l.startswith('DECL\t')]
(d/'actual-loader.json').write_text(json.dumps(loaders,indent=2)+'\n');(d/'all-owned.json').write_text(json.dumps(decls,indent=2)+'\n')
assert dict(loaders)['CollarGermCompression']==str(obj/'CollarGermCompression.olean')
old=Path('/Users/zeng/.codex/.chatgpt-projects/g-p-6ad1415d97d4819196422fe58fd19182');dep={}
for mod,p in loaders:
 if mod in ['Poincare4D.Freedman.Smoothing.OpenImmersion.Lashof.LashofHandleContract','DifferentialGeometry.Topology.ClosedBall.RadialCompression']:
  path=Path(p);dep[mod]={'selected_object':str(path),'object_sha256':sha(path)}
  sp=(old/'stable435/formal'/Path(*mod.split('.'))).with_suffix('.lean') if mod.startswith('Poincare4D') else (old/'stable435/differential-geometry'/Path(*mod.split('.'))).with_suffix('.lean')
  dep[mod].update(source=str(sp),source_sha256=sha(sp))
assert sha(source)==start
v={'status':'AUTHOR_KERNEL_PASS_PENDING_PEER','source':str(source),'source_sha256':start,'tool':cfg['lean'],'tool_version':subprocess.check_output([cfg['lean'],'--version'],text=True).strip(),'fresh_whole_source_exit':r.returncode,'whole_source_diagnostics':r.stdout+r.stderr,'all_owned_count':len(decls),'public_count':sum(x[1]=='false' and x[2]=='false' for x in decls),'all_axioms_exit':a.returncode,'allowed_axioms':['propext','Classical.choice','Quot.sound'],'actual_loader_count':len(loaders),'target_loaded_from_fresh_objects':True,'target_object_sha256':sha(obj/'CollarGermCompression.olean'),'objects':str(obj),'direct_dependencies':dep,'dependency_scope':'Accepted canonical and reference package caches reused read-only. Actual full loader paths recorded; only exact two direct dependency source/object SHA hashes locked here, not a new review/rebuild of the entire old closure.','own_source_hash_unchanged':True,'source_commit':None,'peer_review_complete':False}
(d/'verification.json').write_text(json.dumps(v,ensure_ascii=False,indent=2)+'\n');print(json.dumps(v,ensure_ascii=False,indent=2))
