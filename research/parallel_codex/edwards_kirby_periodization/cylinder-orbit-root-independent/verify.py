from pathlib import Path
from datetime import datetime,timezone
import hashlib,json,os,subprocess,time
EV=Path(__file__).resolve().parent;W=EV.parent;ROOT=W.parents[2];F=ROOT/'stable435/formal';TOOL=ROOT/'toolchains/lean-4.35.0-darwin_aarch64/bin/lean';SRC=W/'CylinderOrbitFibers.lean';OBJ=EV/'objects';OBJ.mkdir(exist_ok=False)
sha=lambda p:hashlib.sha256(Path(p).read_bytes()).hexdigest()
save=lambda n,x:(EV/n).write_text(json.dumps(x,indent=2)+'\n')
freeze=json.loads((W/'CylinderOrbitFibers-source-freeze.json').read_text());assert sha(SRC)==freeze['sha256']
C=json.loads((W/'conjugation-evidence/environment.json').read_text());base=C['LEAN_PATH'].split(':')[1:];assert all('/research/' not in p for p in base);assert all(not (Path(p)/'CylinderOrbitFibers.olean').exists() for p in base)
E=os.environ.copy();E.pop('LEAN_SYSROOT',None);E.pop('LEAN_SRC_PATH',None);E['LEAN_PATH']=':'.join([str(OBJ),*base])
save('environment.json',dict(tool=str(TOOL),cwd=str(F),LEAN_PATH=E['LEAN_PATH'],target_development_and_prior_author_objects_excluded=True,scope='One whole frozen new source fresh; only actual native Mathlib/package/toolchain caches reused read-only.'))
runs=[]
def run(name,args):
 t=time.monotonic();p=subprocess.run(args,cwd=F,env=E,capture_output=True,text=True);log=p.stdout+p.stderr;(EV/(name+'.log')).write_text(log);runs.append(dict(stage=name,command=args,exit_code=p.returncode,seconds=time.monotonic()-t,diagnostic_bytes=len(log.encode())));save('runs.json',runs);print(name,p.returncode,flush=True);assert p.returncode==0 and 'warning:' not in log and 'error:' not in log;return log
def load(log):
 out={}
 for l in log.splitlines():
  if l.startswith('LOAD\t'):
   _,m,p=l.split('\t');out[m]=dict(selected_path=p,resolved_path=str(Path(p).resolve()),sha256=sha(p))
 return out
probe=EV/'PriorLoader.lean';imports='\n'.join(l for l in SRC.read_text().splitlines() if l.startswith('import '))+'\n'
probe.write_text(imports+'''open Lean Elab Command in
run_cmd do
  let env ← getEnv
  liftIO do
    for m in env.header.moduleNames do IO.println s!"LOAD\t{m}\t{← findOLean m}"
''')
old=load(run('prior-loader',[str(TOOL),'--root='+str(EV),str(probe)]));assert all('/research/' not in d['resolved_path'] for d in old.values())
tracked={str(p):sha(p) for p in [SRC,W/'CylinderOrbitFibers-source-freeze.json',W/'CompactEmbeddingFamily.lean',W/'ParametricConjugation.lean',W/'CylinderImageStrip.lean',Path(__file__).resolve(),EV/'environment.json',TOOL]}
for d in old.values():
 p=Path(d['resolved_path']);tracked[str(p)]=sha(p)
 for suf in ['.private','.server']:
  q=Path(str(p)+suf)
  if q.is_file():tracked[str(q)]=sha(q)
save('prior-loader.json',old);save('hashes-before.json',tracked)
log=run('whole-source',[str(TOOL),'-DautoImplicit=false','--root='+str(W),str(SRC),'-o',str(OBJ/'CylinderOrbitFibers.olean')]);assert not log
q=EV/'AllDeclarations.lean';q.write_text('''import CylinderOrbitFibers
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let allowed : Array Name := #[`propext, `Classical.choice, `Quot.sound]
  liftIO do
    for m in env.header.moduleNames do IO.println s!"LOAD\t{m}\t{← findOLean m}"
  for (n,_) in env.constants.toList do
    if let some i := env.getModuleIdxFor? n then
      if env.header.moduleNames[i.toNat]! == `CylinderOrbitFibers then
        let ax ← collectAxioms n
        unless ax.all (allowed.contains ·) do throwError "Unexpected axioms {n}: {ax}"
        liftIO <| IO.println s!"DECL\t{n}\t{n.isInternalDetail}\t{isPrivateName n}\t{ax.toList}"
''')
log=run('all-declarations',[str(TOOL),'--root='+str(EV),str(q)]);loaded=load(log);assert loaded['CylinderOrbitFibers']['selected_path']==str(OBJ/'CylinderOrbitFibers.olean');assert {m:d for m,d in loaded.items() if m!='CylinderOrbitFibers'}==old
decl=[]
for l in log.splitlines():
 if l.startswith('DECL\t'):
  _,n,i,p,a=l.split('\t');decl.append(dict(name=n,internal=i=='true',private=p=='true',axioms=[v.strip() for v in a.strip('[]').split(',') if v.strip()]))
public=[d for d in decl if not(d['internal'] or d['private'])];assert len(public)==freeze['public_count']
after={p:sha(p) for p in tracked};assert after==tracked
save('hashes-after.json',after);save('actual-loader.json',loaded);save('compiled-declarations.json',decl);save('public-declarations.json',public)
v=dict(**{'pass':True},author_verification=False,independent_mathematical_review=True,source_sha256=sha(SRC),fresh_source_count=1,all_compiled_count=len(decl),public_count=len(public),axioms=sorted({a for d in decl for a in d['axioms']}),whole_source_zero_diagnostics=True,actual_loader_count=len(loaded),old_module_count=len(old),tracked_hash_count=len(tracked),all_hashes_unchanged=True,old_three_frozen_sources_unchanged=True,target_actual_loader_fresh=True,target_object_fallback_excluded=True,scope='Actual period-eight orbit classification and iff with literal same-X endpoint seams; no topology/quotient injectivity input. Prior native caches reused read-only, not rebuilt. No derivation of input collars/height/injectivity, quotient homeomorphism or full E-K conclusion.',recorded_utc=datetime.now(timezone.utc).isoformat(),runs=runs)
save('verification.json',v);print('FINAL',json.dumps(v),flush=True)
