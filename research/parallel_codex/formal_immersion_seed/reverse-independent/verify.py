from pathlib import Path
import os,json,hashlib,subprocess,datetime,time
EV=Path(__file__).resolve().parent; W=EV.parent; ROOT=W.parents[2]
MOD='FormalImmersionReverse'; P=W/(MOD+'.lean'); OBJ=EV/'objects'
assert not OBJ.exists(); OBJ.mkdir()
C=json.loads((W/'evidence-independent/environment.json').read_text())
BASE=[Path(p) for p in C['LEAN_PATH'].split(':')]
assert not any((p/(MOD+'.olean')).exists() for p in BASE)
env=os.environ.copy();env.pop('LEAN_SYSROOT',None);env.pop('LEAN_SRC_PATH',None)
env['LEAN_PATH']=':'.join([str(OBJ)]+list(map(str,BASE)))
def sha(p):return hashlib.sha256(p.read_bytes()).hexdigest()
def save(n,d):(EV/n).write_text(json.dumps(d,indent=2,ensure_ascii=False)+'\n')
freeze=W/(MOD+'-source-freeze.json');assert json.loads(freeze.read_text())['sha256']==sha(P)
dep='Poincare4D.Freedman.Smoothing.OpenImmersion.FormalImmersionPullback'
rel=Path(*dep.split('.')); obj=next(p/rel.with_suffix('.olean') for p in BASE if (p/rel.with_suffix('.olean')).is_file())
src=ROOT/'stable435/formal'/rel.with_suffix('.lean')
tracked=[P,freeze,src,obj.resolve(),Path(__file__),Path(C['tool'])]
def hashes():return {str(p):sha(p) for p in tracked}
before=hashes();save('hashes-before.json',before)
save('environment.json',dict(tool=C['tool'],cwd=C['cwd'],LEAN_PATH=env['LEAN_PATH'],cache_scope='Existing accepted canonical/reference/toolchain caches reused read-only; only this new source fresh; no old full-cache rebuild claimed',direct_reused_object=str(obj),direct_reused_source=str(src)))
runs=[]
def run(stage,p,out=None):
 cmd=[C['tool'],'-DautoImplicit=false','--root='+str(p.parent),str(p)]
 if out:cmd+=['-o',str(out)]
 start=time.monotonic();r=subprocess.run(cmd,cwd=C['cwd'],env=env,capture_output=True,text=True);log=r.stdout+r.stderr
 (EV/(stage+'.log')).write_text(log);runs.append(dict(stage=stage,command=cmd,exit_code=r.returncode,diagnostic_bytes=len(log.encode()),seconds=time.monotonic()-start));save('runs.json',runs)
 print(stage,r.returncode,len(log.encode()),flush=True)
 assert r.returncode==0 and (not out or not log),log
 return log
run('whole-source',P,OBJ/(MOD+'.olean'))
a=EV/'AllDeclarations.lean';a.write_text('''import FormalImmersionReverse
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let allowed : Array Name := #[`propext, `Classical.choice, `Quot.sound]
  liftIO do
    for m in env.header.moduleNames do
      IO.println s!"LOAD\t{m}\t{← findOLean m}"
  for (n, _) in env.constants.toList do
    if let some i := env.getModuleIdxFor? n then
      if env.header.moduleNames[i.toNat]! == `FormalImmersionReverse then
        let ax ← collectAxioms n
        unless ax.all (allowed.contains ·) do throwError "Unexpected axioms {n}: {ax}"
        liftIO <| IO.println s!"DECL\t{n}\t{n.isInternalDetail}\t{isPrivateName n}\t{ax.toList}"
''')
log=run('all-declarations',a);assert 'warning:' not in log
loaded={};decl=[]
for l in log.splitlines():
 if l.startswith('LOAD\t'):
  _,m,p=l.split('\t');loaded[m]=dict(selected=p,resolved=str(Path(p).resolve()))
 if l.startswith('DECL\t'):
  _,n,i,pr,axs=l.split('\t');decl.append(dict(name=n,internal=i=='true',private=pr=='true',axioms=[x.strip() for x in axs.strip('[]').split(',') if x.strip()]))
assert Path(loaded[MOD]['selected'])==OBJ/(MOD+'.olean')
assert Path(loaded[dep]['resolved'])==obj.resolve()
assert decl
after=hashes();save('hashes-after.json',after);save('actual-loader.json',loaded);save('compiled-declarations.json',decl)
v=dict(source=str(P),source_sha256=sha(P),fresh_source_count=1,all_compiled_count=len(decl),public_count=sum(not(d['internal'] or d['private']) for d in decl),axioms=sorted({a for d in decl for a in d['axioms']}),actual_loader_count=len(loaded),scoped_hashes_unchanged=before==after,whole_source_zero_diagnostics=True,independent_review=True,reviewer_role='nonauthor-root-target; independent semantic read and fresh target compilation; accepted old caches reused readonly',runs=runs,recorded_utc=datetime.datetime.now(datetime.timezone.utc).isoformat(),**{'pass':before==after})
save('verification.json',v);print('FINAL',v['pass'],len(decl),flush=True)
