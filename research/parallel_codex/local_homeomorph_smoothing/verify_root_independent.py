"""Fresh unchanged reference atlas plus its actual local-homeomorphism consumer."""
from pathlib import Path
from datetime import datetime,timezone
import hashlib,json,os,subprocess,time,traceback

W=Path(__file__).resolve().parent
ROOT=W.parents[2]
EV=W/'root-independent-evidence';EV.mkdir(exist_ok=True)
OBJ=EV/'objects';assert not OBJ.exists();OBJ.mkdir()
cfg=json.loads((W/'environment.json').read_text())
ref='DifferentialGeometry.Topology.Manifold.CoveringAtlas'
mod='LocalHomeomorphSmoothing'
sources={ref:ROOT/'stable435/differential-geometry/DifferentialGeometry/Topology/Manifold/CoveringAtlas.lean',
         mod:W/(mod+'.lean')}
roots={ref:ROOT/'stable435/differential-geometry',mod:W}
def sha(p):return hashlib.sha256(p.read_bytes()).hexdigest()
def save(n,v):(EV/n).write_text(json.dumps(v,indent=2,ensure_ascii=False)+'\n')
base=[Path(p).resolve() for p in cfg['LEAN_PATH'].split(':') if Path(p).resolve()!=(W/'objects').resolve()]
assert all(not p.is_relative_to(W) for p in base)
for m in sources:
    for p in base:assert not (p/Path(*m.split('.')).with_suffix('.olean')).is_file(),(m,p)
env=os.environ.copy();env.pop('LEAN_SYSROOT',None);env.pop('LEAN_SRC_PATH',None)
env['LEAN_PATH']=':'.join([str(OBJ)]+list(map(str,base)))
save('environment.json',dict(tool=cfg['tool'],cwd=cfg['cwd'],LEAN_PATH=env['LEAN_PATH'],
    excluded_development_objects=str(W/'objects'),source_search_paths=cfg['source_search_paths']))
cache={};tracked=set(sources.values())|{W/'environment.json',W/'source-freeze.json',Path(__file__).resolve(),EV/'environment.json'}
for dep in ['Mathlib.Geometry.Manifold.ContMDiff.Atlas','Mathlib.Topology.Covering.Basic','Mathlib.Geometry.Manifold.LocalDiffeomorph']:
    name=Path(*dep.split('.')).with_suffix('.olean')
    obj=next(p/name for p in base if (p/name).is_file())
    cache[dep]=dict(object=str(obj),resolved_path=str(obj.resolve()),sha256=sha(obj))
    tracked.add(obj.resolve())
save('explicit-reference-prerequisites.json',cache)
def snapshot():return {str(p):sha(p) for p in sorted(tracked)}
before=snapshot();save('hashes-before.json',before);runs=[]
def run(stage,args):
    t=time.monotonic();r=subprocess.run(args,cwd=cfg['cwd'],env=env,capture_output=True,text=True)
    log=r.stdout+r.stderr;(EV/(stage+'.log')).write_text(log)
    runs.append(dict(stage=stage,command=args,exit_code=r.returncode,diagnostic_bytes=len(log.encode()),seconds=time.monotonic()-t))
    save('runs.json',runs);print(stage,r.returncode,len(log.encode()),flush=True)
    return r.returncode,log
try:
    for m,p in sources.items():
        out=OBJ/Path(*m.split('.')).with_suffix('.olean');out.parent.mkdir(parents=True,exist_ok=True)
        code,log=run(m.split('.')[-1],[cfg['tool'],'-DmaxHeartbeats=4000000','--root='+str(roots[m]),str(p),'-o',str(out)])
        assert code==0 and log=='',log
    audit='''import LocalHomeomorphSmoothing
#print axioms PunctureSmoothing.LocalHomeomorphSmoothing.exists_smooth_structure
#print axioms PunctureSmoothing.LocalHomeomorphSmoothing.exists_euclidean_smooth_structure
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let targets : Array Name := #[`LocalHomeomorphSmoothing, `DifferentialGeometry.Topology.Manifold.CoveringAtlas]
  let allowed : Array Name := #[`propext, `Classical.choice, `Quot.sound]
  liftIO do
    for m in env.header.moduleNames do
      IO.println s!"LOAD\\t{m}\\t{← findOLean m}"
  for (n,_) in env.constants.toList do
    if let some i := env.getModuleIdxFor? n then
      let m := env.header.moduleNames[i.toNat]!
      if targets.contains m then
        let ax ← collectAxioms n
        unless ax.all (allowed.contains ·) do throwError "Unexpected axioms {n}: {ax}"
        liftIO <| IO.println s!"DECL\\t{m}\\t{n}\\t{n.isInternalDetail}\\t{isPrivateName n}\\t{ax.toList}"
'''
    a=EV/'AllDeclarations.lean';a.write_text(audit)
    code,log=run('all-declarations',[cfg['tool'],'-DmaxHeartbeats=4000000','--root='+str(EV),str(a)])
    assert code==0 and 'warning:' not in log,log
    loaded={};decl=[]
    for line in log.splitlines():
        if line.startswith('LOAD\t'):
            _,m,p=line.split('\t');loaded[m]=dict(selected_path=p,resolved_path=str(Path(p).resolve()))
        if line.startswith('DECL\t'):
            _,m,n,i,pr,axs=line.split('\t');decl.append(dict(module=m,name=n,internal=i=='true',private=pr=='true',axioms=[a.strip() for a in axs.strip('[]').split(',') if a.strip()]))
    for m in sources:assert Path(loaded[m]['selected_path'])==OBJ/Path(*m.split('.')).with_suffix('.olean')
    public=[d for d in decl if not(d['internal'] or d['private'])]
    assert sum(d['module']==mod for d in public)==2
    save('actual-loader.json',loaded);save('compiled-declarations.json',decl);save('public-declarations.json',public)
    after=snapshot();save('hashes-after.json',after)
    result=dict(fresh_source_count=2,new_source_count=1,unchanged_reference_source_count=1,
        own_public_count=2,reference_public_count=sum(d['module']==ref for d in public),
        all_declaration_count=len(decl),public_count=len(public),whole_source_zero_diagnostics=True,
        axioms=sorted({a for d in decl for a in d['axioms']}),source_controls_and_explicit_prerequisites_unchanged=before==after,
        actual_loaded_module_count=len(loaded),actual_fresh_loaded_module_count=2,
        author_new_object_fallback_excluded=True,toolchain=subprocess.check_output([cfg['tool'],'--version'],text=True).strip(),
        cache_scope='One unchanged complete reference source and one new consumer rebuilt. Native Mathlib/reference cache paths recorded; only three direct reference prerequisite object hashes frozen. No old-library rebuild or exhaustive old-artifact hash audit claimed.',
        runs=runs,recorded_utc=datetime.now(timezone.utc).isoformat(),**{'pass':before==after})
    save('verification.json',result)
    print('FINAL',result['pass'],len(public),len(decl),flush=True)
except Exception:
    save('verification.json',dict(**{'pass':False},runs=runs,error=traceback.format_exc(),recorded_utc=datetime.now(timezone.utc).isoformat()))
    raise
