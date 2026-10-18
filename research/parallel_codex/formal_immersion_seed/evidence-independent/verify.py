"""Non-author fresh validation of the root's three frozen formal-input sources.

The atlas bridge and unchanged reference proof are reused from their explicitly
accepted author gate. They are not represented as newly independently proved.
"""
from pathlib import Path
from datetime import datetime,timezone
import hashlib,json,os,subprocess,time,traceback

EV=Path(__file__).resolve().parent
W=EV.parent
ROOT=W.parents[2]
OBJ=EV/'objects';assert not OBJ.exists();OBJ.mkdir()
cfg=json.loads((W/'environment.json').read_text())
freeze=json.loads((W/'SOURCE_FREEZE.json').read_text())
order=['FormalImmersionSeed','FormalImmersionPullback','OpenImmersionConsumer']
assert set(freeze['sources'])=={m+'.lean' for m in order}
def sha(p):return hashlib.sha256(p.read_bytes()).hexdigest()
def save(n,v):(EV/n).write_text(json.dumps(v,indent=2,ensure_ascii=False)+'\n')
for m in order:assert sha(W/(m+'.lean'))==freeze['sources'][m+'.lean']
atlas=ROOT/'research/parallel_codex/local_homeomorph_smoothing'
av=json.loads((atlas/'evidence/verification.json').read_text());assert av['pass']
af=json.loads((atlas/'source-freeze.json').read_text())
for p,h in af['sources'].items():assert sha(Path(p))==h,p

# A shallow reference overlay is necessary because Lean resolves the first
# matching namespace root. Fill the reference tree read-only, overriding only
# the accepted CoveringAtlas leaf. No root author object directory is used.
native=ROOT/'stable435/differential-geometry/.lake/build/lib/lean'
refmod='DifferentialGeometry.Topology.Manifold.CoveringAtlas'
refrelative=Path(*refmod.split('.')).with_suffix('.olean')
refobj=atlas/'evidence/objects'/refrelative
links={}
def link(p,q):
    q.parent.mkdir(parents=True,exist_ok=True);q.symlink_to(p.resolve());links[str(q)]=str(p.resolve())
def overlay(src,dst,parts):
    dst.mkdir(parents=True,exist_ok=True)
    if parts:
        for p in src.iterdir():
            if p.name!=parts[0]:link(p,dst/p.name)
        overlay(src/parts[0],dst/parts[0],parts[1:])
    else:
        for p in src.iterdir():link(p,dst/p.name)
overlay(native/'DifferentialGeometry',OBJ/'DifferentialGeometry',['Topology','Manifold'])
if (OBJ/refrelative).is_symlink():(OBJ/refrelative).unlink()
link(refobj,OBJ/refrelative)
atlasobj=atlas/'evidence/objects/LocalHomeomorphSmoothing.olean'
link(atlasobj,OBJ/'LocalHomeomorphSmoothing.olean')
save('overlay-links.json',links)
base=[Path(p).resolve() for p in cfg['LEAN_PATH'].split(':') if Path(p).resolve()!=(W/'objects').resolve()]
assert all(not p.is_relative_to(W) for p in base)
for m in order:
    for p in base:assert not (p/(m+'.olean')).is_file(),('forbidden root fallback',m,p)
env=os.environ.copy();env.pop('LEAN_SYSROOT',None);env.pop('LEAN_SRC_PATH',None)
env['LEAN_PATH']=':'.join([str(OBJ)]+list(map(str,base)))
save('environment.json',dict(tool=cfg['tool'],cwd=cfg['cwd'],LEAN_PATH=env['LEAN_PATH'],
    excluded_root_author_object_directory=str(W/'objects'),
    reused_atlas_author_objects=[str(refobj),str(atlasobj)],
    source_search_paths=cfg['source_search_paths']))
tracked={W/(m+'.lean') for m in order}
tracked|={W/'environment.json',W/'SOURCE_FREEZE.json',W/'SOURCE_CONTRACT.md',Path(__file__).resolve(),
          EV/'environment.json',EV/'overlay-links.json',atlas/'LocalHomeomorphSmoothing.lean',
          atlas/'source-freeze.json',atlas/'evidence/verification.json',refobj,atlasobj,
          ROOT/'stable435/differential-geometry/DifferentialGeometry/Topology/Manifold/CoveringAtlas.lean'}
cache={}
for dep in ['Poincare4D.Freedman.Smoothing.Microbundle.ActualMilnorConsumer',
            'Poincare4D.Freedman.Smoothing.Microbundle.PullbackBundleMaps',
            'Poincare4D.Freedman.Smoothing.Microbundle.BundleMapLocalEquivalence']:
    rel=Path(*dep.split('.'))
    obj=next(p/rel.with_suffix('.olean') for p in base if (p/rel.with_suffix('.olean')).is_file())
    src=ROOT/'stable435/formal'/rel.with_suffix('.lean')
    tracked|={obj.resolve(),src}
    cache[dep]=dict(source=str(src),source_sha256=sha(src),object=str(obj),resolved_path=str(obj.resolve()),object_sha256=sha(obj))
save('direct-canonical-prerequisites.json',cache)
def snapshot():return {str(p):sha(p) for p in sorted(tracked)}
def link_snapshot():return {p:str(Path(p).resolve()) for p in links}
before=snapshot();links_before=link_snapshot();save('hashes-before.json',before)
runs=[]
def run(stage,cmd):
    t=time.monotonic();r=subprocess.run(cmd,cwd=cfg['cwd'],env=env,capture_output=True,text=True)
    log=r.stdout+r.stderr;(EV/(stage+'.log')).write_text(log)
    runs.append(dict(stage=stage,command=cmd,exit_code=r.returncode,diagnostic_bytes=len(log.encode()),seconds=time.monotonic()-t))
    save('runs.json',runs);print(stage,r.returncode,len(log.encode()),flush=True)
    return r.returncode,log
try:
    for m in order:
        code,log=run(m,[cfg['tool'],'-DmaxHeartbeats=4000000','--root='+str(W),str(W/(m+'.lean')),'-o',str(OBJ/(m+'.olean'))])
        assert code==0 and log=='',log
    audit='''import OpenImmersionConsumer
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let targets : Array Name := #[`FormalImmersionSeed, `FormalImmersionPullback, `OpenImmersionConsumer]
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
    p=EV/'AllDeclarations.lean';p.write_text(audit)
    code,log=run('all-declarations',[cfg['tool'],'-DmaxHeartbeats=4000000','--root='+str(EV),str(p)])
    assert code==0 and 'warning:' not in log,log
    loaded={};decl=[]
    for l in log.splitlines():
        if l.startswith('LOAD\t'):
            _,m,path=l.split('\t');loaded[m]=dict(selected_path=path,resolved_path=str(Path(path).resolve()))
        if l.startswith('DECL\t'):
            _,m,n,i,pr,axs=l.split('\t');decl.append(dict(module=m,name=n,internal=i=='true',private=pr=='true',axioms=[x.strip() for x in axs.strip('[]').split(',') if x.strip()]))
    for m in order:
        assert Path(loaded[m]['selected_path'])==OBJ/(m+'.olean')
        assert not (OBJ/(m+'.olean')).is_symlink()
    assert loaded[refmod]['resolved_path']==str(refobj.resolve())
    assert loaded['LocalHomeomorphSmoothing']['resolved_path']==str(atlasobj.resolve())
    for dep,rec in cache.items():assert loaded[dep]['resolved_path']==rec['resolved_path']
    assert all(not Path(rec['resolved_path']).is_relative_to(W/'objects') for rec in loaded.values())
    public=[d for d in decl if not(d['internal'] or d['private'])]
    after=snapshot();save('hashes-after.json',after)
    save('actual-loader.json',loaded);save('compiled-declarations.json',decl);save('public-declarations.json',public)
    result=dict(fresh_root_sources=3,whole_source_zero_diagnostics=True,
        public_count=len(public),all_declaration_count=len(decl),
        module_counts={m:dict(public=sum(d['module']==m for d in public),all=sum(d['module']==m for d in decl)) for m in order},
        axioms=sorted({x for d in decl for x in d['axioms']}),
        actual_loaded_module_count=len(loaded),actual_root_fresh_loaded_count=3,
        source_control_and_direct_prerequisite_hashes_unchanged=before==after,
        reference_overlay_links_unchanged=links_before==link_snapshot(),tracked_hash_count=len(before),
        author_root_three_object_fallback_excluded=True,
        root_three_non_author_independent_review=True,
        atlas_two_non_author_independent_review=False,
        cache_scope='Root three whole sources newly compiled. Previously author-verified atlas bridge and unchanged reference atlas reused explicitly. Existing native/canonical/reference caches reused read-only; actual loader paths recorded, only selected new/direct prerequisite sources and main objects hashed, no whole-cache scan.',
        runs=runs,recorded_utc=datetime.now(timezone.utc).isoformat(),
        **{'pass':before==after and links_before==link_snapshot()})
    save('verification.json',result);print('FINAL',result['pass'],len(public),len(decl),flush=True)
except Exception:
    save('verification.json',dict(**{'pass':False},runs=runs,error=traceback.format_exc(),recorded_utc=datetime.now(timezone.utc).isoformat()))
    raise
