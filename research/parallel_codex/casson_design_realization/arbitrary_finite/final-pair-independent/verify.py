"""Independent fresh root-authored final marked-pair assembly; seven prerequisites were authored by this reviewer."""
from pathlib import Path
from datetime import datetime,timezone
import hashlib,json,os,subprocess,time,traceback

EV=Path(__file__).resolve().parent;W=EV.parent;ROOT=W.parents[3]
MOD='FiniteMarkedPair';P=W/(MOD+'.lean')
OBJ=EV/'objects';assert not OBJ.exists();OBJ.mkdir()
C=json.loads((W/'environment.json').read_text())
base=[Path(p).resolve() for p in C['LEAN_PATH'].split(':') if Path(p).resolve()!=(W/'objects').resolve()]
assert len(base)==1 and 'casson_finite_standard_pair_peer_review' in str(base[0])
assert not (base[0]/(MOD+'.olean')).exists()
base=[W/'target-geometry-evidence/objects',W/'decomposition-independent/objects',W/'host-phase-root-review/objects',W/'arbitrary-radius-root-review/objects']+base
assert all(p.is_dir() for p in base)
assert all(not (p/(MOD+'.olean')).exists() for p in base)
AV=W/'final-pair-author-evidence/verification.json'
assert json.loads(AV.read_text())['pass']
env=os.environ.copy();env.pop('LEAN_SYSROOT',None);env.pop('LEAN_SRC_PATH',None)
env['LEAN_PATH']=':'.join([str(OBJ)]+list(map(str,base)))
def sha(p):return hashlib.sha256(p.read_bytes()).hexdigest()
assert json.loads(AV.read_text())['source_sha256']==sha(P)
def save(n,v):(EV/n).write_text(json.dumps(v,indent=2,ensure_ascii=False)+'\n')
save('environment.json',dict(tool=C['tool'],cwd=C['cwd'],LEAN_PATH=env['LEAN_PATH'],excluded_normal_objects=str(W/'objects'),source_search_paths=C['source_search_paths']))
F=W/(MOD+'-source-freeze.json');freeze=json.loads(F.read_text());assert freeze['source_sha256']==sha(P)
tracked={P,F,W/'environment.json',EV/'environment.json',Path(__file__).resolve(),AV}
deps={}
for m,source in [('FilledBlockDecomposition',W/'FilledBlockDecomposition.lean'),('HostNormalPhase',W/'HostNormalPhase.lean'),('FiniteTargetGeometry',W/'FiniteTargetGeometry.lean'),('DifferentialGeometry.Topology.Quotient.SameFibers',ROOT/'stable435/differential-geometry/DifferentialGeometry/Topology/Quotient/SameFibers.lean')]:
    rel=Path(*m.split('.')).with_suffix('.olean');p=next((b/rel for b in base if (b/rel).is_file()),None);assert p is not None
    tracked|={source,p.resolve()};deps[m]=dict(source=str(source),source_sha256=sha(source),selected_object=str(p),resolved_object=str(p.resolve()),object_sha256=sha(p))
save('direct-reused-prerequisites.json',deps)
def snapshot():return {str(p):sha(p) for p in sorted(tracked)}
before=snapshot();save('hashes-before.json',before);runs=[]
def run(stage,args):
    st=time.monotonic();r=subprocess.run(args,cwd=C['cwd'],env=env,capture_output=True,text=True);log=r.stdout+r.stderr
    (EV/(stage+'.log')).write_text(log);runs.append(dict(stage=stage,command=args,exit_code=r.returncode,diagnostic_bytes=len(log.encode()),seconds=time.monotonic()-st));save('runs.json',runs);print(stage,r.returncode,len(log.encode()),flush=True);return r.returncode,log
try:
    code,log=run('whole-source',[C['tool'],'-DautoImplicit=false','-DmaxHeartbeats=2000000','--root='+str(W),str(P),'-o',str(OBJ/(MOD+'.olean'))]);assert code==0 and log=='',log
    audit='''import FiniteMarkedPair
#print axioms Poincare4D.CassonDesignRealization.ArbitraryFinite.exists_actual_finite_marked_pair
#print axioms Poincare4D.CassonDesignRealization.ArbitraryFinite.finitePair_outer
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let allowed : Array Name := #[`propext, `Classical.choice, `Quot.sound]
  liftIO do
    for m in env.header.moduleNames do
      IO.println s!"LOAD\\t{m}\\t{← findOLean m}"
  for (n,_) in env.constants.toList do
    if let some i := env.getModuleIdxFor? n then
      if env.header.moduleNames[i.toNat]! == `FiniteMarkedPair then
        let ax ← collectAxioms n
        unless ax.all (allowed.contains ·) do throwError "Unexpected axioms {n}: {ax}"
        liftIO <| IO.println s!"DECL\\t{n}\\t{n.isInternalDetail}\\t{isPrivateName n}\\t{ax.toList}"
'''
    a=EV/'AllDeclarations.lean';a.write_text(audit);code,log=run('all-declarations',[C['tool'],'-DmaxHeartbeats=4000000','--root='+str(EV),str(a)]);assert code==0 and 'warning:' not in log,log
    loaded={};decl=[]
    for l in log.splitlines():
        if l.startswith('LOAD\t'):
            _,m,p=l.split('\t');loaded[m]=dict(selected_path=p,resolved_path=str(Path(p).resolve()))
        if l.startswith('DECL\t'):
            _,n,i,pr,axs=l.split('\t');decl.append(dict(name=n,internal=i=='true',private=pr=='true',axioms=[x.strip() for x in axs.strip('[]').split(',') if x.strip()]))
    assert Path(loaded[MOD]['selected_path'])==OBJ/(MOD+'.olean')
    for m,d in deps.items():assert loaded[m]['resolved_path']==d['resolved_object']
    assert all(not Path(d['resolved_path']).is_relative_to(W/'objects') for d in loaded.values())
    public=[d for d in decl if not(d['internal'] or d['private'])];assert len(public)>0
    after=snapshot();save('hashes-after.json',after);save('actual-loader.json',loaded);save('compiled-declarations.json',decl);save('public-declarations.json',public)
    v=dict(review_role='independent-nonauthor-root-target',reviewer_authored_prerequisites=['FiniteMarkedPairBase','LocalizedKinkBlocks','LocalizedParentEmbedding','ParentBlockDecomposition','LocalizedFilledBlocks','FilledBlockDecomposition','FiniteTargetGeometry'],independent_new_semantic_and_kernel_scope='FiniteMarkedPair only; prerequisites reused read-only, reviewer authorship explicitly excluded from new independent conclusion',source=str(P),source_sha256=sha(P),fresh_source_count=1,whole_source_zero_diagnostics=True,public_count=len(public),all_compiled_count=len(decl),axioms=sorted({x for d in decl for x in d['axioms']}),actual_loader_count=len(loaded),normal_author_target_fallback_excluded=True,source_control_and_direct_cache_hashes_unchanged=before==after,tracked_hash_count=len(before),cache_scope='Accepted decomposition independent, phase/radius root-independent, target author and old finite-pair peer overlays reused read-only; exact direct reused source/object hashes frozen, actual transitive loader paths recorded. No old-source or whole-cache rebuild claimed.',runs=runs,recorded_utc=datetime.now(timezone.utc).isoformat(),**{'pass':before==after})
    save('verification.json',v);print('FINAL',v['pass'],len(public),len(decl),flush=True)
except Exception:
    save('verification.json',dict(**{'pass':False},runs=runs,error=traceback.format_exc(),recorded_utc=datetime.now(timezone.utc).isoformat()));raise
