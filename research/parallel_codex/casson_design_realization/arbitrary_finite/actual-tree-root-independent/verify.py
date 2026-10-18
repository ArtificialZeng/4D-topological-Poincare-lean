from pathlib import Path
from datetime import datetime,timezone
import json,hashlib,os,subprocess,time,traceback
EV=Path(__file__).resolve().parent;W=EV.parent;ROOT=W.parents[3]
MODS=['ActualFiniteCaps','ActualTreeRegions'];OBJ=EV/'objects';assert not OBJ.exists();OBJ.mkdir()
C=json.loads((W/'tree-regions-development/environment.json').read_text())
BASE=W/'tree-regions-development/dependency-overlay'
assert BASE.is_dir() and all(not (BASE/(m+'.olean')).exists() for m in MODS)
env=os.environ.copy();env.pop('LEAN_SYSROOT',None);env.pop('LEAN_SRC_PATH',None);env['LEAN_PATH']=str(OBJ)+':'+str(BASE)
def sha(p):return hashlib.sha256(p.read_bytes()).hexdigest()
def save(n,v):(EV/n).write_text(json.dumps(v,indent=2,ensure_ascii=False)+'\n')
freeze=W/'actual-tree-source-freeze.json';F=json.loads(freeze.read_text())
for m in MODS:assert sha(W/(m+'.lean'))==F['sources'][m]['sha256']
deps={
 'ArbitraryChildReplacement':W/'ArbitraryChildReplacement.lean',
 'ComponentFibers':W.parents[1]/'casson_decomposition_ends/ComponentFibers.lean',
 'ActualTreeEnds':W.parents[1]/'casson_geometric_control/ActualTreeEnds.lean',
 'Poincare4D.BranchingData':ROOT/'stable435/formal/Poincare4D/BranchingData.lean'}
track={freeze,Path(__file__).resolve(),Path(C['tool']),W/'tree-regions-development/environment.json'}|{W/(m+'.lean') for m in MODS}
reused={}
for m,s in deps.items():
 o=BASE/Path(*m.split('.')).with_suffix('.olean');assert o.is_file()
 track|={s,o.resolve()};reused[m]=dict(source=str(s),source_sha256=sha(s),object=str(o),resolved=str(o.resolve()),object_sha256=sha(o))
for p in [W/'child-replacement-root-independent/verification.json',W.parents[1]/'casson_decomposition_ends_peer_review/evidence-20261017T170539/verification.json']:
 assert json.loads(p.read_text())['pass'];track.add(p)
save('direct-reused-prerequisites.json',reused)
save('environment.json',dict(tool=C['tool'],cwd=C['cwd'],LEAN_PATH=env['LEAN_PATH'],cache_scope='Exact accepted old prerequisite caches reused read-only; whole new two-source batch fresh; no old cache rebuild claimed',excluded_development_objects=str(W/'tree-regions-development/objects'),reused_dependency_roots=C['reused_dependency_roots']))
track.add(EV/'environment.json')
def snapshot():return {str(p):sha(p) for p in sorted(track)}
before=snapshot();save('hashes-before.json',before);runs=[]
def run(stage,args):
 st=time.monotonic();r=subprocess.run(args,cwd=C['cwd'],env=env,capture_output=True,text=True);log=r.stdout+r.stderr
 (EV/(stage+'.log')).write_text(log);runs.append(dict(stage=stage,command=args,exit_code=r.returncode,diagnostic_bytes=len(log.encode()),seconds=time.monotonic()-st));save('runs.json',runs);print(stage,r.returncode,len(log.encode()),flush=True);return r.returncode,log
try:
 for m in MODS:
  code,log=run(m,[C['tool'],'-DautoImplicit=false','-DmaxHeartbeats=2000000','--root='+str(W),str(W/(m+'.lean')),'-o',str(OBJ/(m+'.olean'))]);assert code==0 and log=='',log
 a=EV/'AllDeclarations.lean';a.write_text('''import ActualTreeRegions
#print axioms Poincare4D.CassonDesignRealization.ArbitraryTree.actualRegions
#print axioms Poincare4D.CassonDesignRealization.ArbitraryTree.region_layer_cover
#print axioms Poincare4D.CassonDesignRealization.ArbitraryTree.quotient_rootOuter_injective
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let targets : Array Name := #[`ActualFiniteCaps, `ActualTreeRegions]
  let allowed : Array Name := #[`propext, `Classical.choice, `Quot.sound]
  liftIO do
    for m in env.header.moduleNames do
      IO.println s!"LOAD\t{m}\t{← findOLean m}"
  for (n,_) in env.constants.toList do
    if let some i := env.getModuleIdxFor? n then
      let m := env.header.moduleNames[i.toNat]!
      if targets.contains m then
        let ax ← collectAxioms n
        unless ax.all (allowed.contains ·) do throwError "Unexpected axioms {n}: {ax}"
        liftIO <| IO.println s!"DECL\t{m}\t{n}\t{n.isInternalDetail}\t{isPrivateName n}\t{ax.toList}"
''')
 code,log=run('all-declarations',[C['tool'],'-DmaxHeartbeats=4000000','--root='+str(EV),str(a)]);assert code==0 and 'warning:' not in log,log
 loaded={};decl=[]
 for l in log.splitlines():
  if l.startswith('LOAD\t'):
   _,m,p=l.split('\t');loaded[m]=dict(selected=p,resolved=str(Path(p).resolve()))
  if l.startswith('DECL\t'):
   _,m,n,i,pr,axs=l.split('\t');decl.append(dict(module=m,name=n,internal=i=='true',private=pr=='true',axioms=[x.strip() for x in axs.strip('[]').split(',') if x.strip()]))
 for m in MODS:assert Path(loaded[m]['selected'])==OBJ/(m+'.olean')
 for m,d in reused.items():assert loaded[m]['resolved']==d['resolved']
 assert all(not Path(d['resolved']).is_relative_to(W/'tree-regions-development/objects') for d in loaded.values())
 public=[d for d in decl if not(d['internal'] or d['private'])]
 counts={m:dict(all_compiled=sum(d['module']==m for d in decl),public=sum(d['module']==m for d in public)) for m in MODS}
 after=snapshot();save('hashes-after.json',after);save('actual-loader.json',loaded);save('compiled-declarations.json',decl);save('public-declarations.json',public)
 v=dict(fresh_source_count=2,source_sha256={m:sha(W/(m+'.lean')) for m in MODS},module_counts=counts,all_compiled_count=len(decl),public_count=len(public),axioms=sorted({a for d in decl for a in d['axioms']}),actual_loader_count=len(loaded),scoped_hash_count=len(before),scoped_hashes_unchanged=before==after,whole_sources_zero_diagnostics=True,development_target_fallback_excluded=True,author_verification=False,independent_review=True,reviewer="root; nonauthor of both new tree sources",runs=runs,recorded_utc=datetime.now(timezone.utc).isoformat(),**{'pass':before==after})
 save('verification.json',v);print('FINAL',v['pass'],counts,len(decl),len(public),flush=True)
except Exception:
 save('verification.json',dict(**{'pass':False},runs=runs,error=traceback.format_exc()));raise
