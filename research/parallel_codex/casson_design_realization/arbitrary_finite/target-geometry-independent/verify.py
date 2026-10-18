"""Non-author independent target-side geometry; independent six-source dependencies and root-reviewed authored helpers reused."""
from pathlib import Path
from datetime import datetime,timezone
import hashlib,json,os,subprocess,time,traceback
EV=Path(__file__).resolve().parent;W=EV.parent
OBJ=EV/'objects';assert not OBJ.exists();OBJ.mkdir()
M='FiniteTargetGeometry';P=W/(M+'.lean');C=json.loads((W/'environment.json').read_text())
BASE=Path(C['LEAN_PATH'].split(':')[1]);DECOMP=W/'decomposition-independent';HOST=W/'host-phase-root-review';RAD=W/'arbitrary-radius-root-review'
for d in [DECOMP,HOST,RAD]:assert json.loads((d/'verification.json').read_text())['pass']
prefix=[OBJ,DECOMP/'objects',HOST/'objects',RAD/'objects',BASE]
assert all(not (d/(M+'.olean')).exists() for d in prefix[1:])
env=os.environ.copy();env.pop('LEAN_SYSROOT',None);env.pop('LEAN_SRC_PATH',None);env['LEAN_PATH']=':'.join(map(str,prefix))
def sha(p):return hashlib.sha256(p.read_bytes()).hexdigest()
def save(n,v):(EV/n).write_text(json.dumps(v,indent=2,ensure_ascii=False)+'\n')
runs=[]
def run(stage,p,out=None):
 cmd=[C['tool'],'-DautoImplicit=false','-DmaxHeartbeats=4000000','--root='+str(W),str(p)]
 if out:cmd+=['-o',str(out)]
 st=time.monotonic();r=subprocess.run(cmd,cwd=C['cwd'],env=env,capture_output=True,text=True)
 log=r.stdout+r.stderr;(EV/(stage+'.log')).write_text(log);runs.append(dict(stage=stage,command=cmd,exit_code=r.returncode,diagnostic_bytes=len(log.encode()),seconds=time.monotonic()-st));save('runs.json',runs);print(stage,r.returncode,len(log.encode()),flush=True);assert r.returncode==0,log;return log
lc='''open Lean Elab Command in
run_cmd do
  let env ← getEnv
  liftIO do
    for m in env.header.moduleNames do IO.println s!"LOAD\\t{m}\\t{← findOLean m}"
'''
try:
 F=W/(M+'-source-freeze.json');freeze=json.loads(F.read_text());assert freeze['source_sha256']==sha(P)
 author=json.loads((W/'target-geometry-evidence/verification.json').read_text());assert author['pass'] and author['source_sha256']==sha(P)
 save('environment.json',dict(tool=C['tool'],cwd=C['cwd'],LEAN_PATH=env['LEAN_PATH'],excluded_author_target_directory=str(W/'objects'),scope='Non-author independent fresh target. Prior six-source own independent review, root independent review of reviewer-authored phase/radius helpers, and accepted old finite-pair overlay reused read-only'))
 b=EV/'PriorLoader.lean';b.write_text('import FilledBlockDecomposition\nimport HostNormalPhase\n'+lc)
 log=run('prior-loader',b);prior={l.split('\t')[1]:l.split('\t')[2] for l in log.splitlines() if l.startswith('LOAD\t')}
 assert Path(prior['HostNormalPhase']).resolve()==(HOST/'objects/HostNormalPhase.olean').resolve()
 assert all(Path(prior[m]).resolve()==(DECOMP/'objects'/(m+'.olean')).resolve() for m in json.loads((W/'decomposition-source-freeze.json').read_text())['sources'])
 assert Path(prior['ArbitraryRadiusMarkedPair']).resolve()==(RAD/'objects/ArbitraryRadiusMarkedPair.olean').resolve()
 assert M not in prior
 tracked={P,F,Path(__file__).resolve(),W/'environment.json',EV/'environment.json',W/'decomposition-source-freeze.json',W/'HostNormalPhase.lean',W/'HostNormalPhase-source-freeze.json'}
 tracked|={DECOMP/'verification.json',DECOMP/'REVIEW_FREEZE.json',HOST/'verification.json',RAD/'verification.json',W/'verify_target_geometry.py',W/'target-geometry-evidence/verification.json',W/'ArbitraryRadiusMarkedPair.lean',W/'ArbitraryRadiusMarkedPair-source-freeze.json'}
 for m in json.loads((W/'decomposition-source-freeze.json').read_text())['sources']:tracked.add(W/(m+'.lean'))
 syms={}
 for p0 in prior.values():
  p=Path(p0);assert p.is_file()
  for suffix in ['.olean','.olean.private','.olean.server','.ilean']:
   q=p.with_suffix(suffix)
   if q.is_file():
    tracked.add(q.resolve())
    if q.is_symlink():syms[str(q)]=str(q.resolve())
 def snap():return {str(p):sha(p) for p in sorted(tracked)}
 before=snap();save('hashes-before.json',before);save('prior-loader.json',prior);save('overlay-targets.json',syms)
 log=run('whole-source',P,OBJ/(M+'.olean'));assert log==''
 a=EV/'AllDeclarations.lean';a.write_text('import '+M+'\n'+lc+'''open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let allowed : Array Name := #[`propext, `Classical.choice, `Quot.sound]
  for (n,_) in env.constants.toList do
    if let some i := env.getModuleIdxFor? n then
      if env.header.moduleNames[i.toNat]! == `FiniteTargetGeometry then
        let ax ← collectAxioms n
        unless ax.all (allowed.contains ·) do throwError "Unexpected axioms {n}: {ax}"
        liftIO <| IO.println s!"DECL\\t{n}\\t{n.isInternalDetail}\\t{isPrivateName n}\\t{ax.toList}"
''')
 log=run('all-declarations',a);assert 'warning:' not in log
 loaded={l.split('\t')[1]:l.split('\t')[2] for l in log.splitlines() if l.startswith('LOAD\t')}
 assert Path(loaded[M])==OBJ/(M+'.olean');assert all(loaded[m]==p for m,p in prior.items());assert set(loaded)==set(prior)|{M}
 decl=[]
 for l in log.splitlines():
  if l.startswith('DECL\t'):
   _,n,i,pr,axs=l.split('\t');decl.append(dict(name=n,internal=i=='true',private=pr=='true',axioms=[x.strip() for x in axs.strip('[]').split(',') if x.strip()]))
 pub=[d for d in decl if not(d['internal'] or d['private'])];assert len(pub)==17 and len(decl)==40
 assert len(decl)==author['all_compiled_count'] and len(pub)==author['public_count']
 after=snap();assert before==after;assert all(Path(p).resolve()==Path(t) for p,t in syms.items())
 save('hashes-after.json',after);save('compiled-declarations.json',decl);save('public-declarations.json',pub);save('actual-loader.json',loaded)
 v=dict(**{'pass':True},source=str(P),source_sha256=sha(P),fresh_source_count=1,whole_source_zero_diagnostics=True,all_compiled_count=len(decl),public_count=len(pub),axioms=sorted({x for d in decl for x in d['axioms']}),actual_loader_count=len(loaded),frozen_readonly_artifact_count=len(before),source_control_and_prior_cache_hashes_unchanged=True,overlay_targets_unchanged=True,author_target_fallback_excluded=True,old_dependencies_rebuilt=False,non_author_independent_target_review=True,reviewer_authored_phase_and_radius_helpers=True,scope='Non-author independent one complete target/all native declarations. Six dependencies from accepted own independent six-source review; phase/radius authored by reviewer but selected from root independent review. Old finite-pair/package overlay reused read-only and not rebuilt. No global marked pair is claimed in this source.',runs=runs,recorded_utc=datetime.now(timezone.utc).isoformat());save('verification.json',v);print('FINAL PASS',len(decl),len(pub),len(loaded),len(before),flush=True)
except Exception:
 save('verification.json',dict(**{'pass':False},error=traceback.format_exc(),runs=runs,recorded_utc=datetime.now(timezone.utc).isoformat()));raise
