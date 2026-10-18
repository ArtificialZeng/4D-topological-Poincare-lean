"""Non-author independent fresh six actual decomposition sources; all native declarations.
Accepted independent caches are frozen read-only, not rebuilt or re-reviewed here.
"""
from pathlib import Path
from datetime import datetime,timezone
import hashlib,json,os,subprocess,time,traceback
EV=Path(__file__).resolve().parent
W=EV.parent
R=W.parents[3]
OBJ=EV/'objects';assert not OBJ.exists();OBJ.mkdir()
MODS=['FiniteMarkedPairBase','LocalizedKinkBlocks','LocalizedParentEmbedding','ParentBlockDecomposition','LocalizedFilledBlocks','FilledBlockDecomposition']
C=json.loads((W/'environment.json').read_text())
BASE=Path(C['LEAN_PATH'].split(':')[1])
RAD=W/'arbitrary-radius-root-review'/'objects'
assert (RAD/'ArbitraryRadiusMarkedPair.olean').is_file()
assert all(not (b/(m+'.olean')).exists() for b in [BASE,RAD] for m in MODS)
env=os.environ.copy();env.pop('LEAN_SYSROOT',None);env.pop('LEAN_SRC_PATH',None)
env['LEAN_PATH']=':'.join(map(str,[OBJ,RAD,BASE]))
def sha(p):return hashlib.sha256(p.read_bytes()).hexdigest()
def save(n,v):(EV/n).write_text(json.dumps(v,indent=2,ensure_ascii=False)+'\n')
runs=[]
def run(stage,p,out=None):
 cmd=[C['tool'],'-DautoImplicit=false','-DmaxHeartbeats=4000000','--root='+str(W),str(p)]
 if out:cmd+=['-o',str(out)]
 st=time.monotonic();r=subprocess.run(cmd,cwd=C['cwd'],env=env,capture_output=True,text=True)
 log=r.stdout+r.stderr;(EV/(stage+'.log')).write_text(log)
 runs.append(dict(stage=stage,command=cmd,exit_code=r.returncode,diagnostic_bytes=len(log.encode()),seconds=time.monotonic()-st));save('runs.json',runs);print(stage,r.returncode,len(log.encode()),flush=True)
 assert r.returncode==0,log
 return log
loadcode='''open Lean Elab Command in
run_cmd do
  let env ← getEnv
  liftIO do
    for m in env.header.moduleNames do
      IO.println s!"LOAD\\t{m}\\t{← findOLean m}"
'''
try:
 author_pass=json.loads((W/'decomposition-author-evidence/verification.json').read_text());assert author_pass['pass']
 freeze_path=W/'decomposition-source-freeze.json'
 freeze=json.loads(freeze_path.read_text())
 assert all(sha(W/(m+'.lean'))==freeze['sources'][m]['sha256'] for m in MODS)
 save('environment.json',dict(tool=C['tool'],cwd=C['cwd'],LEAN_PATH=env['LEAN_PATH'],excluded_development_objects=str(W/'objects'),accepted_radius_peer=str(W/'arbitrary-radius-root-review/verification.json'),accepted_full_finite_pair_peer_overlay=str(BASE),scope='Non-author independent rebuild of six targets; accepted radius root-review and finite-pair peer prerequisites reused. Reviewer authored the radius helper, not these six targets.'))
 boot=EV/'LoadPrerequisites.lean';boot.write_text('import ArbitraryRadiusMarkedPair\n'+loadcode)
 log=run('prerequisite-loader',boot)
 prior={l.split('\t')[1]:l.split('\t')[2] for l in log.splitlines() if l.startswith('LOAD\t')}
 assert Path(prior['ArbitraryRadiusMarkedPair']).resolve()==(RAD/'ArbitraryRadiusMarkedPair.olean').resolve()
 tracked={W/(m+'.lean') for m in MODS}
 tracked|={freeze_path,W/'environment.json',Path(__file__).resolve(),EV/'environment.json',W/'verify_decomposition.py',W/'decomposition-author-evidence/verification.json',W/'ArbitraryRadiusMarkedPair.lean',W/'ArbitraryRadiusMarkedPair-source-freeze.json',W/'arbitrary-radius-root-review/verification.json'}
 symlinks={};loaded=[]
 for m,p0 in prior.items():
  p=Path(p0);assert p.is_file()
  loaded.append(dict(module=m,selected_path=str(p),resolved_path=str(p.resolve()),sha256=sha(p)))
  for suffix in ['.olean','.olean.private','.olean.server','.ilean']:
   q=p.with_suffix(suffix)
   if q.is_file():
    tracked.add(q.resolve())
    if q.is_symlink():symlinks[str(q)]=str(q.resolve())
 for m in MODS:
  assert m not in prior
 def snap():return {str(p):sha(p) for p in sorted(tracked)}
 before=snap();save('hashes-before.json',before);save('readonly-prior-loader.json',loaded);save('readonly-overlay-targets.json',symlinks)
 for m in MODS:
  log=run(m,W/(m+'.lean'),OBJ/(m+'.olean'));assert log=='',log
 audit=EV/'AllDeclarations.lean'
 a='\n'.join('import '+m for m in MODS)+'\n'+loadcode
 names=', '.join('`'+m for m in MODS)
 a+='''open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let mods : Array Name := #['''+names+''']
  let allowed : Array Name := #[`propext, `Classical.choice, `Quot.sound]
  for (n,_) in env.constants.toList do
    if let some i := env.getModuleIdxFor? n then
      let m := env.header.moduleNames[i.toNat]!
      if mods.contains m then
        let ax ← collectAxioms n
        unless ax.all (allowed.contains ·) do throwError "Unexpected axioms {n}: {ax}"
        liftIO <| IO.println s!"DECL\\t{m}\\t{n}\\t{n.isInternalDetail}\\t{isPrivateName n}\\t{ax.toList}"
'''
 audit.write_text(a);log=run('all-declarations',audit);assert 'warning:' not in log
 final={l.split('\t')[1]:l.split('\t')[2] for l in log.splitlines() if l.startswith('LOAD\t')}
 for m in MODS:assert Path(final[m]).resolve()==(OBJ/(m+'.olean')).resolve()
 assert all(final[m]==p for m,p in prior.items())
 assert set(final)==set(prior)|set(MODS)
 decl=[]
 for l in log.splitlines():
  if l.startswith('DECL\t'):
   _,m,n,i,p,axs=l.split('\t');decl.append(dict(module=m,name=n,internal=i=='true',private=p=='true',axioms=[x.strip() for x in axs.strip('[]').split(',') if x.strip()]))
 pub=[d for d in decl if not(d['internal'] or d['private'])]
 assert all(any(d['module']==m for d in pub) for m in MODS)
 assert len(decl)==author_pass['all_compiled_count'] and len(pub)==author_pass['public_count']
 after=snap();assert before==after
 assert all(Path(p).resolve()==Path(t) for p,t in symlinks.items())
 save('hashes-after.json',after);save('actual-loader.json',final);save('compiled-declarations.json',decl);save('public-declarations.json',pub)
 save('verification.json',dict(**{'pass':True},fresh_source_count=len(MODS),all_complete_sources_zero_diagnostics=True,all_compiled_count=len(decl),public_count=len(pub),counts_by_module={m:dict(compiled=sum(d['module']==m for d in decl),public=sum(d['module']==m for d in pub)) for m in MODS},axioms=sorted({x for d in decl for x in d['axioms']}),sources=freeze['sources'],actual_loader_count=len(final),frozen_readonly_artifact_count=len(before),source_control_and_prior_cache_hashes_unchanged=True,namespace_overlay_targets_unchanged=True,author_development_target_fallback_excluded=True,prior_caches_rebuilt=False,independent_six_source_non_author_review=True,reviewer_authored_radius_helper=True,scope='Non-author independent six-source whole builds and all private/generated/public declarations. Reviewer-authored ArbitraryRadiusMarkedPair is reused from ROOT independent review, explicitly not a new independent target. Old peer caches actual loader/sidecars frozen, not rebuilt.',runs=runs,recorded_utc=datetime.now(timezone.utc).isoformat()))
 print('FINAL PASS',len(decl),len(pub),len(final),len(before),flush=True)
except Exception:
 save('verification.json',dict(**{'pass':False},error=traceback.format_exc(),runs=runs,recorded_utc=datetime.now(timezone.utc).isoformat()));raise
