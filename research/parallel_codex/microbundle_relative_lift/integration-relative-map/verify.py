"""Fresh6+umbrella; enumerate and audit all697 canonical modules.
Existing691 native modules are read-only prerequisites, not rebuilt here.
"""
from pathlib import Path
from datetime import datetime,timezone
import hashlib,json,os,subprocess,time,traceback
EV=Path(__file__).resolve().parent;W=EV.parent;ROOT=W.parents[2];FORMAL=ROOT/'stable435/formal'
OBJ=EV/'fresh-objects';assert not OBJ.exists();OBJ.mkdir()
P=json.loads((EV/'promotion.json').read_text());old=json.loads((EV/'old-canonical-hashes.json').read_text())
RESEARCH=json.loads((EV/'research-input-hashes.json').read_text())
C=json.loads((W/'integration/environment.json').read_text())
TOOL=C['tool'];native_paths=C['LEAN_PATH'].split(':')[1:]
assert all('/research/' not in p for p in native_paths)
env=os.environ.copy()
for k in ['LEAN_SYSROOT','LEAN_SRC_PATH']:env.pop(k,None)
env['LEAN_PATH']=':'.join([str(OBJ)]+native_paths)
NATIVE=FORMAL/'.lake/build/lib/lean';mods={x['module']:ROOT/x['promoted'] for x in P['sources']}
sha=lambda p:hashlib.sha256(p.read_bytes()).hexdigest()
save=lambda n,v:(EV/n).write_text(json.dumps(v,indent=2)+'\n')
runs=[];tracked={};overlay={}
def family(p):return sorted(set([p]+list(p.parent.glob(p.name+'.*'))+list(p.parent.glob(p.stem+'.ir*'))+list(p.parent.glob(p.stem+'.ilean'))))
def run(stage,p,out=None):
 cmd=[TOOL,'-DautoImplicit=false','-DmaxHeartbeats=8000000','--root='+str(FORMAL if out else EV),str(p)]
 if out:out.parent.mkdir(parents=True,exist_ok=True);cmd+=['-o',str(out)]
 st=time.monotonic();r=subprocess.run(cmd,cwd=FORMAL,env=env,capture_output=True,text=True);log=r.stdout+r.stderr;(EV/(stage+'.log')).write_text(log)
 runs.append(dict(stage=stage,command=cmd,exit_code=r.returncode,diagnostic_bytes=len(log.encode()),seconds=time.monotonic()-st));save('runs.json',runs);print(stage,r.returncode,len(log.encode()),flush=True)
 assert r.returncode==0,log
 if out:assert log==''
 return log
lc='''open Lean Elab Command in
run_cmd do
  let env ← getEnv
  liftIO do
    for m in env.header.moduleNames do IO.println s!"LOAD\\t{m}\\t{← findOLean m}"
'''
try:
 assert len(old)==691 and len(mods)==6
 for p0,h in old.items():
  p=ROOT/p0;assert sha(p)==h;tracked[str(p)]=h
  q=NATIVE/p.relative_to(FORMAL).with_suffix('.olean');assert q.is_file()
  for a in family(q):
   b=(OBJ/q.relative_to(NATIVE)).parent/a.name;b.parent.mkdir(parents=True,exist_ok=True);b.symlink_to(a.resolve());overlay[str(b)]=str(a.resolve());tracked[str(a.resolve())]=sha(a)
 for x in P['sources']:
  for k in ['original','promoted']:
   p=ROOT/x[k];assert sha(p)==x[k+'_sha256'];tracked[str(p)]=sha(p)
  assert not (NATIVE/Path(*x['module'].split('.')).with_suffix('.olean')).exists()
  assert all(not (Path(d)/(x['original_module']+'.olean')).exists() for d in native_paths)
 tracked[str(FORMAL/'Poincare4D.lean')]=P['umbrella_sha256']
 for p in [Path(__file__).resolve(),EV/'promote.py',EV/'promotion.json',W/'RELATIVE_MAP_SOURCE_FREEZE.json',W/'relative-map-root-independent/verification.json',ROOT/'research/parallel_codex/formal_immersion_seed/reverse-independent/verification.json']:
  tracked[str(p)]=sha(p)
 save('environment.json',dict(tool=TOOL,cwd=str(FORMAL),LEAN_PATH=env['LEAN_PATH'],scope='Fresh6+umbrella;691 native canonical prerequisites linked read-only;native reference/packages only;no research targetfallback or old module rebuild'))
 tracked[str(EV/'environment.json')]=sha(EV/'environment.json')
 save('old-native-object-hashes.json',{p:h for p,h in tracked.items() if '/.lake/build/' in p})
 save('readonly-overlay.json',overlay);save('hashes-before.json',tracked)
 for x in P['sources']:run(x['original_module'],ROOT/x['promoted'],OBJ/Path(*x['module'].split('.')).with_suffix('.olean'))
 run('Poincare4D',FORMAL/'Poincare4D.lean',OBJ/'Poincare4D.olean')
 a=EV/'AllCanonicalDeclarations.lean';a.write_text('import Poincare4D\n'+lc+'''open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let allowed : Array Name := #[`propext, `Classical.choice, `Quot.sound]
  for (n,_) in env.constants.toList do
    if let some i := env.getModuleIdxFor? n then
      let m := env.header.moduleNames[i.toNat]!
      if m.toString.startsWith "Poincare4D." then
        let ax ← collectAxioms n
        unless ax.all (allowed.contains ·) do throwError "Unexpected axioms {n}: {ax}"
        liftIO <| IO.println s!"DECL\\t{m}\\t{n}\\t{n.isInternalDetail}\\t{isPrivateName n}\\t{ax.toList}"
''')
 log=run('all-canonical-declarations',a);assert 'warning:' not in log
 loaded={l.split('\t')[1]:l.split('\t')[2] for l in log.splitlines() if l.startswith('LOAD\t')}
 for m in mods|{'Poincare4D':FORMAL/'Poincare4D.lean'}:assert Path(loaded[m])==OBJ/Path(*m.split('.')).with_suffix('.olean')
 assert not {x['original_module'] for x in P['sources']}.intersection(loaded)
 decl=[]
 for l in log.splitlines():
  if l.startswith('DECL\t'):
   _,m,n,i,pr,ax=l.split('\t');decl.append(dict(module=m,name=n,internal=i=='true',private=pr=='true',axioms=[x.strip() for x in ax.strip('[]').split(',') if x.strip()]))
 new=[d for d in decl if d['module'] in mods];pub=[d for d in new if not(d['internal'] or d['private'])]
 assert len(new)==83 and len(pub)==19
 assert len({d['module'] for d in decl})==697
 assert len(decl)==16230
 after={p:sha(Path(p)) for p in tracked};assert tracked==after
 assert all(str(Path(p).resolve())==t for p,t in overlay.items())
 save('hashes-after.json',after);save('actual-loader.json',loaded);save('compiled-declarations.json',decl);save('new-declarations.json',new)
 v=dict(**{'pass':True},phase='fresh6+umbrella allcanonical PASS;defaultLake pending',recorded_utc=datetime.now(timezone.utc).isoformat(),fresh_source_count=7,promoted_sources=6,old_canonical_sources=691,canonical_modules=697,all_canonical_compiled_count=len(decl),new_compiled_count=len(new),new_public_count=len(pub),actual_loader_count=len(loaded),scope_hash_count=len(tracked),source_and_old_native_artifact_hashes_unchanged=True,axioms=sorted({x for d in decl for x in d['axioms']}),all_new_sources_zero_diagnostics=True,all_new_native_declarations_checked=True,old_sources_or_libraries_rebuilt=False,author_target_fallback=False,runs=runs)
 save('verification.json',v);print('FRESH FINAL PASS',len(decl),len(new),len(pub),len(loaded),flush=True)
except Exception:
 save('verification.json',dict(**{'pass':False},error=traceback.format_exc(),runs=runs));raise
