"""Import-only canonical integration: fresh5 + umbrella.
Old732 canonical objects/sources and selected old library dependencies are reused read-only.
"""
from pathlib import Path
from datetime import datetime,timezone
import hashlib,importlib.util,json,os,re,subprocess,sys,time,traceback
sys.dont_write_bytecode=True
EV=Path(__file__).resolve().parent;W=EV.parent;ROOT=W.parents[2];F=ROOT/'stable435/formal';NATIVE=F/'.lake/build/lib/lean';REFSRC=ROOT/'stable435/differential-geometry';REF=REFSRC/'.lake/build/lib/lean'
OBJ=EV/'fresh-objects';assert not OBJ.exists();OBJ.mkdir()
P=json.loads((EV/'promotion.json').read_text());old=json.loads((EV/'old732-canonical-source-hashes.json').read_text());inputs=json.loads((EV/'research-input-hashes.json').read_text())
mods={r['module']:ROOT/r['promoted'] for r in P['sources']};shorts={r['original_module'] for r in P['sources']};compat={};new=set(mods)
assert len(mods)==5 and len(old)==732 and not compat
TOOL=ROOT/'toolchains/lean-4.35.0-darwin_aarch64/bin/lean'
C=json.loads((ROOT/'research/parallel_codex/microbundle_relative_lift/integration-stationary/environment.json').read_text());BASE=list(map(Path,C['LEAN_PATH'].split(':')[1:]));assert all('/research/' not in str(p) for p in BASE)
SEARCH=[F,REFSRC]+sorted(p for p in (F/'.lake/packages').iterdir() if p.is_dir() and not p.name.startswith('.'))+[TOOL.parent.parent/'src/lean',TOOL.parent.parent/'src/lean/lake']
sp=importlib.util.spec_from_file_location('parser',ROOT/'research/build435stable/verify-current.py');parser=importlib.util.module_from_spec(sp);sp.loader.exec_module(parser)
sha=lambda p:hashlib.sha256(Path(p).read_bytes()).hexdigest()
save=lambda n,x:(EV/n).write_text(json.dumps(x,ensure_ascii=False,indent=2)+'\n')
def imports(p):
 out=[];pre=False
 for l in parser.without_comments(p.read_text()).splitlines():
  l=l.strip()
  if not l or l=='module':continue
  if l=='prelude':pre=True;continue
  m=re.fullmatch(r'(?:(?:public|private|meta)\s+)*import\s+(?:all\s+)?([\w.\s]+)',l)
  if not m:break
  out.extend(m[1].split())
 if not pre and 'Init' not in out:out.insert(0,'Init')
 return out
resolved={};edges={};order=[]
def resolve(m):
 if m in resolved:return
 if m in compat:s=ROOT/compat[m]['accepted_port']
 else:
  f=Path(*m.split('.')).with_suffix('.lean');s=next((p/f for p in SEARCH if (p/f).is_file()),None)
 assert s,('missing source',m);resolved[m]=s.resolve();edges[m]=imports(s)
 for d in edges[m]:resolve(d)
 order.append(m)
oldmods={str(Path(p).relative_to('stable435/formal').with_suffix('')).replace('/','.') for p in old}
for m in ['Poincare4D']+sorted(oldmods):resolve(m)
assert set(mods)<=resolved.keys() and set(compat)<=resolved.keys()
links={};tracked={};cache={};oldcache={};runs=[]
def family(p):return sorted(set([p]+list(p.parent.glob(p.name+'.*'))+list(p.parent.glob(p.stem+'.ir*'))+list(p.parent.glob(p.stem+'.ilean'))))
def link(q,p,kind):
 assert p.is_file();q.parent.mkdir(parents=True,exist_ok=True)
 if q.is_symlink():q.unlink()
 assert not q.exists(),str(q)
 q.symlink_to(p.resolve());links[str(q)]=dict(target=str(p.resolve()),kind=kind)
for p in sorted((REF/'DifferentialGeometry').rglob('*')):
 if p.is_file():link(OBJ/'DifferentialGeometry'/p.relative_to(REF/'DifferentialGeometry'),p,'native-reference-readonly')
for m in oldmods:
 p=NATIVE/Path(*m.split('.')).with_suffix('.olean');assert p.is_file(),m
 for a in family(p):
  link((OBJ/p.relative_to(NATIVE)).parent/a.name,a,'old732-canonical-readonly');oldcache[str(a.resolve())]=sha(a)
if (NATIVE/'PoincareLib').is_dir():
 for p in sorted((NATIVE/'PoincareLib').rglob('*')):
  if p.is_file():link(OBJ/'PoincareLib'/p.relative_to(NATIVE/'PoincareLib'),p,'old-PoincareLib-readonly')
for m in new:
 assert not (OBJ/Path(*m.split('.')).with_suffix('.olean')).exists(),m
 assert not any((p/Path(*m.split('.')).with_suffix('.olean')).exists() for p in BASE),('new native object unexpectedly exists',m)
for m in shorts:
 assert not any((p/(m+'.olean')).exists() for p in [OBJ]+BASE),('research short fallback',m)
for m,s in resolved.items():
 tracked[str(s)]=sha(s)
 if m in new or m=='Poincare4D':continue
 f=Path(*m.split('.')).with_suffix('.olean');p=next((b/f for b in [OBJ]+BASE if (b/f).is_file()),None);assert p,('missing old object',m)
 assert '/research/' not in str(p.resolve()),('research old object',m,p)
 cache[m]=dict(source=str(s),source_sha256=sha(s),selected_path=str(p),resolved_path=str(p.resolve()),object_sha256=sha(p))
 for a in family(p):
  if a.is_file():tracked[str(a.resolve())]=sha(a)
tracked.update({str(ROOT/p):h for p,h in old.items()});tracked.update({str(ROOT/p):h for p,h in inputs.items()});tracked.update(oldcache)
for d in P['sources']:tracked[str(ROOT/d['promoted'])]=d['promoted_sha256']
for p in [Path(__file__).resolve(),EV/'promotion.json',EV/'manifest.json',EV/'verify_native.py',EV/'run_default_lake.py',EV/'promote.py',EV/'old732-canonical-source-hashes.json',EV/'research-input-hashes.json',ROOT/'research/build435stable/verify-current.py',TOOL,F/'Poincare4D.lean']:
 tracked[str(p)]=sha(p)
for d in [F,REFSRC]+[p for p in (F/'.lake/packages').iterdir() if p.is_dir() and not p.name.startswith('.')]:
 for n in ['lakefile.toml','lakefile.lean','lake-manifest.json','lean-toolchain']:
  if (d/n).is_file():tracked[str((d/n).resolve())]=sha(d/n)
assert all(sha(p)==h for p,h in tracked.items())
assert oldcache==json.loads((EV/'old732-native-object-hashes.json').read_text())
env=os.environ.copy();env.pop('LEAN_SYSROOT',None);env.pop('LEAN_SRC_PATH',None);env['LEAN_PATH']=':'.join(map(str,[OBJ]+BASE))
save('environment.json',dict(tool=str(TOOL),cwd=str(F),LEAN_PATH=env['LEAN_PATH'],source_search_paths=list(map(str,SEARCH)),scope='Fresh5 canonical sources +umbrella. Old732 native objects/source and selected library dependencies reused read-only; no research objects fallback.'))
save('real-headers.json',{m:str(s) for m,s in resolved.items()});save('import-edges.json',edges);save('actual-dependency-order.json',order);save('cache-reuse.json',cache);save('readonly-overlay.json',links);save('old-native-object-hashes.json',oldcache);save('hashes-before.json',tracked)
def run(stage,p,out=None,root=None):
 args=[str(TOOL),'-DautoImplicit=false','-DmaxHeartbeats=8000000','--root='+str(root or (F if out else EV)),str(p)]
 if out:out.parent.mkdir(parents=True,exist_ok=True);args+=['-o',str(out)]
 t=time.monotonic();r=subprocess.run(args,cwd=F,env=env,capture_output=True,text=True);log=r.stdout+r.stderr;(EV/(stage+'.log')).write_text(log)
 runs.append(dict(stage=stage,command=args,exit_code=r.returncode,diagnostic_bytes=len(log.encode()),seconds=time.monotonic()-t));save('runs.json',runs);print(stage,r.returncode,len(log.encode()),flush=True)
 assert r.returncode==0 and 'warning:' not in log,log
 if out:assert not log,log
 return log
try:
 for m in order:
  if m in new:
   out=OBJ/Path(*m.split('.')).with_suffix('.olean')
   if m in compat:
    root=ROOT/'research/parallel_codex/casson_decomposition_ends/ported';run(m,resolved[m],out,root)
   else:run(m,mods[m],out)
 run('Poincare4D',F/'Poincare4D.lean',OBJ/'Poincare4D.olean')
 lc='''open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let targets : Array Name := #['''+', '.join('`'+m for m in sorted(new))+''']
  let allowed : Array Name := #[`propext, `Classical.choice, `Quot.sound]
  liftIO do
    for m in env.header.moduleNames do IO.println s!"LOAD\\t{m}\\t{← findOLean m}"
  for (n,_) in env.constants.toList do
    if let some i := env.getModuleIdxFor? n then
      let m := env.header.moduleNames[i.toNat]!
      if m.toString.startsWith "Poincare4D." then liftIO <| IO.println s!"CENSUS\\t{m}\\t{n}"
      if targets.contains m then
        let ax ← collectAxioms n
        unless ax.all (allowed.contains ·) do throwError "Unexpected axioms {n}: {ax}"
        liftIO <| IO.println s!"DECL\\t{m}\\t{n}\\t{n.isInternalDetail}\\t{isPrivateName n}\\t{ax.toList}"
'''
 a=EV/'AllDeclarations.lean';a.write_text('import Poincare4D\n'+''.join('import '+m+'\n' for m in sorted(oldmods))+lc)
 log=run('all-declarations',a);loaded={};census={};decl=[]
 for l in log.splitlines():
  if l.startswith('LOAD\t'):
   _,m,p=l.split('\t');loaded[m]=p
  if l.startswith('CENSUS\t'):
   _,m,n=l.split('\t');census[n]=m
  if l.startswith('DECL\t'):
   _,m,n,i,pr,ax=l.split('\t');decl.append(dict(module=m,name=n,internal=i=='true',private=pr=='true',axioms=[v.strip() for v in ax.strip('[]').split(',') if v.strip()]))
 assert set(loaded)==set(resolved),('loader/header mismatch',set(loaded)^set(resolved))
 for m in new|{'Poincare4D'}:
  p=OBJ/Path(*m.split('.')).with_suffix('.olean');assert Path(loaded[m])==p and not p.is_symlink()
 assert not shorts.intersection(loaded)
 for m,p in cache.items():assert Path(loaded[m]).resolve()==Path(p['resolved_path']) and sha(loaded[m])==p['object_sha256']
 prior=json.loads((W/'integration-ek-horn-preparation/default-native-census.json').read_text());assert len(prior)==17057
 assert {n:m for n,m in census.items() if m in oldmods}==prior
 assert len(list((F/'Poincare4D').rglob('*.lean')))==737
 after={p:sha(p) for p in tracked};assert after==tracked
 assert all(str(Path(p).resolve())==d['target'] for p,d in links.items())
 counts={m:dict(compiled=sum(d['module']==m for d in decl),public=sum(d['module']==m and not(d['internal'] or d['private']) for d in decl)) for m in sorted(new)}
 assert all(v['compiled']>0 for v in counts.values())
 assert len(decl)==117 and len(census)==17174,('unexpected new census',len(decl),len(census))
 save('hashes-after-fresh.json',after);save('actual-fresh-loader.json',loaded);save('fresh-canonical-census.json',census);save('compiled-declarations.json',decl);save('module-counts.json',counts)
 v=dict(**{'pass':True},phase='fresh5canonical+umbrella/allnew-declarations complete;defaultLake pending',recorded_utc=datetime.now(timezone.utc).isoformat(),promoted_source_count=5,old_canonical_count=732,canonical_count=737,all_canonical_census=len(census),new_canonical_compiled_count=sum(d['module'] in mods for d in decl),new_canonical_public_count=sum(d['module'] in mods and not(d['internal'] or d['private']) for d in decl),compat_compiled_count=sum(d['module'] in compat for d in decl),fresh_whole_source_count=6,module_counts=counts,axioms=sorted({a for d in decl for a in d['axioms']}),whole_sources_zero_diagnostics=True,old732_canonical_sources_and_object_hashes_unchanged=True,old17057_names_owners_unchanged=True,actual_recursive_headers=len(resolved),actual_loader_count=len(loaded),tracked_hash_count=len(tracked),all_tracked_hashes_unchanged=True,all_new_actual_loader_paths_fresh=True,research_short_module_fallback_excluded=True,scope='Import-only5 accepted sources, all new canonical compiled/private/generated constants audited; old732 native canonical and reference/package dependencies reused read-only. No vendor patch, full prior-library rebuild or original theorem completion.')
 save('fresh-verification.json',v);save('verification.json',v);print('FRESH PASS',len(census),len(decl),counts,flush=True)
except Exception:
 save('verification.json',dict(**{'pass':False},phase='fresh',error=traceback.format_exc(),runs=runs));raise
