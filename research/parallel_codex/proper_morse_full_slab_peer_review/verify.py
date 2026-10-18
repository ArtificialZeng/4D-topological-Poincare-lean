"""Independent root verification of four complete boundary-model sources.
Pinned libraries and the other canonical dependencies are reused explicitly.
All four bodies and private helpers reviewed by root; not a whole-project rebuild.
"""
from pathlib import Path
import datetime,hashlib,importlib.util,json,os,re,subprocess,sys,time
sys.dont_write_bytecode=True
W=Path(__file__).resolve().parent; ROOT=W.parents[2]
EV=W/'evidence'; OBJ=EV/'objects'
EV.mkdir(exist_ok=True);OBJ.mkdir(exist_ok=True)
assert not list(OBJ.iterdir()),'Preserve prior attempts; do not overwrite gate'
cfg=json.loads((W/'environment.json').read_text()); TOOL=Path(cfg['tool'])
OWN=['BoundaryModelCrossing','BoundarySquareCoordinates','BentModelRead','BoundaryHandleAttachment']
FRESH=OWN
search=list(map(Path,cfg['source_search_paths']))
base=list(map(Path,cfg['LEAN_PATH'].split(':')[1:]))
spec=importlib.util.spec_from_file_location('parser',ROOT/'research/build435stable/verify-current.py')
parser=importlib.util.module_from_spec(spec);spec.loader.exec_module(parser)
def sha(p):return hashlib.sha256(p.read_bytes()).hexdigest()
def rel(p):return str(p.relative_to(ROOT))
def save(n,v):(EV/n).write_text(json.dumps(v,indent=2,ensure_ascii=False)+'\n')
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
resolved={};order=[]
def resolve(n):
 if n in resolved:return
 f=Path(*n.split('.')).with_suffix('.lean')
 s=next((p/f for p in search if (p/f).is_file()),None)
 assert s is not None,('unresolved actual header',n)
 resolved[n]=s.resolve()
 for d in imports(s):resolve(d)
 order.append(n)
for n in OWN:resolve(n)
fresh_order=[n for n in order if n in FRESH]
assert set(fresh_order)==set(FRESH)
freeze=json.loads((W/'source-freeze.json').read_text())
assert freeze['sources']=={rel(resolved[n]):sha(resolved[n]) for n in OWN}
tracked=set(resolved.values());cache={};links={}
for n,s in sorted(resolved.items()):
 if n in FRESH:
  assert not re.search(r'\b(?:sorry|admit|sorryAx|unsafe|implemented_by|axiom)\b',parser.without_comments(s.read_text())),n
  continue
 f=Path(*n.split('.')).with_suffix('.olean')
 p=next((b/f for b in base if (b/f).is_file()),None)
 assert p is not None,('missing selected object',n)
 target=p.resolve();dest=OBJ/f;dest.parent.mkdir(parents=True,exist_ok=True)
 artifacts=sorted(set([target]+list(target.parent.glob(target.name+'.*'))+
   list(target.parent.glob(target.stem+'.ir*'))+list(target.parent.glob(target.stem+'.ilean*'))+
   list(target.parent.glob(target.stem+'.trace'))))
 for a in artifacts:
  q=dest.parent/a.name;assert not q.exists();q.symlink_to(a.resolve())
  tracked.add(a.resolve());links[rel(q)]=str(q.resolve())
 cache[n]={'source':rel(s),'source_sha256':sha(s),'selected_path':rel(p),
   'resolved_object':rel(target),'object_sha256':sha(target),'artifacts':[rel(a) for a in artifacts],
   'mode':'read-only canonical/reference/package cache, not freshly rebuilt'}

prior_dir=W.with_name('proper_morse_slab_crossing_peer_review')/'evidence'
prior=json.loads((prior_dir/'verification.json').read_text());assert prior['pass']
priorcache=json.loads((prior_dir/'cache-provenance.json').read_text())
priorfresh=json.loads((prior_dir/'fresh-object-hashes.json').read_text())
priorhash=json.loads((prior_dir/'hashes-after.json').read_text())
for n,row in cache.items():
 s=ROOT/row['source'];p=ROOT/row['resolved_object']
 if n in priorcache:
  old=priorcache[n]
  assert old['source']==rel(s) and old['source_sha256']==sha(s)
  assert (ROOT/old['physical_path']).resolve()==p and old['sha256']==sha(p)
 elif rel(s) in prior['sources']:
  assert prior['sources'][rel(s)]==sha(s) and priorfresh[rel(p)]==sha(p)
 else:raise AssertionError(('unaccepted prerequisite',n))
 row['accepted_history']=rel(prior_dir/'verification.json')
 row['mode']='exact previous independent closed-half-handle source/object closure'
tracked.update([prior_dir/'verification.json',prior_dir/'cache-provenance.json',prior_dir/'fresh-object-hashes.json',prior_dir/'hashes-after.json',W/'PRE_REVIEW.md'])

save('cache-reuse.json',cache);save('resolved-real-headers.json',{n:rel(s) for n,s in resolved.items()})
save('overlay-before.json',links)
env=os.environ.copy();env.pop('LEAN_SYSROOT',None);env.pop('LEAN_SRC_PATH',None);env['LEAN_PATH']=str(OBJ)
save('environment.json',dict(LEAN_PATH=str(OBJ),fresh_order=fresh_order,tool=str(TOOL),cwd=cfg['cwd'],source_search_paths=list(map(str,search)),excluded_author_objects=str(W/'objects')))
audit=EV/'FullDeclarationAudit.lean'
audit.write_text(''.join('import '+n+'\n' for n in OWN)+'''open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let targets : Array Name := #[`BoundaryModelCrossing, `BoundarySquareCoordinates, `BentModelRead, `BoundaryHandleAttachment]
  let allowed : Array Name := #[`propext, `Classical.choice, `Quot.sound]
  liftIO do
    for m in env.header.moduleNames do
      IO.println s!"LOAD\\t{m}\\t{← findOLean m}"
  for (n, _) in env.constants.toList do
    if let some idx := env.getModuleIdxFor? n then
      let m := env.header.moduleNames[idx.toNat]!
      if targets.contains m then
        let axioms ← collectAxioms n
        unless axioms.all (allowed.contains ·) do throwError "Disallowed axioms for {n}: {axioms}"
        liftIO <| IO.println s!"DECL\\t{m}\\t{n}\\t{n.isInternalDetail}\\t{isPrivateName n}\\t{axioms.toList}"
''')
packages=[p for p in (ROOT/'stable435/formal/.lake/packages').iterdir() if p.is_dir() and not p.name.startswith('.')]
for d in [ROOT/'stable435/formal',ROOT/'stable435/differential-geometry']+packages:
 for n in ['lakefile.toml','lakefile.lean','lake-manifest.json','lean-toolchain']:
  if (d/n).is_file():tracked.add((d/n).resolve())
tracked.update([Path(__file__).resolve(),W/'environment.json',W/'source-freeze.json',TOOL,
 ROOT/'research/build435stable/verify-current.py',EV/'environment.json',audit])
def hashes():return {rel(p):sha(p) for p in sorted(tracked)}
before=hashes();save('hashes-before.json',before);runs=[]
def run(stage,p,module=None):
 root=p.parents[len(module.split('.'))-1] if module else p.parent
 cmd=[str(TOOL),'-DmaxHeartbeats=8000000','--root='+str(root),str(p)]
 out=OBJ/Path(*module.split('.')).with_suffix('.olean') if module else None
 if out:assert not out.exists();out.parent.mkdir(parents=True,exist_ok=True);cmd+=['-o',str(out)]
 ib=sha(p);st=time.monotonic();q=subprocess.run(cmd,cwd=cfg['cwd'],env=env,capture_output=True,text=True)
 log=q.stdout+q.stderr;(EV/(stage+'.log')).write_text(log)
 runs.append(dict(stage=stage,command=cmd,exit_code=q.returncode,diagnostic_bytes=len(log.encode()),
  warnings=log.count('warning:'),seconds=round(time.monotonic()-st,3),
  source_sha256_before=ib,source_sha256_after=sha(p)))
 save('runs.json',runs);print(stage,q.returncode,len(log.encode()),flush=True)
 if q.returncode:print(log,flush=True);raise SystemExit(q.returncode)
 return log
print('INDEPENDENT FRESH4 (complete boundary-model sources)',len(resolved),'headers',len(before),'hashes',flush=True)
for n in fresh_order:run(n,resolved[n],n)
log=run('FullDeclarationAudit',audit)
decl=[];loaded={};census={n:[] for n in FRESH};axioms=set()
for l in log.splitlines():
 if l.startswith('LOAD\t'):
  _,m,p=l.split('\t');loaded[m]=p
 elif l.startswith('DECL\t'):
  _,m,n,i,p,a=l.split('\t');aa=[s.strip() for s in a.strip('[]').split(',') if s.strip()]
  axioms.update(aa);decl.append(dict(module=m,name=n,internal=i,private=p,axioms=aa))
  if i==p=='false':census[m].append(n)
assert set(loaded)==set(resolved),('actual loader/header mismatch',set(loaded)^set(resolved))
assert all(Path(p)==OBJ/Path(*n.split('.')).with_suffix('.olean') for n,p in loaded.items())
assert all(census.values())
save('compiled-declarations.json',decl);save('public-census.json',census);save('actual-loader-paths.json',loaded)
after=hashes();save('hashes-after.json',after)
afterlinks={rel(p):str(p.resolve()) for p in OBJ.rglob('*') if p.is_symlink()}
save('overlay-after.json',afterlinks)
save('fresh-object-hashes.json',{rel(p):sha(p) for p in OBJ.rglob('*') if p.is_file() and not p.is_symlink()})
passed=before==after and links==afterlinks and all(r['exit_code']==r['warnings']==0 for r in runs) and all(r['diagnostic_bytes']==0 for r in runs[:len(FRESH)]) and axioms<={'propext','Classical.choice','Quot.sound'}
v={'pass':passed,'sources':freeze['sources'],'new_source_count':len(OWN),'fresh_source_count':len(FRESH),
 'also_fresh_original_canonical_module':None,'public_counts':{n:len(v) for n,v in census.items()},
 'new_public_count':sum(len(census[n]) for n in OWN),'all_fresh_declaration_count':len(decl),
 'axioms':sorted(axioms),'actual_header_count':len(resolved),'actual_loaded_count':len(loaded),
 'tracked_hash_count':len(before),'hashes_unchanged':before==after,'overlay_unchanged':links==afterlinks,
 'independent_review':True,'whole_original_capped_slab_proved':False,'original_poincare_proved':False,
 'scope':'entire original q+t halfspace lower plus complete closed half-handle attaching quotient homeomorphic to entire original upper; normal squaring homeomorphism only; actual W localization unproved',
 'toolchain':subprocess.check_output([str(TOOL),'--version'],text=True).strip(),
 'recorded_utc':datetime.datetime.now(datetime.timezone.utc).isoformat()}
save('verification.json',v);print('FINAL',passed,v['public_counts'],flush=True)
raise SystemExit(0 if passed else 1)
