"""Root independent source review and fresh build of two complete actual cap sources.
Verifier adapted transparently from the author gate; not independently designed verification software.
No cached/development target fallback and no claim of rebuilding the library.
"""
from pathlib import Path
import collections,datetime,hashlib,importlib.util,json,os,re,subprocess,time,sys
sys.dont_write_bytecode=True
HERE=Path(__file__).resolve().parent;W=HERE.with_name('casson_design_realization');R=W.parents[2];EV=HERE/('evidence-'+datetime.datetime.now(datetime.timezone.utc).strftime('%Y%m%dT%H%M%S'));O=EV/'objects'
EV.mkdir(exist_ok=True);O.mkdir(exist_ok=True)
assert not list(O.iterdir()),'Fresh attempt requires an empty object directory'
cfg=json.loads((W/'environment.json').read_text());T=Path(cfg['tool'])
OWN=['ActualCapReplacement','ActualLinearDefiningSequence']
prior=[R/'research/parallel_codex/casson_finite_standard_pair_peer_review/evidence-independent-fresh4-r3',R/'research/parallel_codex/casson_decomposition_ends_peer_review/evidence-20261017T170539']
def sha(p):return hashlib.sha256(p.read_bytes()).hexdigest()
def rel(p):return str(p.relative_to(R))
def read(p):return json.loads(p.read_text())
def save(n,v):(EV/n).write_text(json.dumps(v,indent=2,ensure_ascii=False)+'\n')
closures=[]
for d in prior:
 v=read(d/'verification.json');assert v['pass'] and v['hashes_unchanged']
 headers=read(d/'resolved-real-headers.json')
 closures.append((d,headers))
 for p,h in v['sources'].items():assert sha(R/p)==h
search=list(map(Path,cfg['source_search_paths']))
spec=importlib.util.spec_from_file_location('parser',R/'research/build435stable/verify-current.py');p=importlib.util.module_from_spec(spec);spec.loader.exec_module(p)
def imports(s):
 out=[];pre=False
 for line in p.without_comments(s.read_text()).splitlines():
  line=line.strip()
  if not line or line=='module':continue
  if line=='prelude':pre=True;continue
  m=re.fullmatch(r'(?:(?:public|private|meta)\s+)*import\s+(?:all\s+)?([\w.\s]+)',line)
  if not m:break
  out.extend(m[1].split())
 if not pre and 'Init' not in out:out.insert(0,'Init')
 return out
resolved={};order=[]
def resolve(n):
 if n in resolved:return
 f=Path(*n.split('.')).with_suffix('.lean');s=next((d/f for d in search if (d/f).is_file()),None)
 assert s is not None,('missing source',n)
 resolved[n]=s.resolve()
 for m in imports(s):resolve(m)
 order.append(n)
for n in OWN:resolve(n)
freeze=read(W/'source-freeze.json');assert freeze['sources']=={rel(resolved[n]):sha(resolved[n]) for n in OWN}
tracked=set(resolved.values())|{T,W/'environment.json',W/'source-freeze.json',Path(__file__).resolve(),R/'research/build435stable/verify-current.py'}
cache={};links={}
for n,s in sorted(resolved.items()):
 if n in OWN:
  assert not re.search(r'\b(?:sorry|admit|axiom|unsafe|implemented_by|sorryAx)\b',p.without_comments(s.read_text()))
  continue
 f=Path(*n.split('.')).with_suffix('.olean')
 chosen=None
 for d,h in closures:
  if n in h and (d/'objects'/f).is_file() and sha(R/h[n])==sha(s):
   chosen=d;break
 assert chosen is not None,('no exact accepted source/object provenance',n,rel(s))
 q=(chosen/'objects'/f).resolve();dest=O/f;dest.parent.mkdir(parents=True,exist_ok=True)
 artifacts=sorted(set([q]+list(q.parent.glob(q.name+'.*'))+list(q.parent.glob(q.stem+'.ir*'))+list(q.parent.glob(q.stem+'.ilean*'))+list(q.parent.glob(q.stem+'.trace'))))
 for a in artifacts:
  target=dest.parent/a.name;assert not target.exists();target.symlink_to(a.resolve())
  tracked.add(a.resolve());links[rel(target)]=str(target.resolve())
 cache[n]={'source':rel(s),'source_sha256':sha(s),'accepted_evidence':rel(chosen),'object':rel(q),'object_sha256':sha(q),'artifacts':[rel(a) for a in artifacts],'fresh':False}
for d,_ in closures:
 for f in ['verification.json','resolved-real-headers.json','environment.json','fresh-object-hashes.json']:
  tracked.add(d/f)
for d in [R/'stable435/formal',R/'stable435/differential-geometry']+list((R/'stable435/formal/.lake/packages').iterdir()):
 if not d.is_dir() or d.name.startswith('.'):continue
 for f in ['lakefile.toml','lakefile.lean','lake-manifest.json','lean-toolchain']:
  if (d/f).is_file():tracked.add((d/f).resolve())
env=os.environ.copy();env['LEAN_PATH']=str(O);env.pop('LEAN_SRC_PATH',None);env.pop('LEAN_SYSROOT',None)
save('environment.json',dict(tool=str(T),cwd=cfg['cwd'],LEAN_PATH=str(O),fresh=OWN,accepted_readonly=[rel(d) for d,_ in closures],excluded_development_object_root=rel(W/'objects')))
save('resolved-real-headers.json',{n:rel(s) for n,s in resolved.items()});save('cache-reuse.json',cache);save('overlay-before.json',links)
audit=EV/'AllDeclarations.lean'
audit.write_text(''.join('import '+n+'\n' for n in OWN)+'''open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let targets : Array Name := #[`ActualCapReplacement, `ActualLinearDefiningSequence]
  let allowed : Array Name := #[`propext, `Classical.choice, `Quot.sound]
  liftIO do
    for m in env.header.moduleNames do
      IO.println s!"LOAD\\t{m}\\t{← findOLean m}"
  for (n, _) in env.constants.toList do
    if let some idx := env.getModuleIdxFor? n then
      let m := env.header.moduleNames[idx.toNat]!
      if targets.contains m then
        let axs ← collectAxioms n
        unless axs.all (allowed.contains ·) do throwError "Disallowed axioms {n}: {axs}"
        liftIO <| IO.println s!"DECL\\t{m}\\t{n}\\t{n.isInternalDetail}\\t{isPrivateName n}\\t{axs.toList}"
''')
tracked|={EV/'environment.json',audit}
def hashes():return {rel(f):sha(f) for f in sorted(tracked)}
before=hashes();save('hashes-before.json',before);runs=[]
def run(n,s,target=None):
 root=s.parents[len(target.split('.'))-1] if target else s.parent
 cmd=[str(T),'-DmaxHeartbeats=8000000','--root='+str(root),str(s)]
 if target:
  out=O/Path(*target.split('.')).with_suffix('.olean');assert not out.exists();cmd+=['-o',str(out)]
 t=time.monotonic();q=subprocess.run(cmd,cwd=cfg['cwd'],env=env,capture_output=True,text=True)
 log=q.stdout+q.stderr;(EV/(n+'.log')).write_text(log)
 runs.append(dict(stage=n,command=cmd,exit_code=q.returncode,diagnostic_bytes=len(log.encode()),warnings=log.count('warning:'),seconds=round(time.monotonic()-t,3)))
 save('runs.json',runs);print(n,q.returncode,len(log.encode()),flush=True)
 if q.returncode:print(log,flush=True);raise SystemExit(q.returncode)
 return log
print('Fresh own2',len(resolved),'real headers',len(before),'tracked hashes',flush=True)
for n in order:
 if n in OWN:run(n,resolved[n],n)
log=run('AllDeclarations',audit);decl=[];loaded={};census={n:[] for n in OWN};axs=set()
for line in log.splitlines():
 if line.startswith('LOAD\t'):
  _,m,path=line.split('\t');loaded[m]=path
 elif line.startswith('DECL\t'):
  _,m,n,internal,private,a=line.split('\t');aa=[x.strip() for x in a.strip('[]').split(',') if x.strip()];axs.update(aa)
  decl.append(dict(module=m,name=n,internal=internal,private=private,axioms=aa))
  if internal==private=='false':census[m].append(n)
assert set(loaded)==set(resolved),('header/loader mismatch',set(loaded)^set(resolved))
assert all(Path(f)==O/Path(*n.split('.')).with_suffix('.olean') for n,f in loaded.items())
after=hashes();afterlinks={rel(f):str(f.resolve()) for f in O.rglob('*') if f.is_symlink()}
for n,v in [('hashes-after.json',after),('compiled-declarations.json',decl),('public-census.json',census),('actual-loader-paths.json',loaded),('overlay-after.json',afterlinks)]:save(n,v)
save('fresh-object-hashes.json',{rel(f):sha(f) for f in O.rglob('*') if f.is_file() and not f.is_symlink()})
passed=before==after and links==afterlinks and all(q['exit_code']==q['warnings']==0 for q in runs) and all(q['diagnostic_bytes']==0 for q in runs[:2]) and axs<={'propext','Quot.sound','Classical.choice'}
v=dict(pass_=passed,sources=freeze['sources'],fresh_source_count=2,public_counts={n:len(x) for n,x in census.items()},public_count=sum(map(len,census.values())),all_declaration_count=len(decl),axioms=sorted(axs),actual_header_count=len(resolved),actual_loaded_count=len(loaded),tracked_hash_count=len(before),hashes_unchanged=before==after,overlay_unchanged=links==afterlinks,independent_review=True,source_geometry='Actual corrected finite one-kink fillings, either sign, iterated on a genuine one-successor LevelTree',claims_arbitrary_Casson_design=False,claims_original_branch_fibers_singletons=False,claims_shrinking_or_Thm51=False,toolchain=subprocess.check_output([str(T),'--version'],text=True).strip(),recorded_utc=datetime.datetime.now(datetime.timezone.utc).isoformat())
v['pass']=v.pop('pass_');save('verification.json',v);print('FINAL',passed,v['public_counts'],flush=True)
raise SystemExit(0 if passed else 1)
