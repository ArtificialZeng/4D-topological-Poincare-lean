"""Joint fresh gate: four author decomposition sources, three independently reviewed root sources, original BranchingData and two full import-only reference ports.
Pinned libraries and the other canonical dependencies are reused explicitly.
Root independent rebuild of the four decomposition sources; not a whole-project rebuild.
Verifier adapted from author gate after source-by-source semantic review; original code and evidence retained.
"""
from pathlib import Path
import datetime,hashlib,importlib.util,json,os,re,subprocess,sys,time
sys.dont_write_bytecode=True
HERE=Path(__file__).resolve().parent; W=HERE.with_name('casson_decomposition_ends'); ROOT=W.parents[2]
EV=HERE/('evidence-'+datetime.datetime.now(datetime.timezone.utc).strftime('%Y%m%dT%H%M%S')); OBJ=EV/'objects'
EV.mkdir(exist_ok=True);OBJ.mkdir(exist_ok=True)
assert not list(OBJ.iterdir()),'Preserve prior attempts; do not overwrite gate'
cfg=json.loads((W/'environment.json').read_text()); TOOL=Path(cfg['tool'])
OWN=['NestedDecomposition','QuotientEnds','ControlledQuotientExtension','ComponentFibers']
ROOT_NEW=['ShrinkingEnds','ControlledEndExtension','ActualTreeEnds']
PORTS=['DifferentialGeometry.Topology.Attachment.QuotientIteration','DifferentialGeometry.Topology.Attachment.BoundaryGluing']
FRESH=OWN+ROOT_NEW+PORTS+['Poincare4D.BranchingData']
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
for n in OWN+ROOT_NEW:resolve(n)
fresh_order=[n for n in order if n in FRESH]
assert set(fresh_order)==set(FRESH)
freeze=json.loads((W/'source-freeze.json').read_text())
assert freeze['sources']=={rel(resolved[n]):sha(resolved[n]) for n in OWN}
assert freeze['root_sources_independent_review']=={rel(resolved[n]):sha(resolved[n]) for n in ROOT_NEW}
assert freeze['complete_reference_ports']=={rel(resolved[n]):sha(resolved[n]) for n in PORTS}
for p,h in freeze['reference_originals'].items():
 assert sha(ROOT/p)==h
 port=W/'ported'/Path(p).relative_to('stable435/differential-geometry')
 assert port.read_text()==(ROOT/p).read_text().replace('import Mathlib.Data.Setoid.Basic','import Mathlib.Order.Setoid.Basic')
tracked=set(resolved.values())|{ROOT/p for p in freeze['reference_originals']};cache={};links={}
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
save('cache-reuse.json',cache);save('resolved-real-headers.json',{n:rel(s) for n,s in resolved.items()})
save('overlay-before.json',links)
env=os.environ.copy();env.pop('LEAN_SYSROOT',None);env.pop('LEAN_SRC_PATH',None);env['LEAN_PATH']=str(OBJ)
save('environment.json',dict(LEAN_PATH=str(OBJ),fresh_order=fresh_order,tool=str(TOOL),cwd=cfg['cwd'],source_search_paths=list(map(str,search)),excluded_author_objects=str(W/'objects')))
audit=EV/'FullDeclarationAudit.lean'
audit.write_text(''.join('import '+n+'\n' for n in OWN+ROOT_NEW)+'''open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let targets : Array Name := #[`NestedDecomposition, `QuotientEnds, `ControlledQuotientExtension, `ComponentFibers, `ShrinkingEnds, `ControlledEndExtension, `ActualTreeEnds, `Poincare4D.BranchingData, `DifferentialGeometry.Topology.Attachment.QuotientIteration, `DifferentialGeometry.Topology.Attachment.BoundaryGluing]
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
 ROOT/'research/build435stable/verify-current.py',EV/'environment.json',audit,
 W.with_name('casson_geometric_control')/'source-freeze.json',W.with_name('casson_geometric_control')/'environment.json',W.with_name('casson_geometric_control')/'evidence/verification.json'])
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
print('FRESH10 (own4 + independent-root3 + port2 + BranchingData)',len(resolved),'headers',len(before),'hashes',flush=True)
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
 'independently_reviewed_root_sources':freeze['root_sources_independent_review'],'root_public_count':sum(len(census[n]) for n in ROOT_NEW),
 'fresh_reference_ports':freeze['complete_reference_ports'],'reference_port_public_count':sum(len(census[n]) for n in PORTS),
 'also_fresh_original_canonical_module':'Poincare4D.BranchingData','public_counts':{n:len(v) for n,v in census.items()},
 'new_public_count':sum(len(census[n]) for n in OWN),'all_fresh_declaration_count':len(decl),
 'axioms':sorted(axioms),'actual_header_count':len(resolved),'actual_loaded_count':len(loaded),
 'tracked_hash_count':len(before),'hashes_unchanged':before==after,'overlay_unchanged':links==afterlinks,
 'independent_review_of_own_sources':True,'independent_review_of_root_three_sources':False,'all_original_Casson_geometry_proved':False,'original_poincare_proved':False,
 'scope':'Actual nonshrinking nested-region decomposition quotient, closed equivalence/native compact Hausdorff quotient, branch-end homeomorphism, connected-component identification when finite regions connected, and whole extension of finite-region-compatible complement comparison from metric shrinking source. No target metric/shrinking or original-handle recognition assumed.',
 'toolchain':subprocess.check_output([str(TOOL),'--version'],text=True).strip(),
 'recorded_utc':datetime.datetime.now(datetime.timezone.utc).isoformat()}
save('verification.json',v);print('FINAL',passed,v['public_counts'],flush=True)
raise SystemExit(0 if passed else 1)
