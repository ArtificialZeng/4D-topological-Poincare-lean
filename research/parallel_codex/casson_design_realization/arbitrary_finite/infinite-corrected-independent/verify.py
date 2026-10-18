"""Nonauthor fresh infinite-corrected batch, native allconstants and full actual import/cache provenance."""
from pathlib import Path
from datetime import datetime,timezone
import hashlib,importlib.util,json,os,re,subprocess,sys,time,traceback
sys.dont_write_bytecode=True
EV=Path(__file__).resolve().parent;W=EV.parent;ROOT=W.parents[3]
MODS=['InfiniteCorrectedBlockCover','InfiniteCorrectedBlockRelation','InfiniteCorrectedBlockQuotient']
OBJ=EV/'objects';assert not OBJ.exists();OBJ.mkdir()
C=json.loads((W/'finite-window-root-independent/environment.json').read_text())
S=json.loads((W/'tree-regions-development/environment.json').read_text())
BASE=list(map(Path,C['LEAN_PATH'].split(':')))
EXTRA=ROOT/'research/parallel_codex/casson_marked_family_peer_review/evidence-independent-fresh5-r2/environment.json'
SEARCH=list(map(Path,dict.fromkeys(S['source_search_paths']+json.loads(EXTRA.read_text())['source_search_paths'])))
assert all(p.is_dir() for p in BASE)
assert all(not (p/(m+'.olean')).exists() for p in BASE for m in MODS)
TOOL=Path(C['tool'])
sp=importlib.util.spec_from_file_location('parser',ROOT/'research/build435stable/verify-current.py');parser=importlib.util.module_from_spec(sp);sp.loader.exec_module(parser)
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
resolved={};order=[];edges={}
def resolve(m):
 if m in resolved:return
 f=Path(*m.split('.')).with_suffix('.lean');s=next((p/f for p in SEARCH if (p/f).is_file()),None)
 assert s,('missing source',m);resolved[m]=s.resolve();edges[m]=imports(s)
 for n in edges[m]:resolve(n)
 order.append(m)
for m in MODS:resolve(m)
F=W/'infinite-corrected-source-freeze.json';frozen=json.loads(F.read_text())
for m in MODS:
 assert sha(W/(m+'.lean'))==frozen['sources'][m]['sha256']
 assert not re.search(r'\b(?:sorry|admit|sorryAx|axiom|unsafe|implemented_by)\b',parser.without_comments((W/(m+'.lean')).read_text()))
track=set(resolved.values());cache={}
for m,s in sorted(resolved.items()):
 if m in MODS:continue
 f=Path(*m.split('.')).with_suffix('.olean');p=next((b/f for b in BASE if (b/f).is_file()),None);assert p,('missing object',m)
 t=p.resolve();q=OBJ/f;q.parent.mkdir(parents=True,exist_ok=True)
 arts=sorted(set([t]+list(t.parent.glob(t.name+'.*'))+list(t.parent.glob(t.stem+'.ir*'))+list(t.parent.glob(t.stem+'.ilean'))))
 for a in arts:
  assert not a.resolve().is_relative_to(W/'infinite-corrected-author-evidence/objects')
  assert not a.resolve().is_relative_to(W/'objects')
  (q.parent/a.name).symlink_to(a.resolve());track.add(a.resolve())
 cache[m]=dict(source=rel(s),source_sha256=sha(s),selected_path=rel(p),resolved_path=rel(t),sha256=sha(t),artifacts=[dict(path=rel(a),resolved_path=rel(a.resolve()),sha256=sha(a)) for a in arts])
save('cache-reuse.json',cache);save('real-headers.json',{m:rel(p) for m,p in resolved.items()});save('import-edges.json',edges)
accepted=[]
for p in [W/'actual-tree-root-independent/verification.json',W/'finite-window-root-independent/verification.json']:
 v=json.loads(p.read_text());assert v['pass'];track.add(p);accepted.append(dict(path=rel(p),sha256=sha(p),pass_recorded=True))
for m,ev in [('ActualTreeRegions','actual-tree-root-independent'),('FiniteCorrectedWindows','finite-window-root-independent')]:
 expected=W/ev/'objects'/(m+'.olean');assert (OBJ/(m+'.olean')).resolve()==expected.resolve()
save('accepted-prerequisites.json',accepted)
env=os.environ.copy();env.pop('LEAN_SYSROOT',None);env.pop('LEAN_SRC_PATH',None);env['LEAN_PATH']=str(OBJ)
save('environment.json',dict(tool=str(TOOL),cwd=C['cwd'],LEAN_PATH=str(OBJ),source_search_paths=list(map(str,SEARCH)),old_selected_roots=list(map(str,BASE)),excluded_target_prefixes=[str(W/'infinite-corrected-author-evidence/objects'),str(W/'objects')],scope='Only three new complete sources fresh. Exact accepted tree/window/native caches reused read-only, full selected source/cache/sidecar hashes; no old-cache rebuild claimed.'))
track|={F,Path(__file__).resolve(),TOOL,EXTRA,W/'finite-window-root-independent/environment.json',W/'tree-regions-development/environment.json',EV/'environment.json',ROOT/'research/build435stable/verify-current.py'}
for d in [ROOT/'stable435/formal',ROOT/'stable435/differential-geometry']+[p for p in (ROOT/'stable435/formal/.lake/packages').iterdir() if p.is_dir() and not p.name.startswith('.')]:
 for n in ['lakefile.toml','lakefile.lean','lake-manifest.json','lean-toolchain']:
  if (d/n).is_file():track.add((d/n).resolve())
def snapshot():return {rel(p):sha(p) for p in sorted(track)}
before=snapshot();save('hashes-before.json',before);runs=[]
def run(stage,p,out=None):
 args=[str(TOOL),'-DautoImplicit=false','-DmaxHeartbeats=4000000','--root='+str(p.parent),str(p)]
 if out:args+=['-o',str(out)]
 st=time.monotonic();r=subprocess.run(args,cwd=C['cwd'],env=env,capture_output=True,text=True);log=r.stdout+r.stderr
 (EV/(stage+'.log')).write_text(log);v=dict(stage=stage,command=args,exit_code=r.returncode,diagnostic_bytes=len(log.encode()),warnings=log.count('warning:'),seconds=time.monotonic()-st,output=rel(out) if out else None)
 if out and r.returncode==0:v['object_sha256']=sha(out)
 runs.append(v);save('runs.json',runs);print(stage,r.returncode,len(log.encode()),flush=True)
 assert r.returncode==0 and 'warning:' not in log and (not out or log==''),log
 return log
try:
 for m in order:
  if m in MODS:run(m,resolved[m],OBJ/(m+'.olean'))
 a=EV/'AllDeclarations.lean';a.write_text('''import InfiniteCorrectedBlockQuotient
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let targets : Array Name := #[`InfiniteCorrectedBlockCover, `InfiniteCorrectedBlockRelation, `InfiniteCorrectedBlockQuotient]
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
 log=run('all-declarations',a);loaded={};decl=[]
 for l in log.splitlines():
  if l.startswith('LOAD\t'):
   _,m,p=l.split('\t');assert Path(p)==OBJ/Path(*m.split('.')).with_suffix('.olean'),('loader escape',m,p);loaded[m]=dict(selected_path=p,resolved_path=str(Path(p).resolve()))
  if l.startswith('DECL\t'):
   _,m,n,i,pr,axs=l.split('\t');decl.append(dict(module=m,name=n,internal=i=='true',private=pr=='true',axioms=[x.strip() for x in axs.strip('[]').split(',') if x.strip()]))
 assert set(loaded)==set(resolved),('actual loader/header mismatch',set(loaded)^set(resolved))
 public=[d for d in decl if not(d['internal'] or d['private'])]
 counts={m:dict(all_compiled=sum(d['module']==m for d in decl),public=sum(d['module']==m for d in public)) for m in MODS}
 assert len(decl)==51 and len(public)==43,counts
 after=snapshot();save('hashes-after.json',after);save('actual-loader.json',loaded);save('compiled-declarations.json',decl);save('public-declarations.json',public)
 v=dict(independent_review=True,reviewer='cell_stretching, nonauthor of these three sources',fresh_source_count=3,source_sha256={m:sha(W/(m+'.lean')) for m in MODS},module_counts=counts,all_compiled_count=len(decl),public_count=len(public),axioms=sorted({a for d in decl for a in d['axioms']}),actual_loader_count=len(loaded),actual_header_count=len(resolved),implicit_Init_included=True,tracked_hash_count=len(before),hashes_unchanged=before==after,whole_sources_zero_diagnostics=True,author_target_fallback_excluded=True,cache_scope='Accepted tree/window/native cache reuse read-only; full recursive headers and selected old source/object/sidecar/config hashes recorded; only three new source targets independently fresh.',toolchain=subprocess.check_output([str(TOOL),'--version'],text=True).strip(),runs=runs,recorded_utc=datetime.now(timezone.utc).isoformat(),**{'pass':before==after})
 save('verification.json',v);print('FINAL',v['pass'],counts,len(decl),len(public),flush=True)
except Exception:
 save('verification.json',dict(**{'pass':False},runs=runs,error=traceback.format_exc()));raise
