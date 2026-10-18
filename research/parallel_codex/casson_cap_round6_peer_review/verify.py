"""Independent fresh4/all58 cap-and-seam review; use accepted old39 objects."""
from pathlib import Path
import collections,datetime,hashlib,importlib.util,json,os,re,subprocess,sys,time
sys.dont_write_bytecode=True
PEER=Path(__file__).resolve().parent;ROOT=PEER.parents[2]
W=ROOT/'research/parallel_codex/casson_relative/round6';PROJECT=ROOT/'stable435/formal';REFERENCE=ROOT/'stable435/differential-geometry'
TOOL=ROOT/'toolchains/lean-4.35.0-darwin_aarch64/bin/lean'
EV=PEER/'evidence';OBJ=EV/'objects';EV.mkdir(exist_ok=True);OBJ.mkdir(exist_ok=True)
assert not list(OBJ.iterdir()),'Preserve independent results.'
sha=lambda p:hashlib.sha256(p.read_bytes()).hexdigest()
EXPECTED={
'ActualCapNeighborhood.lean':'ea1da0feb166691f3f50fa647e60c20d227e908fe5811098b3383f22998c393e',
'CapProductAcrossSeams.lean':'9c4fbca60a095b765396036f08a2e596eb1a93c49dbf5fba911ab30f95f0f4b1',
'FiniteCapSeamConsumer.lean':'322dd05cc22a26191dc492741609664d69b4dee10b8e4edb5e2efbd90f0fb559',
'AmbientCapCharts.lean':'8b6cd684b239e905d3eef2a9af9c9ff6a4064064474f32ff8410d729b74af81a'}
sources=[W/n for n in EXPECTED];targets={p.stem:p for p in sources}
author=json.loads((W/'final_evidence/verification.json').read_text());assert author['pass'] and author['axiom_queries']==58 and author['sources']==EXPECTED
freeze=json.loads((W/'FREEZE.json').read_text())['sha256'];assert all(freeze[n]==h and sha(W/n)==h for n,h in EXPECTED.items())
assert all(sha(W/n)==h for n,h in freeze.items()),'Author static freeze changed.'
OLD=PEER.with_name('older_compression_peer_review');oldv=json.loads((OLD/'evidence/verification.json').read_text());assert oldv['pass'] and json.loads((OLD/'review-summary.json').read_text())['review_pass']
oldf=json.loads((OLD/'evidence/freeze-input.json').read_text());old39=oldv['sources'];old12=oldf['older_research_prerequisites']
assert len(old39)==39 and len(old12)==12 and all(sha(ROOT/n)==h for n,h in old39.items())
oldcfg=json.loads((OLD/'evidence/environment.json').read_text())
ordinary=[b for b in oldcfg['LEAN_PATH'].split(os.pathsep) if '/research/' not in b]
base=[str(OLD/'evidence/objects'),str(OLD/'evidence/prerequisite-objects')]+ordinary
fallbacks=[dict(module=n,path=str(Path(b)/(n+'.olean'))) for b in base for n in targets if (Path(b)/(n+'.olean')).is_file()]
assert not fallbacks and all(str(W) not in b for b in base)
search=[W]+list(map(Path,oldcfg['source_search_paths']))
spec=importlib.util.spec_from_file_location('casson_cap_round6_peer_parser',ROOT/'research/build435stable/verify-current.py')
parser=importlib.util.module_from_spec(spec);spec.loader.exec_module(parser);clean=parser.without_comments

def imports(p):
 out=[]
 for line in clean(p.read_text()).splitlines():
  line=line.strip()
  if not line or line in ['module','prelude']:continue
  m=re.fullmatch(r'(?:(?:public|private|meta)\s+)*import\s+(?:all\s+)?([\w.\s]+)',line)
  if not m:break
  out.extend(m[1].split())
 return out
seen=set();resolved={};unresolved=set()
def visit(p):
 p=p.resolve()
 if p in seen:return
 seen.add(p)
 for n in imports(p):
  rel=Path(*n.split('.')).with_suffix('.lean');q=next((d/rel for d in search if (d/rel).is_file()),None)
  if q is None:unresolved.add(n)
  else:resolved[n]=q.resolve();visit(q)
init=TOOL.parent.parent/'src/lean/Init.lean';resolved['Init']=init.resolve();visit(init)
for p in sources:visit(p)
headers=len(seen);assert not unresolved,sorted(unresolved)
authorimports=json.loads((W/'final_evidence/import-resolution.json').read_text());cache={};missing=[];replaced={};legacy={}
for n,source in sorted(resolved.items()):
 if n in targets:continue
 rel=Path(*n.split('.')).with_suffix('.olean');obj=next((Path(b)/rel for b in base if (Path(b)/rel).is_file()),None)
 if obj is None:missing.append(n);continue
 assert str(source)==authorimports[n]['source']
 d=dict(source=str(source.relative_to(ROOT)),source_sha256=sha(source),path=str(obj.relative_to(ROOT)),resolved_object=str(obj.resolve().relative_to(ROOT)),sha256=sha(obj))
 if d['source'] in old39:
  assert d['source_sha256']==old39[d['source']] and obj.parent==OLD/'evidence/objects'
  run=next(r for r in oldv['runs'] if r['stage']==n)
  assert run['exit_code']==0 and run['command'][-1]==str(obj)
  d['status']='Own accepted independent old39 object; replaces author old-chain object.';d['replaced_author_object']=str(Path(authorimports[n]['object']).relative_to(ROOT));replaced[n]=d
 elif '/research/' in str(obj):
  assert n in old12
  prev=old12[n]
  assert all(d[k]==prev[k] for k in ['source','source_sha256','sha256'])
  assert obj.resolve()==(ROOT/prev['path']).resolve()
  d['status']='Exact old12 whitelist prerequisite; provenance inherited from old39 review, not a new source review.';legacy[n]=d
 else:
  assert str(obj)==authorimports[n]['object']
 cache[n]=d;seen.add(obj.resolve())
assert not missing and len(replaced)==39 and len(legacy)==12
assert len(cache)==author['reused_object_count']==6281
print('closure',headers,'headers',len(cache),'reused objects; old39 independent replacements +12 frozen prerequisites',flush=True)
pattern=re.compile(r'^(?:@\[[^\n]*?\]\s*)*(?P<private>private\s+)?(?:(?:noncomputable|public|protected)\s+)*(?P<kind>theorem|lemma|def|abbrev|instance|structure|class|inductive)\s+(?P<name>[^\s({:=]+)',re.M)
public=[];private=[];inventory=[];forbidden=[]
for p in sources:
 body=clean(p.read_text());ns=re.findall(r'^namespace\s+(\S+)',body,re.M);assert len(ns)==1
 pp=[];pv=[]
 for m in pattern.finditer(body):
  d=dict(kind=m['kind'],name=ns[0]+'.'+m['name'],source=str(p.relative_to(ROOT)),line=body.count('\n',0,m.start())+1)
  assert d['kind'] not in ['structure','class','inductive']
  (pv if m['private'] else pp).append(d)
 public+=pp;private+=pv;inventory.append(dict(source=str(p.relative_to(ROOT)),sha256=sha(p),imports=imports(p),public=pp,private=pv))
 forbidden += [dict(source=str(p.relative_to(ROOT)),token=m[0]) for m in re.finditer(r'\b(?:sorry|admit|axiom|sorryAx|unsafe|implemented_by)\b',body)]
queries=[d['name'] for d in public];authorqueries=[n for v in json.loads((W/'final_evidence/declarations.json').read_text()).values() for n in v]
assert len(queries)==len(set(queries))==58 and queries==authorqueries and not forbidden
inv=EV/'inventory.json';inv.write_text(json.dumps(inventory,indent=2)+'\n')
audit=EV/'AxiomAudit.lean';audit.write_text('import AmbientCapCharts\n'+''.join('#print axioms '+n+'\n' for n in queries))
config=EV/'environment.json';config.write_text(json.dumps(dict(LEAN_PATH=os.pathsep.join([str(OBJ)]+base),source_search_paths=list(map(str,search)),old39_independent_object_replacements=True,other_research_whitelist_count=12,new_source_object_fallbacks=fallbacks,cwd=str(PROJECT)),indent=2)+'\n')
cachefile=EV/'cache-reuse.json';cachefile.write_text(json.dumps(cache,indent=2)+'\n')
headerfile=EV/'resolved-header-sources.json';headerfile.write_text(json.dumps({n:str(p.relative_to(ROOT)) for n,p in sorted(resolved.items())},indent=2)+'\n')
freezeinput=EV/'freeze-input.json';freezeinput.write_text(json.dumps(dict(new_sources={str(p.relative_to(ROOT)):EXPECTED[p.name] for p in sources},reviewed_old39_source_freeze=old39,old39_independent_replacements=replaced,old12_whitelist=legacy,author_static_freeze={n:h for n,h in freeze.items()},previous_independent_evidence=str((OLD/'evidence/verification.json').relative_to(ROOT))),indent=2)+'\n')
packages=sorted(p for p in (PROJECT/'.lake/packages').iterdir() if p.is_dir() and not p.name.startswith('.'))
for p in [PROJECT,REFERENCE]+packages:
 for n in ['lakefile.toml','lakefile.lean','lake-manifest.json','lean-toolchain']:
  if (p/n).is_file():seen.add((p/n).resolve())
controls=[Path(__file__).resolve(),ROOT/'research/build435stable/verify-current.py',TOOL,W/'FREEZE.json',OLD/'REPORT.md',OLD/'review-summary.json',OLD/'semantic-read.json',OLD/'evidence/verification.json',OLD/'evidence/freeze-input.json',OLD/'evidence/environment.json',OLD/'evidence/hashes-after.json',inv,audit,config,cachefile,headerfile,freezeinput]
controls += [W/n for n in freeze] # exact frozen static checkpoint only; no other/live branch files
for p in controls:seen.add(p.resolve())
hashes=lambda:{str(p.relative_to(ROOT)):sha(p) for p in sorted(seen)}
before=hashes();(EV/'hashes-before.json').write_text(json.dumps(before,indent=2)+'\n')
print('preflight fresh4/all58',len(private),'private helpers',len(before),'hashes',flush=True)
env=os.environ.copy();env['LEAN_PATH']=json.loads(config.read_text())['LEAN_PATH'];runs=[]
for p in sources+[audit]:
 cmd=[str(TOOL),'--root='+str(p.parent),str(p)]
 if p in sources:cmd+=['-o',str(OBJ/(p.stem+'.olean'))]
 t=time.monotonic();r=subprocess.run(cmd,cwd=PROJECT,env=env,capture_output=True,text=True);log=r.stdout+r.stderr
 (EV/(p.stem+'.log')).write_text(log);runs.append(dict(stage=p.stem,exit_code=r.returncode,diagnostic_bytes=len(log.encode()),warnings=log.count('warning:'),command=cmd,seconds=round(time.monotonic()-t,3)))
 print(p.stem,r.returncode,len(log.encode()),flush=True)
 if r.returncode:print(log,flush=True);break
log=(EV/'AxiomAudit.log').read_text() if len(runs)==5 else ''
reported=re.findall(r"^'([^']+)' (?:depends on axioms:|does not depend on any axioms)",log,re.M)
blocks=re.findall(r"^'([^']+)' (depends on axioms:\s*\[[^\]]*\]|does not depend on any axioms)",log,re.M)
by_name={n:sorted(a.strip() for a in re.search(r'\[([^\]]*)\]',s)[1].split(',') if a.strip()) if '[' in s else [] for n,s in blocks};(EV/'axioms-by-declaration.json').write_text(json.dumps(by_name,indent=2)+'\n')
after=hashes();(EV/'hashes-after.json').write_text(json.dumps(after,indent=2)+'\n')
passed=(len(runs)==5 and all(r['exit_code']==0 and r['warnings']==0 for r in runs) and all(r['diagnostic_bytes']==0 for r in runs[:4]) and reported==queries and all(by_name[n]==['Classical.choice','Quot.sound','propext'] for n in queries) and before==after and all(sha(W/n)==h for n,h in freeze.items()))
v=dict(source_count=4,public_count=58,private_helper_count=len(private),all_public_queries=queries,sources={str(p.relative_to(ROOT)):EXPECTED[p.name] for p in sources},runs=runs,axioms_by_declaration=by_name,actual_import_header_source_count=headers,implicit_Init_closure_included=True,reused_object_count=len(cache),independent_old39_replacements=len(replaced),other_frozen_research_prerequisites=len(legacy),tracked_hash_count=len(before),hashes_unchanged=before==after,author_static_freeze_unchanged=all(sha(W/n)==h for n,h in freeze.items()),new_source_object_fallbacks=fallbacks,author_new_objects_excluded=True,unresolved_imports=sorted(unresolved),missing_reused_objects=missing,forbidden_tokens=forbidden,scope='Independent full4/all58 review; true ambient S3 charts for both entire old caps and all cap-parent seams, whole old disk membership iff coordinate2=0. Same original Filled via actual small-radius transport. Whole-disk product, outer-boundary half-plane charts, full-torus pair and framing remain unproved.',full_original_theorem_proved=False,recorded_utc=datetime.datetime.now(datetime.timezone.utc).isoformat(),toolchain=subprocess.check_output([str(TOOL),'--version'],text=True).strip())
v['pass']=passed;(EV/'verification.json').write_text(json.dumps(v,indent=2)+'\n');print('FINAL',passed,headers,len(cache),len(before),flush=True);raise SystemExit(0 if passed else 1)
