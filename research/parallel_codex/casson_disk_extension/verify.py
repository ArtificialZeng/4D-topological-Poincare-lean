"""Author fresh3/all29 gate: entire enlarged disk in the same S3; accepted independent prerequisites only."""
from pathlib import Path
import datetime,hashlib,importlib.util,json,os,re,subprocess,sys,time
sys.dont_write_bytecode=True
W=Path(__file__).resolve().parent;ROOT=W.parents[2];PROJECT=ROOT/'stable435/formal';REFERENCE=ROOT/'stable435/differential-geometry'
EV=W/'evidence';OBJ=EV/'objects';EV.mkdir(exist_ok=True);OBJ.mkdir(exist_ok=True)
assert not list(OBJ.iterdir()),'Preserve completed fresh author evidence.'
sha=lambda p:hashlib.sha256(p.read_bytes()).hexdigest()
FREEZE=W/'source-freeze.json';EXPECTED=json.loads(FREEZE.read_text());sources=[ROOT/n for n in EXPECTED];targets={p.stem:p for p in sources}
assert len(sources)==3 and all(sha(p)==EXPECTED[str(p.relative_to(ROOT))] for p in sources)
CONFIG=W/'environment.json';cfg=json.loads(CONFIG.read_text());TOOL=Path(cfg['tool'])
base=[b for b in cfg['LEAN_PATH'].split(os.pathsep) if Path(b).resolve()!=(W/'objects').resolve()]
assert all('_peer_review/evidence/objects' in b or '/older_compression_peer_review/evidence/prerequisite-objects' in b or '/research/' not in b for b in base)
fallbacks=[dict(module=n,path=str(Path(b)/(n+'.olean'))) for b in base for n in targets if (Path(b)/(n+'.olean')).is_file()]
assert not fallbacks
search=list(map(Path,cfg['source_search_paths']));assert search[0]==W and not any('/round8' in str(p) for p in search)
spec=importlib.util.spec_from_file_location('casson_disk_extension_author_parser',ROOT/'research/build435stable/verify-current.py')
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
old12=json.loads((W.parent/'older_compression_peer_review/evidence/freeze-input.json').read_text())['older_research_prerequisites']
cache={};missing=[];reviewed={};reviewdirs=set()
for n,source in sorted(resolved.items()):
 if n in targets:continue
 rel=Path(*n.split('.')).with_suffix('.olean');obj=next((Path(b)/rel for b in base if (Path(b)/rel).is_file()),None)
 if obj is None:missing.append(n);continue
 d=dict(source=str(source.relative_to(ROOT)),source_sha256=sha(source),path=str(obj.relative_to(ROOT)),sha256=sha(obj))
 if '/research/' in str(obj):
  if n in old12:
   old=old12[n]; assert d['source']==old['source'] and d['source_sha256']==old['source_sha256'] and d['sha256']==old['sha256']
   assert obj.resolve()==(ROOT/old['selected_alias']).resolve()
   d['status']='Inherited exact old12 frozen prerequisite, not reviewed anew';cache[n]=d;seen.add(obj.resolve())
   for side in obj.parent.glob(obj.stem+'.*'):
    if side.is_file():seen.add(side.resolve())
   continue
  peer=obj.parent.parent.parent;assert peer.name.endswith('_peer_review')
  vfile=peer/'evidence/verification.json';v=json.loads(vfile.read_text());assert v['pass'] and v['sources'][d['source']]==d['source_sha256']
  run=next(r for r in v['runs'] if r['stage']==n)
  assert run['exit_code']==0 and run['command'][-1]==str(obj)
  d['independent_evidence']=str(vfile.relative_to(ROOT));reviewed[n]=d;reviewdirs.add(peer)
 cache[n]=d;seen.add(obj.resolve())
 for side in obj.parent.glob(obj.stem+'.*'):
  if side.is_file():seen.add(side.resolve())
assert not missing
print('closure',headers,'headers',len(cache),'reused objects',len(reviewed),'independent research prerequisites',flush=True)
pattern=re.compile(r'^(?:@\[[^\n]*?\]\s*)*(?P<private>private\s+)?(?:(?:noncomputable|public|protected)\s+)*(?P<kind>theorem|lemma|def|abbrev|instance|structure|class|inductive)\s+(?P<name>[^\s({:=]+)',re.M)
public=[];private=[];inventory=[];forbidden=[]
for p in sources:
 body=clean(p.read_text());assert re.findall(r'^namespace\s+(\S+)',body,re.M)==['Poincare4D.CassonDiskExtension']
 pp=[];pv=[]
 for m in pattern.finditer(body):
  d=dict(kind=m['kind'],name='Poincare4D.CassonDiskExtension.'+m['name'],source=str(p.relative_to(ROOT)),line=body.count('\n',0,m.start())+1)
  (pv if m['private'] else pp).append(d)
 public+=pp;private+=pv;inventory.append(dict(source=str(p.relative_to(ROOT)),sha256=sha(p),imports=imports(p),public=pp,private=pv))
 forbidden += [dict(source=str(p.relative_to(ROOT)),token=m[0]) for m in re.finditer(r'\b(?:sorry|admit|axiom|sorryAx|unsafe|implemented_by)\b',body)]
 assert not re.search(r'\b(?:exists_actual_controlled_ends|exists_actual_W_package|exists_actual_smooth_controlled_barriers)\b',body),'No second existential cap selection.'
queries=[d['name'] for d in public];assert len(queries)==len(set(queries))==29 and len(private)==19 and not forbidden
inv=EV/'inventory.json';inv.write_text(json.dumps(inventory,indent=2)+'\n')
audit=EV/'AxiomAudit.lean';audit.write_text('import ExpandedDiskBoundaryCharts\n'+''.join('#print axioms '+n+'\n' for n in queries))
environment=EV/'environment.json';environment.write_text(json.dumps(dict(LEAN_PATH=os.pathsep.join([str(OBJ)]+base),source_search_paths=list(map(str,search)),preliminary_own_objects_removed=True,new_source_object_fallbacks=fallbacks,cwd=str(PROJECT)),indent=2)+'\n')
cachefile=EV/'cache-reuse.json';cachefile.write_text(json.dumps(cache,indent=2)+'\n')
headerfile=EV/'resolved-header-sources.json';headerfile.write_text(json.dumps({n:str(p.relative_to(ROOT)) for n,p in sorted(resolved.items())},indent=2)+'\n')
freezeinput=EV/'freeze-input.json';freezeinput.write_text(json.dumps(dict(new_sources=EXPECTED,reviewed_prerequisite_sources={d['source']:d['source_sha256'] for d in reviewed.values()},reviewed_prerequisite_objects=reviewed),indent=2)+'\n')
packages=sorted(p for p in (PROJECT/'.lake/packages').iterdir() if p.is_dir() and not p.name.startswith('.'))
for p in [PROJECT,REFERENCE]+packages:
 for n in ['lakefile.toml','lakefile.lean','lake-manifest.json','lean-toolchain']:
  if (p/n).is_file():seen.add((p/n).resolve())
controls=[Path(__file__).resolve(),ROOT/'research/build435stable/verify-current.py',TOOL,CONFIG,FREEZE,inv,audit,environment,cachefile,headerfile,freezeinput]
for p in reviewdirs:
 controls += [p/'REPORT.md',p/'evidence/verification.json']
 controls += sorted((p/'evidence').glob('*hash*.json'))
for p in controls:seen.add(p.resolve())
hashes=lambda:{str(p.relative_to(ROOT)):sha(p) for p in sorted(seen)}
before=hashes();(EV/'hashes-before.json').write_text(json.dumps(before,indent=2)+'\n')
print('preflight fresh3/all29',len(before),'hashes',flush=True)
env=os.environ.copy();env['LEAN_PATH']=json.loads(environment.read_text())['LEAN_PATH'];runs=[]
for p in sources+[audit]:
 cmd=[str(TOOL),'--root='+str(p.parent),str(p)]
 if p in sources:cmd+=['-o',str(OBJ/(p.stem+'.olean'))]
 t=time.monotonic();r=subprocess.run(cmd,cwd=PROJECT,env=env,capture_output=True,text=True);log=r.stdout+r.stderr
 (EV/(p.stem+'.log')).write_text(log);runs.append(dict(stage=p.stem,exit_code=r.returncode,diagnostic_bytes=len(log.encode()),warnings=log.count('warning:'),command=cmd,seconds=round(time.monotonic()-t,3)))
 print(p.stem,r.returncode,len(log.encode()),flush=True)
 if r.returncode:print(log,flush=True);break
log=(EV/'AxiomAudit.log').read_text() if len(runs)==4 else ''
reported=re.findall(r"^'([^']+)' (?:depends on axioms:|does not depend on any axioms)",log,re.M)
blocks=re.findall(r"^'([^']+)' (depends on axioms:\s*\[[^\]]*\]|does not depend on any axioms)",log,re.M)
by_name={n:sorted(a.strip() for a in re.search(r'\[([^\]]*)\]',s)[1].split(',') if a.strip()) if '[' in s else [] for n,s in blocks};(EV/'axioms-by-declaration.json').write_text(json.dumps(by_name,indent=2)+'\n')
after=hashes();(EV/'hashes-after.json').write_text(json.dumps(after,indent=2)+'\n')
passed=(len(runs)==4 and all(r['exit_code']==0 and r['warnings']==0 for r in runs) and all(r['diagnostic_bytes']==0 for r in runs[:3]) and reported==queries and all(set(by_name[n])<={'Classical.choice','Quot.sound','propext'} for n in queries) and before==after and all(sha(ROOT/n)==h for n,h in EXPECTED.items()))
v=dict(source_count=3,public_count=29,private_helper_count=len(private),sources=EXPECTED,all_public_queries=queries,runs=runs,axioms_by_declaration=by_name,actual_import_header_source_count=headers,implicit_Init_closure_included=True,reused_old_object_count=len(cache),reused_independent_research_object_count=len(reviewed),reused_exact_old12_count=sum(1 for d in cache.values() if d.get('status','').startswith('Inherited exact old12')),tracked_hash_count=len(before),hashes_unchanged=before==after,new_source_object_fallbacks=fallbacks,forbidden_tokens=forbidden,unresolved_imports=sorted(unresolved),missing_reused_objects=missing,scope='Author verification: actual enlarged radius33/32 D2 closed embedding into the same S3, old D2 pointwise preserved in base interior, exact whole retained-torus read, actual old-seam plane/new-boundary halfplane charts and complete old positive-annulus parameter formula. Accepted independent A7/A6/old39 caches and exact old12 prerequisites; no old sources rebuilt. No global normal product, ambient unknot, full torus standard pair, framing, DET or original theorem.',full_original_theorem_proved=False,independent_review=False,recorded_utc=datetime.datetime.now(datetime.timezone.utc).isoformat(),toolchain=subprocess.check_output([str(TOOL),'--version'],text=True).strip())
v['pass']=passed;(EV/'verification.json').write_text(json.dumps(v,indent=2)+'\n');(EV/'fresh-object-hashes.json').write_text(json.dumps({str(p.relative_to(ROOT)):sha(p) for p in OBJ.glob('*.olean')},indent=2)+'\n');print('FINAL',passed,headers,len(cache),len(before),flush=True);raise SystemExit(0 if passed else 1)
