"""Independent fresh39 whole old compression chain; no author target-object fallback."""
from pathlib import Path
import collections,datetime,hashlib,importlib.util,json,os,re,subprocess,sys,time
sys.dont_write_bytecode=True
PEER=Path(__file__).resolve().parent;ROOT=PEER.parents[2]
W=ROOT/'research/core_framed_tube_bridge';PROJECT=ROOT/'stable435/formal'
REFERENCE=ROOT/'stable435/differential-geometry'
TOOL=ROOT/'toolchains/lean-4.35.0-darwin_aarch64/bin/lean'
EV=PEER/'evidence';OBJ=EV/'objects';CACHE=EV/'prerequisite-objects'
for p in [EV,OBJ,CACHE]:p.mkdir(exist_ok=True)
assert not list(OBJ.iterdir()) and not list(CACHE.iterdir()),'Preserve completed independent evidence.'
sha=lambda p:hashlib.sha256(p.read_bytes()).hexdigest()
manifest_names=['GeneratorSurface-freeze.json','GeneratorCompression-freeze.json',
 'GeneratorCompressionDisk-partial-freeze.json','GeneratorWholeDisk-freeze.json']
evidence_names=['generator_surface_evidence','generator_compression_evidence',
 'generator_disk_piece_evidence','generator_whole_disk_evidence']
expected={};author_records=[]
for m,e in zip(manifest_names,evidence_names):
 f=json.loads((W/m).read_text());a=json.loads((W/e/'verification.json').read_text())
 assert a['pass'] and f['sources']==a['sources']
 assert not set(expected).intersection(f['sources'])
 expected.update(f['sources']);author_records.append(W/e/'verification.json')
assert len(expected)==39 and all(sha(ROOT/n)==h for n,h in expected.items())
sources=[ROOT/n for n in expected];targets={p.stem:p for p in sources}
spec=importlib.util.spec_from_file_location('older_compression_peer_parser',ROOT/'research/build435stable/verify-current.py')
parser=importlib.util.module_from_spec(spec);spec.loader.exec_module(parser);clean=parser.without_comments
config=W/'generator_whole_disk_evidence/environment.json'
cfg=json.loads(config.read_text());authorbase=cfg['LEAN_PATH'].split(os.pathsep)
ordinary=list(dict.fromkeys(b for b in authorbase if '/research/' not in b))
assert ordinary and all('/research/' not in b for b in ordinary)
search=list(map(Path,cfg['source_search_paths']))
assert search[0]==W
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
old_peer=PEER.with_name('casson_page_round4_peer_review')
old_result=json.loads((old_peer/'evidence/verification.json').read_text());assert old_result['pass']
old_hashes=json.loads((old_peer/'evidence/hashes-after.json').read_text())
cache={};missing=[];research={}
for n,source in sorted(resolved.items()):
 if n in targets:continue
 rel=Path(*n.split('.')).with_suffix('.olean')
 obj=next((Path(d)/rel for d in authorbase if (Path(d)/rel).is_file()),None)
 if obj is None:missing.append(n);continue
 entry=dict(source=str(source.relative_to(ROOT)),source_sha256=sha(source),path=str(obj.relative_to(ROOT)),sha256=sha(obj))
 if '/research/' in str(obj):
  assert entry['source'] in old_hashes and sha(source)==old_hashes[entry['source']],entry
  assert entry['path'] in old_hashes and sha(obj)==old_hashes[entry['path']],entry
  alias=CACHE/rel;alias.parent.mkdir(parents=True,exist_ok=True);alias.symlink_to(obj)
  entry['selected_alias']=str(alias.relative_to(ROOT));research[n]=entry
 else:
  chosen=next((Path(d)/rel for d in ordinary if (Path(d)/rel).is_file()),None)
  assert chosen==obj
 cache[n]=entry;seen.add(obj.resolve())
assert not missing,missing
assert set(research).isdisjoint(targets)
base=[str(CACHE)]+ordinary
fallbacks=[dict(module=n,path=str(Path(b)/(n+'.olean'))) for b in base for n in targets if (Path(b)/(n+'.olean')).is_file()]
assert not fallbacks
print('closure',headers,'headers',len(cache),'reused objects;',len(research),'frozen older research prerequisites',flush=True)
packages=sorted(p for p in (PROJECT/'.lake/packages').iterdir() if p.is_dir() and not p.name.startswith('.'))
for d in [PROJECT,REFERENCE]+packages:
 for n in ['lakefile.toml','lakefile.lean','lake-manifest.json','lean-toolchain']:
  if (d/n).is_file():seen.add((d/n).resolve())
pattern=re.compile(r'^(?:@\[[^\n]*?\]\s*)*(?P<private>private\s+)?(?:(?:noncomputable|public|protected)\s+)*(?P<kind>theorem|lemma|def|abbrev|instance|structure|class|inductive)\s+(?P<name>[^\s({:=]+)')
public=[];private=[];inventory=[];structures=[];forbidden=[]
for p in sources:
 body=clean(p.read_text());stack=[];pp=[];pv=[]
 for line_num,line in enumerate(body.splitlines(),1):
  text=line.strip()
  if m:=re.match(r'^namespace\s+(\S+)',text):stack.append(m[1]);continue
  if re.match(r'^end(?:\s|$)',text):
   assert stack,(p,line_num);stack.pop();continue
  m=pattern.match(text)
  if not m:continue
  assert stack,(p,line_num)
  d=dict(kind=m['kind'],name='.'.join(stack+[m['name']]),line=line_num,source=str(p.relative_to(ROOT)))
  (pv if m['private'] else pp).append(d)
  if m['kind']=='structure' and not m['private']:structures.append(d['name'])
 assert not stack,p
 public+=pp;private+=pv
 inventory.append(dict(source=str(p.relative_to(ROOT)),sha256=sha(p),imports=imports(p),public=pp,private=pv))
 forbidden += [dict(source=str(p.relative_to(ROOT)),token=m[0]) for m in re.finditer(r'\b(?:sorry|admit|axiom|sorryAx|implemented_by|unsafe)\b',body)]
queries=[d['name'] for d in public]
assert len(queries)==len(set(queries))==610 and not forbidden
assert structures==['Poincare4D.CoreFramedTubeBridge.GeneratorMarkedQuadrilateral.Quad'],structures
extra=[structures[0]+'.'+n for n in ['mk','f','g','h','k','fi','gi','hi','ki','fg','gh','hk','kf','fh','gk']]
assert len(queries+extra)==625
for start,end,record in [(0,57,author_records[0]),(57,172,author_records[1]),(172,184,author_records[2])]:
 assert queries[start:end]==json.loads(record.read_text())['all_public_queries']
assert len(queries[184:])==426
inventoryfile=EV/'inventory.json';inventoryfile.write_text(json.dumps(inventory,indent=2)+'\n')
audit=EV/'AxiomAudit.lean';audit.write_text('import GeneratorFiniteSpanningDisk\n'+''.join('#print axioms '+n+'\n' for n in queries+extra))
conf=EV/'environment.json';conf.write_text(json.dumps(dict(LEAN_PATH=os.pathsep.join([str(OBJ)]+base),source_search_paths=list(map(str,search)),all_author_target_prefixes_removed=True,fresh_source_count=39,permitted_older_research_modules=sorted(research),new_source_object_fallbacks=fallbacks,cwd=str(PROJECT)),indent=2)+'\n')
cachefile=EV/'cache-reuse.json';cachefile.write_text(json.dumps(cache,indent=2)+'\n')
headersfile=EV/'resolved-header-sources.json';headersfile.write_text(json.dumps({n:str(p.relative_to(ROOT)) for n,p in sorted(resolved.items())},indent=2)+'\n')
freezeinput=EV/'freeze-input.json';freezeinput.write_text(json.dumps(dict(sources=expected,author_records=[str(p.relative_to(ROOT)) for p in author_records],older_research_prerequisites=research,previous_independent_cache_record=str((old_peer/'evidence/hashes-after.json').relative_to(ROOT)),extra_generated_queries=extra),indent=2)+'\n')
controls=[Path(__file__).resolve(),ROOT/'research/build435stable/verify-current.py',config,*author_records,
 *[W/n for n in manifest_names],W/'GeneratorWholeDisk-REPORT.md',TOOL,inventoryfile,audit,conf,cachefile,headersfile,freezeinput,
 old_peer/'evidence/verification.json',old_peer/'evidence/hashes-after.json',old_peer/'REPORT.md']
for p in controls:seen.add(p.resolve())
hashes=lambda:{str(p.relative_to(ROOT)):sha(p) for p in sorted(seen)}
before=hashes();(EV/'hashes-before.json').write_text(json.dumps(before,indent=2)+'\n')
print('preflight',len(sources),'fresh sources',len(queries),'public plus',len(extra),'generated queries',len(before),'hashes',flush=True)
env=os.environ.copy();env['LEAN_PATH']=json.loads(conf.read_text())['LEAN_PATH'];runs=[]
for p in sources+[audit]:
 cmd=[str(TOOL),'--root='+str(p.parent),str(p)]
 if p in sources:cmd+=['-o',str(OBJ/(p.stem+'.olean'))]
 t=time.monotonic();r=subprocess.run(cmd,cwd=PROJECT,env=env,capture_output=True,text=True);log=r.stdout+r.stderr
 (EV/(p.stem+'.log')).write_text(log)
 runs.append(dict(stage=p.stem,exit_code=r.returncode,diagnostic_bytes=len(log.encode()),warnings=log.count('warning:'),command=cmd,seconds=round(time.monotonic()-t,3)))
 print(p.stem,r.returncode,len(log.encode()),flush=True)
 if r.returncode:print(log,flush=True);break
log=(EV/'AxiomAudit.log').read_text() if len(runs)==40 else ''
reported=re.findall(r"^'([^']+)' (?:depends on axioms:|does not depend on any axioms)",log,re.M)
blocks=re.findall(r"^'([^']+)' (depends on axioms:\s*\[[^\]]*\]|does not depend on any axioms)",log,re.M)
by_name={n:sorted(a.strip() for a in re.search(r'\[([^\]]*)\]',v)[1].split(',') if a.strip()) if '[' in v else [] for n,v in blocks}
axioms=sorted({a for aa in by_name.values() for a in aa});(EV/'axioms-by-declaration.json').write_text(json.dumps(by_name,indent=2)+'\n')
after=hashes();(EV/'hashes-after.json').write_text(json.dumps(after,indent=2)+'\n')
aliases_ok=all((ROOT/d['selected_alias']).resolve()==(ROOT/d['path']).resolve() for d in research.values())
passed=(len(runs)==40 and all(r['exit_code']==0 and r['warnings']==0 for r in runs)
 and all(r['diagnostic_bytes']==0 for r in runs[:-1]) and reported==queries+extra
 and all(set(by_name[n])<={'Classical.choice','Quot.sound','propext'} for n in queries+extra)
 and before==after and aliases_ok and all(sha(ROOT/n)==h for n,h in expected.items()))
v=dict(source_count=39,explicit_public_count=610,generated_query_count=15,total_query_count=625,
 all_public_queries=queries,extra_generated_queries=extra,private_helper_count=len(private),axioms=axioms,
 axiom_set_counts=dict(collections.Counter(', '.join(a) if a else 'none' for a in by_name.values())),
 sources=expected,runs=runs,actual_import_header_source_count=headers,implicit_Init_closure_included=True,
 reused_old_object_count=len(cache),older_research_prerequisite_count=len(research),tracked_hash_count=len(before),hashes_unchanged=before==after,
 forbidden_tokens=forbidden,unresolved_imports=sorted(unresolved),missing_reused_objects=missing,
 new_source_object_fallbacks=fallbacks,author_target_objects_all_excluded=True,prerequisite_aliases_unchanged=aliases_ok,
 scope='Independent complete old surface/compression/disk chain: 39 empty-prefix whole-source builds, all610 explicit public declarations, 14 Quad projections plus its constructor. Automatic Init and recursive sources, selected old caches, configuration and controls hashed. Preexisting other raw dependencies reused at exact hashes from accepted A4 independent cache record; they are prerequisites, not newly reviewed sources.',
 locally_flat_or_ambient_product_or_full_torus_or_zero_framing_proved=False,
 recorded_utc=datetime.datetime.now(datetime.timezone.utc).isoformat(),toolchain=subprocess.check_output([str(TOOL),'--version'],text=True).strip())
v['pass']=passed;(EV/'verification.json').write_text(json.dumps(v,indent=2)+'\n')
print('FINAL',passed,headers,len(cache),len(before),flush=True)
raise SystemExit(0 if passed else 1)
