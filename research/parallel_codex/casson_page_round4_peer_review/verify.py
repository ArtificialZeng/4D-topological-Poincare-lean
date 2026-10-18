"""Independent empty-prefix fresh6/all31; exact page quotient and original tube containment."""
from pathlib import Path
import collections,datetime,hashlib,importlib.util,json,os,re,subprocess,sys,time
sys.dont_write_bytecode=True
PEER=Path(__file__).resolve().parent;ROOT=PEER.parents[2]
WORK=PEER.with_name('casson_relative')/'round4'
PROJECT=ROOT/'stable435/formal';REFERENCE=ROOT/'stable435/differential-geometry'
TOOL=ROOT/'toolchains/lean-4.35.0-darwin_aarch64/bin/lean'
EV=PEER/'evidence';OBJ=EV/'objects';EV.mkdir(exist_ok=True);OBJ.mkdir(exist_ok=True)
assert not list(OBJ.iterdir()),'Preserve completed independent evidence.'
EXPECTED={
 'ActualBoundaryShrink.lean':'748bc3f90442ac30d576a51eaf98eea279df7b433e2f5d32e6ff21a8511f4feb',
 'ActualPageStrip.lean':'e6cbf3a652526e20b87fefcf5ea0ce8e82ef92756d4ad16155f315b41c42eab2',
 'ActualOutsideCorrection.lean':'afad124e893a3bfe371f8a56248b9b13785059749fb73f3b38b20ba1de1d259c',
 'ActualOutsidePage.lean':'2aa216f2daa1421fc0c7028e1b555641b263d84c09d06eebad080f7b07373cff',
 'ActualLocalPage.lean':'42e8e10e921ca8a84ca85f3fd5e9ee338b8a8357201531d1c8dc47f4deaf19de',
 'ActualParentPage.lean':'7df67a9baecd072fff30eb3d82a7678e4e642c2689d03082cce9ae65b90cda80'}
sources=[WORK/n for n in EXPECTED]
AUTHOR=WORK/'evidence/verification.json';CONFIG=WORK/'environment.json';FREEZE=WORK/'FREEZE.json'
sha=lambda p:hashlib.sha256(p.read_bytes()).hexdigest()
author=json.loads(AUTHOR.read_text());assert author['pass']
freeze=json.loads(FREEZE.read_text())['sha256']
assert all(freeze[n]==h and sha(WORK/n)==h for n,h in EXPECTED.items())
assert all(sha(WORK/n)==h for n,h in freeze.items())
OLD2=PEER.with_name('casson_pair_round2_peer_review')
OLD3=PEER.with_name('casson_surgery_round3_peer_review')
prior_files=[p/'evidence/verification.json' for p in [OLD2,OLD3]]
prior_sources={};prior_outputs={}
for old,record in zip([OLD2,OLD3],prior_files):
 result=json.loads(record.read_text());assert result['pass']
 prior_sources.update(result['sources'])
 for n,h in result['sources'].items():
  assert sha(ROOT/n)==h
  name=Path(n).stem;obj=old/'evidence/objects'/(name+'.olean')
  run=next(r for r in result['runs'] if r['stage']==name)
  assert obj.is_file() and run['exit_code']==0 and run['command'][-1]==str(obj)
  prior_outputs[name]=dict(path=str(obj.relative_to(ROOT)),sha256=sha(obj),evidence=str(record.relative_to(ROOT)))
assert len(prior_outputs)==3
prior_hashes=json.loads((OLD3/'evidence/hashes-after.json').read_text())
spec=importlib.util.spec_from_file_location('casson_page_round4_peer_parser',ROOT/'research/build435stable/verify-current.py')
parser=importlib.util.module_from_spec(spec);spec.loader.exec_module(parser)
clean=parser.without_comments
authorbase=json.loads(CONFIG.read_text())['LEAN_PATH'].split(os.pathsep)
forbidden_prefixes={(WORK/'objects').resolve(),(WORK.parent/'round3/objects').resolve(),(WORK.parent/'objects-round2').resolve()}
base=[str(p/'evidence/objects') for p in [OLD3,OLD2]]+list(dict.fromkeys(b for b in authorbase if Path(b).resolve() not in forbidden_prefixes))
assert all(Path(b).resolve() not in forbidden_prefixes for b in base)
author_cache_file=WORK/'evidence/cache-reuse.json'
author_cache=json.loads(author_cache_file.read_text())['all_imported_caches']
expected_research={d['module']:d for d in author_cache if '/research/' in d['path'] and not d['round4_output']}
assert len(expected_research)==16
modules={p.stem:p for p in sources}
fallbacks=[dict(module=n,path=str(Path(b)/(n+'.olean'))) for b in base for n in modules if (Path(b)/(n+'.olean')).is_file()]
assert not fallbacks
packages=sorted(p for p in (PROJECT/'.lake/packages').iterdir() if p.is_dir() and not p.name.startswith('.'))
research_sources=[(Path(b).parent if Path(b).name=='objects' else Path(b)) for b in authorbase if '/research/' in b and Path(b).resolve() not in forbidden_prefixes]
search=list(dict.fromkeys([WORK,WORK.parent/'round3',WORK.parent]+research_sources+[PROJECT,REFERENCE]+packages))+[TOOL.parent.parent/'src/lean',TOOL.parent.parent/'src/lean/lake']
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
  rel=Path(*n.split('.')).with_suffix('.lean');found=next((d/rel for d in search if (d/rel).is_file()),None)
  if found is None:unresolved.add(n)
  else:resolved[n]=found.resolve();visit(found)
# Lean automatically imports Init for each non-prelude source, in addition
# to its explicit imports. Include that actual dependency closure as well.
assert all(not re.search(r'^prelude\s*$',clean(p.read_text()),re.M) for p in sources)
implicit_init=TOOL.parent.parent/'src/lean/Init.lean'
resolved['Init']=implicit_init.resolve()
visit(implicit_init)
for p in sources:visit(p)
headercount=len(seen);assert not unresolved,sorted(unresolved)
cache={};missing=[]
for n,source in sorted(resolved.items()):
 if n in modules:continue
 rel=Path(*n.split('.')).with_suffix('.olean');obj=next((Path(d)/rel for d in base if (Path(d)/rel).is_file()),None)
 if obj is None:missing.append(n)
 else:
  cache[n]=dict(path=str(obj.relative_to(ROOT)),source=str(source.relative_to(ROOT)))
  seen.add(obj.resolve())
assert not missing,missing
assert set(cache)=={d['module'] for d in author_cache if not d['round4_output']}
research_reuse={n:d for n,d in cache.items() if d['path'].startswith('research/')}
assert set(research_reuse)==set(expected_research)
for n,d in research_reuse.items():
 source=ROOT/d['source'];obj=ROOT/d['path']
 assert d['source'] in prior_hashes and sha(source)==prior_hashes[d['source']]
 if n in prior_outputs:
  assert d['path']==prior_outputs[n]['path'] and sha(obj)==prior_outputs[n]['sha256']
 else:
  assert obj==Path(expected_research[n]['path']) and sha(obj)==expected_research[n]['sha256']
  assert d['path'] in prior_hashes and sha(obj)==prior_hashes[d['path']]
print('closure',headercount,'headers',len(cache),'old objects; three independent replacements and thirteen frozen old research caches',flush=True)
for d in [PROJECT,REFERENCE]+packages:
 for n in ['lakefile.toml','lakefile.lean','lake-manifest.json','lean-toolchain']:
  if (d/n).is_file():seen.add((d/n).resolve())
pattern=re.compile(r'^(?:@\[[^\n]*?\]\s*)*(?P<private>private\s+)?(?:(?:noncomputable|public|protected)\s+)*(?P<kind>theorem|lemma|def|abbrev|instance|structure|class|inductive)\s+(?P<name>[^\s({:=]+)',re.M)
counts={'ActualBoundaryShrink':(1,5),'ActualPageStrip':(1,2),'ActualOutsideCorrection':(3,20),'ActualOutsidePage':(7,7),'ActualLocalPage':(17,12),'ActualParentPage':(2,1)}
public=[];private=[];inventory=[];forbidden=[]
for p in sources:
 body=clean(p.read_text());ns=re.findall(r'^namespace\s+(\S+)',body,re.M)
 assert ns==['Poincare4D.Round4'+p.stem]
 pp=[];pv=[]
 for m in pattern.finditer(body):
  d=dict(kind=m['kind'],name=ns[0]+'.'+m['name'],line=body.count('\n',0,m.start())+1,source=str(p.relative_to(ROOT)))
  (pv if m['private'] else pp).append(d)
 assert (len(pp),len(pv))==counts[p.stem]
 public+=pp;private+=pv
 inventory.append(dict(source=str(p.relative_to(ROOT)),sha256=sha(p),imports=imports(p),public=pp,private=pv))
 forbidden += [dict(source=str(p.relative_to(ROOT)),token=m[0]) for m in re.finditer(r'\b(?:sorry|admit|axiom|sorryAx|implemented_by|unsafe)\b',body)]
queries=[d['name'] for d in public]
assert len(queries)==len(set(queries))==31 and len(private)==47 and not forbidden
assert author['all_public_queries']==queries
assert json.loads((WORK/'public-declarations.json').read_text())==queries
inventoryfile=EV/'inventory.json';inventoryfile.write_text(json.dumps(inventory,indent=2)+'\n')
audit=EV/'AxiomAudit.lean';audit.write_text('import ActualParentPage\n'+''.join('#print axioms '+n+'\n' for n in queries))
conf=EV/'environment.json';conf.write_text(json.dumps(dict(LEAN_PATH=os.pathsep.join([str(OBJ)]+base),source_search_paths=list(map(str,search)),author_new_object_path_removed=True,old_research_object_modules=sorted(research_reuse),independent_object_replacements=prior_outputs,new_source_object_fallbacks=fallbacks,cwd=str(PROJECT)),indent=2)+'\n')
cachefile=EV/'old-cache-reuse.json';cachefile.write_text(json.dumps(cache,indent=2)+'\n')
headersfile=EV/'resolved-header-sources.json';headersfile.write_text(json.dumps({n:str(p.relative_to(ROOT)) for n,p in sorted(resolved.items())},indent=2)+'\n')
freezeinput=EV/'freeze-input.json';freezeinput.write_text(json.dumps(dict(new_sources={str(p.relative_to(ROOT)):sha(p) for p in sources},independently_reviewed_source_replacements=prior_sources,independent_object_replacements=prior_outputs,reused_old_research={n:dict(**d,source_sha256=sha(ROOT/d['source']),object_sha256=sha(ROOT/d['path'])) for n,d in research_reuse.items()},prior_records=[str(p.relative_to(ROOT)) for p in prior_files]),indent=2)+'\n')
for p in [Path(__file__).resolve(),ROOT/'research/build435stable/verify-current.py',AUTHOR,CONFIG,FREEZE,TOOL,inventoryfile,audit,conf,cachefile,headersfile,freezeinput,WORK/'HANDOFF.md',WORK/'PROGRESS.json',WORK/'public-declarations.json',WORK/'prior-freeze.json',author_cache_file,*prior_files,OLD2/'REPORT.md',OLD3/'REPORT.md',OLD3/'evidence/hashes-after.json']:
 seen.add(p.resolve())
hashes=lambda:{str(p.relative_to(ROOT)):sha(p) for p in sorted(seen)}
before=hashes();(EV/'hashes-before.json').write_text(json.dumps(before,indent=2)+'\n')
print('preflight',len(sources),'fresh sources',len(queries),'public',len(before),'hashes',flush=True)
env=os.environ.copy();env['LEAN_PATH']=json.loads(conf.read_text())['LEAN_PATH'];runs=[]
for p in sources+[audit]:
 cmd=[str(TOOL),'--root='+str(p.parent),str(p)]
 if p in sources:cmd+=['-o',str(OBJ/(p.stem+'.olean'))]
 t=time.monotonic();r=subprocess.run(cmd,cwd=PROJECT,env=env,capture_output=True,text=True);log=r.stdout+r.stderr
 (EV/(p.stem+'.log')).write_text(log)
 runs.append(dict(stage=p.stem,exit_code=r.returncode,diagnostic_bytes=len(log.encode()),warnings=log.count('warning:'),command=cmd,seconds=round(time.monotonic()-t,3)))
 print(p.stem,r.returncode,len(log.encode()),flush=True)
 if r.returncode:print(log,flush=True);break
log=(EV/'AxiomAudit.log').read_text() if len(runs)==7 else ''
reported=re.findall(r"^'([^']+)' (?:depends on axioms:|does not depend on any axioms)",log,re.M)
blocks=re.findall(r"^'([^']+)' (depends on axioms:\s*\[[^\]]*\]|does not depend on any axioms)",log,re.M)
by_name={n:sorted(a.strip() for a in re.search(r'\[([^\]]*)\]',v)[1].split(',') if a.strip()) if '[' in v else [] for n,v in blocks}
axioms=sorted({a for aa in by_name.values() for a in aa});(EV/'axioms-by-declaration.json').write_text(json.dumps(by_name,indent=2)+'\n')
after=hashes();(EV/'hashes-after.json').write_text(json.dumps(after,indent=2)+'\n')
passed=(len(runs)==7 and all(r['exit_code']==0 and r['warnings']==0 for r in runs)
 and all(r['diagnostic_bytes']==0 for r in runs[:6]) and reported==queries
 and all(by_name[n]==['Classical.choice','Quot.sound','propext'] for n in queries)
 and before==after and all(sha(WORK/n)==h for n,h in freeze.items()))
v=dict(source_count=6,public_count=31,all_public_queries=queries,private_helper_count=47,axioms=axioms,
 axiom_set_counts=dict(collections.Counter(', '.join(a) if a else 'none' for a in by_name.values())),
 sources={str(p.relative_to(ROOT)):sha(p) for p in sources},runs=runs,actual_import_header_source_count=headercount,implicit_Init_closure_included=True,
 reused_old_object_count=len(cache),tracked_hash_count=len(before),hashes_unchanged=before==after,
 forbidden_tokens=forbidden,unresolved_imports=sorted(unresolved),missing_old_objects=missing,
 new_source_object_fallbacks=fallbacks,author_new_object_path_removed=True,
 old_research_object_modules=sorted(research_reuse),independently_reviewed_object_replacement_count=3,
 preexisting_other_research_object_count=13,
 scope='Independent whole6/all31 official4.35 plus full semantics and all47 private helpers. Three prior round2/3 target modules selected from independent peer objects; thirteen other frozen older research dependencies and package/reference/canonical/toolchain caches reused and hashed, not rebuilt. All six author new objects excluded.',
 recorded_utc=datetime.datetime.now(datetime.timezone.utc).isoformat(),
 toolchain=subprocess.check_output([str(TOOL),'--version'],text=True).strip(),
 actual_complete_page_quotient_closed_embedding=True,all_original_port_cross_fibers_proved=True,
 supported_shrink_applies_to_full_original_closed_radius_disk=True,
 original_finite_real_diameter_annulus_contained_in_page=True,
 exact_page_tube_intersection_or_outer_annulus_or_local_flatness_or_compression_or_full_pair_proved=False)
v['pass']=passed;(EV/'verification.json').write_text(json.dumps(v,indent=2)+'\n')
print('FINAL',passed,headercount,len(cache),len(before),flush=True)
raise SystemExit(0 if passed else 1)
