"""Independent fresh2/all14 review: actual outer-torus lift and roof completion."""
from pathlib import Path
import collections,datetime,hashlib,importlib.util,json,os,re,subprocess,sys,time
sys.dont_write_bytecode=True
PEER=Path(__file__).resolve().parent;ROOT=PEER.parents[2];WORK=PEER.with_name('casson_relative')
PROJECT=ROOT/'stable435/formal';REFERENCE=ROOT/'stable435/differential-geometry'
TOOL=ROOT/'toolchains/lean-4.35.0-darwin_aarch64/bin/lean'
EV=PEER/'evidence';OBJ=EV/'objects';EV.mkdir(exist_ok=True);OBJ.mkdir(exist_ok=True)
assert not list(OBJ.iterdir()),'Preserve completed peer evidence.'
EXPECTED={'Round2ActualOuterLift.lean':'0b5beef66ad27b196dd9d6c1e5f5b28f11b18485abc0b6873e59d2d30f7123ba','Round2ActualRoofTori.lean':'57e31cd663c3028f7f10500d6ab5409f9b3c28156e67ba73d2abdf2a7fe02890'}
sources=[WORK/n for n in EXPECTED];AUTHOR=WORK/'evidence-round2/verification.json';CONFIG=WORK/'environment-round2.json';FREEZE=WORK/'FREEZE-round2.json'
sha=lambda p:hashlib.sha256(p.read_bytes()).hexdigest()
author=json.loads(AUTHOR.read_text());assert author['pass']
freeze=json.loads(FREEZE.read_text());assert all(freeze[n]==h for n,h in EXPECTED.items())
assert all(sha(WORK/n)==h for n,h in EXPECTED.items())
spec=importlib.util.spec_from_file_location('casson_round2_peer_parser',ROOT/'research/build435stable/verify-current.py');parser=importlib.util.module_from_spec(spec);spec.loader.exec_module(parser)
clean=parser.without_comments
authorbase=json.loads(CONFIG.read_text())['LEAN_PATH'].split(os.pathsep)
base=list(dict.fromkeys(b for b in authorbase if Path(b).resolve()!=(WORK/'objects-round2').resolve()))
assert all(Path(b).resolve()!=(WORK/'objects-round2').resolve() for b in base)
author_cache_file=WORK/'evidence-round2/cache-reuse.json'
author_cache=json.loads(author_cache_file.read_text())['all_imported_caches']
expected_research={d['module']:d for d in author_cache if '/research/' in d['path'] and not d['new_round2_object']}
assert len(expected_research)==13
modules={p.stem:p for p in sources}
fallbacks=[dict(module=n,path=str(Path(b)/(n+'.olean'))) for b in base for n in modules if (Path(b)/(n+'.olean')).is_file()];assert not fallbacks
packages=sorted(p for p in (PROJECT/'.lake/packages').iterdir() if p.is_dir() and not p.name.startswith('.'))
research_sources=[(Path(b).parent if Path(b).name=='objects' else Path(b)) for b in base if '/research/' in b]
search=list(dict.fromkeys([WORK]+research_sources+[PROJECT,REFERENCE]+packages))+[TOOL.parent.parent/'src/lean',TOOL.parent.parent/'src/lean/lake']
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
for p in sources:visit(p)
headercount=len(seen);assert not unresolved,sorted(unresolved)
cache={};missing=[]
for n,source in sorted(resolved.items()):
 if n in modules:continue
 rel=Path(*n.split('.')).with_suffix('.olean');obj=next((Path(d)/rel for d in base if (Path(d)/rel).is_file()),None)
 if obj is None:missing.append(n)
 else:cache[n]=dict(path=str(obj.relative_to(ROOT)),source=str(source.relative_to(ROOT)));seen.add(obj.resolve())
assert not missing,missing
research_reuse={n:d for n,d in cache.items() if d['path'].startswith('research/')}
assert set(research_reuse)==set(expected_research),(set(research_reuse),set(expected_research))
assert all(ROOT/d['path']==Path(expected_research[n]['path']) and sha(ROOT/d['path'])==expected_research[n]['sha256'] for n,d in research_reuse.items())
print('closure',headercount,'headers',len(cache),'old cache objects',flush=True)
for d in [PROJECT,REFERENCE]+packages:
 for n in ['lakefile.toml','lakefile.lean','lake-manifest.json','lean-toolchain']:
  if (d/n).is_file():seen.add((d/n).resolve())
pattern=re.compile(r'^(?P<private>private\s+)?(?:(?:noncomputable|public|protected)\s+)*(?P<kind>theorem|lemma|def|abbrev|instance|structure|class|inductive)\s+(?P<name>[^\s({:=]+)',re.M)
public=[];private=[];inventory=[];forbidden=[]
for p in sources:
 body=clean(p.read_text());ns=re.findall(r'^namespace\s+(\S+)',body,re.M);assert ns==['Poincare4D.'+p.stem]
 pp=[];pv=[]
 for m in pattern.finditer(body):
  d=dict(kind=m['kind'],name=ns[0]+'.'+m['name'],line=body.count('\n',0,m.start())+1,source=str(p.relative_to(ROOT)))
  (pv if m['private'] else pp).append(d)
 assert len(pp)==(9 if p.stem=='Round2ActualOuterLift' else 5),(p,pp)
 public+=pp;private+=pv;inventory.append(dict(source=str(p.relative_to(ROOT)),sha256=sha(p),imports=imports(p),public=pp,private=pv))
 forbidden += [dict(source=str(p.relative_to(ROOT)),token=m[0]) for m in re.finditer(r'\b(?:sorry|admit|axiom|sorryAx|implemented_by|unsafe)\b',body)]
queries=[d['name'] for d in public];assert len(queries)==14 and len(set(queries))==14 and len(private)==3 and not forbidden
assert author['public_queries']==queries
inventoryfile=EV/'inventory.json';inventoryfile.write_text(json.dumps(inventory,indent=2)+'\n')
audit=EV/'AxiomAudit.lean';audit.write_text('import Round2ActualRoofTori\n'+''.join('#print axioms '+n+'\n' for n in queries))
conf=EV/'environment.json';conf.write_text(json.dumps(dict(LEAN_PATH=os.pathsep.join([str(OBJ)]+base),source_search_paths=list(map(str,search)),author_new_object_path_removed=True,old_research_object_modules=sorted(research_reuse),new_source_object_fallbacks=fallbacks,cwd=str(PROJECT)),indent=2)+'\n')
cachefile=EV/'old-cache-reuse.json';cachefile.write_text(json.dumps(cache,indent=2)+'\n')
headersfile=EV/'resolved-header-sources.json';headersfile.write_text(json.dumps({n:str(p.relative_to(ROOT)) for n,p in sorted(resolved.items())},indent=2)+'\n')
for p in [Path(__file__).resolve(),ROOT/'research/build435stable/verify-current.py',AUTHOR,CONFIG,FREEZE,TOOL,inventoryfile,audit,conf,cachefile,headersfile,WORK/'HANDOFF-round2.md',WORK/'PROGRESS-round2.json',author_cache_file]:seen.add(p.resolve())
hashes=lambda:{str(p.relative_to(ROOT)):sha(p) for p in sorted(seen)}
before=hashes();(EV/'hashes-before.json').write_text(json.dumps(before,indent=2)+'\n')
print('preflight',len(sources),'fresh sources',len(queries),'public',len(before),'hashes',flush=True)
env=os.environ.copy();env['LEAN_PATH']=json.loads(conf.read_text())['LEAN_PATH'];runs=[]
for p in sources+[audit]:
 cmd=[str(TOOL),'--root='+str(p.parent),str(p)]
 if p in sources:cmd+=['-o',str(OBJ/(p.stem+'.olean'))]
 t=time.monotonic();r=subprocess.run(cmd,cwd=PROJECT,env=env,capture_output=True,text=True);log=r.stdout+r.stderr
 (EV/(p.stem+'.log')).write_text(log);runs.append(dict(stage=p.stem,exit_code=r.returncode,diagnostic_bytes=len(log.encode()),warnings=log.count('warning:'),command=cmd,seconds=round(time.monotonic()-t,3)))
 print(p.stem,r.returncode,len(log.encode()),flush=True)
 if r.returncode:print(log,flush=True);break
log=(EV/'AxiomAudit.log').read_text() if len(runs)==3 else ''
reported=re.findall(r"^'([^']+)' (?:depends on axioms:|does not depend on any axioms)",log,re.M)
blocks=re.findall(r"^'([^']+)' (depends on axioms:\s*\[[^\]]*\]|does not depend on any axioms)",log,re.M)
by_name={n:sorted(a.strip() for a in re.search(r'\[([^\]]*)\]',v)[1].split(',') if a.strip()) if '[' in v else [] for n,v in blocks}
axioms=sorted({a for aa in by_name.values() for a in aa});(EV/'axioms-by-declaration.json').write_text(json.dumps(by_name,indent=2)+'\n')
after=hashes();(EV/'hashes-after.json').write_text(json.dumps(after,indent=2)+'\n')
passed=len(runs)==3 and all(r['exit_code']==0 and r['warnings']==0 for r in runs) and all(r['diagnostic_bytes']==0 for r in runs[:2]) and reported==queries and all(by_name[n]==['Classical.choice','Quot.sound','propext'] for n in queries) and before==after and all(sha(WORK/n)==h for n,h in EXPECTED.items())
v=dict(pass_=passed,source_count=2,public_count=14,all_public_queries=queries,private_helper_count=3,axioms=axioms,axiom_set_counts=dict(collections.Counter(', '.join(a) if a else 'none' for a in by_name.values())),sources={str(p.relative_to(ROOT)):sha(p) for p in sources},runs=runs,actual_import_header_source_count=headercount,reused_old_object_count=len(cache),tracked_hash_count=len(before),hashes_unchanged=before==after,forbidden_tokens=forbidden,unresolved_imports=sorted(unresolved),missing_old_objects=missing,new_source_object_fallbacks=fallbacks,author_new_object_path_removed=True,old_research_object_modules=sorted(research_reuse),scope='Independent full frozen-source semantics plus empty-prefix whole2/all14 official4.35. Three private helpers read and kernel-checked in the complete sources. Actual recursive headers/config and selected old research/package/reference/canonical/toolchain objects hashed before/after. Thirteen explicitly inventoried old research objects reused, not rebuilt; no author round2 new-module fallback.',recorded_utc=datetime.datetime.now(datetime.timezone.utc).isoformat(),toolchain=subprocess.check_output([str(TOOL),'--version'],text=True).strip(),full_actual_outer_torus_and_rim_lift=True,coordinate_tori_require_adjoining_whole_paired_feet=True,framed_band_surgery_or_filled_pair_recognition_proved=False)
v['pass']=v.pop('pass_');(EV/'verification.json').write_text(json.dumps(v,indent=2)+'\n');print('FINAL',passed,headercount,len(cache),len(before),flush=True);raise SystemExit(0 if passed else 1)
