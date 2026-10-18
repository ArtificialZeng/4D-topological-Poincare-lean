"""Independent fresh-three / all-four proper both-end strong-deformation review."""
from pathlib import Path
import collections,datetime,hashlib,importlib.util,json,os,re,subprocess,sys,time
sys.dont_write_bytecode=True
PEER=Path(__file__).resolve().parent; ROOT=PEER.parents[2]
W=PEER.with_name('proper_bottom_deformation'); PROJECT=ROOT/'stable435/formal'
REFERENCE=ROOT/'stable435/differential-geometry'
TOOL=ROOT/'toolchains/lean-4.35.0-darwin_aarch64/bin/lean'
EV=PEER/'evidence'; OBJ=EV/'objects'
EV.mkdir(exist_ok=True);OBJ.mkdir(exist_ok=True)
assert not list(OBJ.iterdir()),'Preserve completed evidence; do not overwrite fresh objects.'
sha=lambda p:hashlib.sha256(p.read_bytes()).hexdigest()
EXPECTED={
'research/parallel_codex/proper_bottom_deformation/CollaredCapSlide.lean':'61fbeb01f50d4f42ec1f7db3db3b59ece29160614872eea58e31cf4986eac314',
'research/parallel_codex/proper_bottom_deformation/CappedBottomDeformation.lean':'8d1653f52b9adb24923ff9f277b7631799255cbb6626d5bb31d8b7ebb284abd0',
'research/parallel_codex/proper_bottom_deformation/ActualBothStrongDeformations.lean':'5fa1f871d2669b4d27ce468e0f9d963ccc8b87deb4e76ed2f965233eb188d526'}
sources=[ROOT/n for n in EXPECTED];targets={p.stem:p for p in sources}
AUTHOR=W/'evidence/verification.json';CONFIG=W/'evidence/environment.json';FREEZE=W/'source-freeze.json'
author=json.loads(AUTHOR.read_text());assert author['pass'] and author['source_count']==3 and author['public_count']==18
assert json.loads(FREEZE.read_text())==EXPECTED==author['sources']
assert all(sha(ROOT/n)==h for n,h in EXPECTED.items())
OLD=[PEER.with_name(n) for n in ['proper_recognition_peer_review','core_relative_peer_review',
'proper_equivalence_peer_review','capped_cobordism_boundary_peer_review','actual_proper_cobordism_peer_review','proper_top_deformation_peer_review']]
old_results={};prior={}
for p in OLD:
 v=json.loads((p/'evidence/verification.json').read_text());assert v['pass'];old_results[p.name]=v
 for n,h in v['sources'].items():
  name=Path(n).stem;obj=p/'evidence/objects'/(name+'.olean')
  run=next(r for r in v['runs'] if r['stage']==name)
  assert run['exit_code']==0 and run['command'][-1]==str(obj) and obj.is_file()
  assert sha(ROOT/n)==h
  prior[name]=dict(source=n,source_sha256=h,path=str(obj.relative_to(ROOT)),sha256=sha(obj),verification=str((p/'evidence/verification.json').relative_to(ROOT)))
conf=json.loads(CONFIG.read_text())
ordinary=[b for b in conf['LEAN_PATH'].split(os.pathsep) if '/research/' not in b]
base=[str(p/'evidence/objects') for p in reversed(OLD)]+ordinary
fallbacks=[dict(module=n,path=str(Path(b)/(n+'.olean'))) for b in base for n in targets if (Path(b)/(n+'.olean')).is_file()]
assert not fallbacks and all(str(W) not in b for b in base)
spec=importlib.util.spec_from_file_location('proper_bottom_deformation_peer_parser',ROOT/'research/build435stable/verify-current.py')
parser=importlib.util.module_from_spec(spec);spec.loader.exec_module(parser);clean=parser.without_comments
search=list(map(Path,conf['source_search_paths']));assert search[0]==W
assert not any('/round4' in str(p) or '/round5' in str(p) or '/round6' in str(p) for p in search)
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
author_cache=json.loads((W/'evidence/old-cache-reuse.json').read_text());cache={};missing=[];used_prior={}
for n,source in sorted(resolved.items()):
 if n in targets:continue
 rel=Path(*n.split('.')).with_suffix('.olean');obj=next((Path(b)/rel for b in base if (Path(b)/rel).is_file()),None)
 if obj is None:missing.append(n);continue
 d=dict(source=str(source.relative_to(ROOT)),source_sha256=sha(source),path=str(obj.relative_to(ROOT)),sha256=sha(obj))
 assert all(d[k]==author_cache[n][k] for k in ['source','source_sha256','path','sha256']),(n,d,author_cache[n])
 if d['path'].startswith('research/'):
  assert n in prior and all(d[k]==prior[n][k] for k in ['source','source_sha256','path','sha256'])
  d['independent_verification']=prior[n]['verification'];used_prior[n]=prior[n]
 cache[n]=d;seen.add(obj.resolve())
assert not missing and len(used_prior)==20
assert set(cache)==set(author_cache)
assert headers==author['actual_import_header_source_count']==6076
print('closure',headers,'headers',len(cache),'reused objects;',len(used_prior),'own independently reviewed research prerequisites',flush=True)
pattern=re.compile(r'^(?:@\[[^\n]*?\]\s*)*(?P<private>private\s+)?(?:(?:noncomputable|public|protected)\s+)*(?P<kind>theorem|lemma|def|abbrev|instance|structure|class|inductive)\s+(?P<name>[^\s({:=]+)',re.M)
public=[];private=[];inventory=[];forbidden=[]
for p in sources:
 body=clean(p.read_text());assert re.findall(r'^namespace\s+(\S+)',body,re.M)==['Poincare4D.ProperCobordism']
 pp=[];pv=[]
 for m in pattern.finditer(body):
  d=dict(kind=m['kind'],name='Poincare4D.ProperCobordism.'+m['name'],source=str(p.relative_to(ROOT)),line=body.count('\n',0,m.start())+1)
  (pv if m['private'] else pp).append(d)
 public+=pp;private+=pv;inventory.append(dict(source=str(p.relative_to(ROOT)),sha256=sha(p),imports=imports(p),public=pp,private=pv))
 forbidden += [dict(source=str(p.relative_to(ROOT)),token=m[0]) for m in re.finditer(r'\b(?:sorry|admit|axiom|sorryAx|unsafe|implemented_by)\b',body)]
queries=[d['name'] for d in public];assert len(queries)==len(set(queries))==18 and len(private)==1 and not forbidden
assert queries==author['all_public_queries']
audit=EV/'AxiomAudit.lean';audit.write_text('import ActualBothStrongDeformations\n'+''.join('#print axioms '+n+'\n' for n in queries))
environment=EV/'environment.json';environment.write_text(json.dumps(dict(LEAN_PATH=os.pathsep.join([str(OBJ)]+base),source_search_paths=list(map(str,search)),author_new_objects_excluded=True,new_source_object_fallbacks=fallbacks,cwd=str(PROJECT)),indent=2)+'\n')
inv=EV/'inventory.json';inv.write_text(json.dumps(inventory,indent=2)+'\n')
cachefile=EV/'cache-reuse.json';cachefile.write_text(json.dumps(cache,indent=2)+'\n')
headerfile=EV/'resolved-header-sources.json';headerfile.write_text(json.dumps({n:str(p.relative_to(ROOT)) for n,p in sorted(resolved.items())},indent=2)+'\n')
freezeinput=EV/'freeze-input.json';freezeinput.write_text(json.dumps(dict(new_sources=EXPECTED,reviewed_prerequisite_sources={d['source']:d['source_sha256'] for d in used_prior.values()},reviewed_prerequisite_objects=used_prior,author_verification=str(AUTHOR.relative_to(ROOT))),indent=2)+'\n')
packages=sorted(p for p in (PROJECT/'.lake/packages').iterdir() if p.is_dir() and not p.name.startswith('.'))
for p in [PROJECT,REFERENCE]+packages:
 for n in ['lakefile.toml','lakefile.lean','lake-manifest.json','lean-toolchain']:
  if (p/n).is_file():seen.add((p/n).resolve())
controls=[Path(__file__).resolve(),ROOT/'research/build435stable/verify-current.py',TOOL,AUTHOR,CONFIG,FREEZE,W/'HANDOFF.md',W/'PROGRESS.json',W/'verify.py',W/'evidence/hashes-before.json',W/'evidence/hashes-after.json',environment,inv,cachefile,headerfile,freezeinput,audit]
for p in OLD:controls += [p/'evidence/verification.json',p/'evidence/hashes-after.json',p/'REPORT.md']
for p in controls:seen.add(p.resolve())
hashes=lambda:{str(p.relative_to(ROOT)):sha(p) for p in sorted(seen)}
before=hashes();(EV/'hashes-before.json').write_text(json.dumps(before,indent=2)+'\n')
print('preflight fresh3/all18',len(before),'tracked hashes',flush=True)
env=os.environ.copy();env['LEAN_PATH']=json.loads(environment.read_text())['LEAN_PATH'];runs=[]
for p in sources+[audit]:
 cmd=[str(TOOL),'--root='+str(p.parent),str(p)]
 if p in sources:cmd+=['-o',str(OBJ/(p.stem+'.olean'))]
 t=time.monotonic();r=subprocess.run(cmd,cwd=PROJECT,env=env,capture_output=True,text=True);log=r.stdout+r.stderr
 (EV/(p.stem+'.log')).write_text(log)
 runs.append(dict(stage=p.stem,exit_code=r.returncode,diagnostic_bytes=len(log.encode()),warnings=log.count('warning:'),command=cmd,seconds=round(time.monotonic()-t,3)))
 print(p.stem,r.returncode,len(log.encode()),flush=True)
 if r.returncode:print(log,flush=True);break
log=(EV/'AxiomAudit.log').read_text() if len(runs)==4 else ''
reported=re.findall(r"^'([^']+)' (?:depends on axioms:|does not depend on any axioms)",log,re.M)
blocks=re.findall(r"^'([^']+)' (depends on axioms:\s*\[[^\]]*\]|does not depend on any axioms)",log,re.M)
by_name={n:sorted(a.strip() for a in re.search(r'\[([^\]]*)\]',s)[1].split(',') if a.strip()) if '[' in s else [] for n,s in blocks}
(EV/'axioms-by-declaration.json').write_text(json.dumps(by_name,indent=2)+'\n')
after=hashes();(EV/'hashes-after.json').write_text(json.dumps(after,indent=2)+'\n')
passed=(len(runs)==4 and all(r['exit_code']==0 and r['warnings']==0 for r in runs) and all(r['diagnostic_bytes']==0 for r in runs[:3]) and reported==queries and all(by_name[n]==['Classical.choice','Quot.sound','propext'] for n in queries) and before==after and all(sha(ROOT/n)==h for n,h in EXPECTED.items()))
v=dict(source_count=3,public_count=18,private_helper_count=1,all_public_queries=queries,sources=EXPECTED,runs=runs,axioms_by_declaration=by_name,actual_import_header_source_count=headers,implicit_Init_closure_included=True,reused_old_object_count=len(cache),independently_reviewed_research_prerequisites=20,tracked_hash_count=len(before),hashes_unchanged=before==after,forbidden_tokens=forbidden,unresolved_imports=sorted(unresolved),missing_reused_objects=missing,new_source_object_fallbacks=fallbacks,author_new_objects_excluded=True,source_semantics_reviewed=True,scope='Actual original h,p produce one cap and same literal W with both exact proper end retractions and two respective end-fixed proper HomotopyRel maps. Whole-cylinder properness established. No smoothing, product or full original theorem.',recorded_utc=datetime.datetime.now(datetime.timezone.utc).isoformat(),toolchain=subprocess.check_output([str(TOOL),'--version'],text=True).strip(),full_original_theorem_proved=False)
v['pass']=passed;(EV/'verification.json').write_text(json.dumps(v,indent=2)+'\n');print('FINAL',passed,headers,len(cache),len(before),flush=True)
raise SystemExit(0 if passed else 1)
