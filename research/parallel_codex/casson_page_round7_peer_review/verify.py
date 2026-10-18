"""Independent A7 fresh source/public gate with A6 peer + old39/exact12 caches."""
from pathlib import Path
import datetime, hashlib, importlib.util, json, os, re, subprocess, sys, time
sys.dont_write_bytecode = True
PEER=Path(__file__).resolve().parent; ROOT=PEER.parents[2]
W=PEER.parent/'casson_relative/round7'; A6=PEER.parent/'casson_relative/round6'
A6P=PEER.parent/'casson_cap_round6_peer_review'; OLD=PEER.parent/'older_compression_peer_review'
EV=PEER/'evidence'; OBJ=EV/'objects'; EV.mkdir(exist_ok=True); OBJ.mkdir(exist_ok=True)
assert not list(OBJ.iterdir()), 'Preserve previous independent objects.'
TOOL=ROOT/'toolchains/lean-4.35.0-darwin_aarch64/bin/lean'
names=['ActualUncutBoundary','PageChartFromCoordinates','FiniteOuterDiskRead',
       'OuterBoundaryHalfPlane','OutsideInteriorCharts','LocalInteriorCharts','OuterRimCharts']
sources=[W/(n+'.lean') for n in names]
def sha(p):
 h=hashlib.sha256()
 with p.open('rb') as f:
  for b in iter(lambda:f.read(1048576),b''):h.update(b)
 return h.hexdigest()
def rel(p):return str(p.relative_to(ROOT))
def save(n,v):(EV/n).write_text(json.dumps(v,indent=2,ensure_ascii=False)+'\n')
def status(stage,**k):
 save('status.json',dict(stage=stage,utc=datetime.datetime.now(datetime.timezone.utc).isoformat(),**k))
 print(stage,k,flush=True)
freeze=json.loads((W/'FREEZE.json').read_text())['sha256']
assert all(sha(W/p)==h for p,h in freeze.items()), 'Static author freeze changed.'
expected={rel(p):freeze[p.name] for p in sources}
assert all(sha(p)==expected[rel(p)] for p in sources)
av=json.loads((W/'final_evidence/verification.json').read_text())
assert av['pass'] and av['axiom_queries']==70
a6v=json.loads((A6P/'evidence/verification.json').read_text()); assert a6v['pass'] and a6v['source_count']==4
oldv=json.loads((OLD/'evidence/verification.json').read_text())
oldf=json.loads((OLD/'evidence/freeze-input.json').read_text())
assert oldv['pass'] and json.loads((OLD/'review-summary.json').read_text())['review_pass']
old39=oldv['sources']; old12=oldf['older_research_prerequisites']; assert len(old39)==39 and len(old12)==12
assert all(sha(ROOT/p)==h for p,h in old39.items())
assert all(sha(ROOT/p)==h for p,h in a6v['sources'].items())
c=json.loads((W/'environment.json').read_text())
ordinary=[p for p in c['LEAN_PATH'].split(os.pathsep) if '/research/' not in p]
base=[str(A6P/'evidence/objects'),str(OLD/'evidence/objects'),str(OLD/'evidence/prerequisite-objects')]+ordinary
assert not [(p,n) for p in base for n in names if (Path(p)/(n+'.olean')).exists()]
env=os.environ.copy(); env.pop('LEAN_SYSROOT',None); env['LEAN_PATH']=os.pathsep.join([str(OBJ)]+base)
search=[W,A6]+list(map(Path,c['source_search_paths']))
sp=importlib.util.spec_from_file_location('read_only_A7_parser',ROOT/'research/build435stable/verify-current.py')
parser=importlib.util.module_from_spec(sp);sp.loader.exec_module(parser);clean=parser.without_comments
def imports(p):
 out=[]; prelude=False
 for raw in clean(p.read_text()).splitlines():
  l=raw.strip()
  if not l or l=='module':continue
  if l=='prelude':prelude=True;continue
  m=re.fullmatch(r'(?:(?:public|private|meta)\s+)*import\s+(?:all\s+)?([\w.\s]+)',l)
  if not m:break
  out.extend(m[1].split())
 if not prelude and 'Init' not in out:out.insert(0,'Init')
 return out
resolved={};seen=set()
def resolve(n):
 if n in resolved:return
 path=Path(*n.split('.')).with_suffix('.lean')
 p=next((d/path for d in search if (d/path).is_file()),None)
 assert p is not None,('Unresolved real header',n)
 resolved[n]=p.resolve();seen.add(p.resolve())
 for dep in imports(p):resolve(dep)
status('resolving-real-headers-including-Init')
for p in sources:resolve(p.stem)
assert 'Init' in resolved
cache={};oldhash={};research={};legacy={};a6={}
for n,p in sorted(resolved.items()):
 if n in names:continue
 op=Path(*n.split('.')).with_suffix('.olean')
 selected=next((Path(b)/op for b in base if (Path(b)/op).is_file()),None)
 assert selected is not None,('Missing cached object',n)
 target=selected.resolve()
 d=dict(source=rel(p),source_sha256=sha(p),selected_path=rel(selected),object=rel(target),sha256=sha(target))
 if d['source'] in a6v['sources']:
  assert selected.parent==A6P/'evidence/objects' and d['source_sha256']==a6v['sources'][d['source']]
  stage=next(r for r in a6v['runs'] if r['stage']==n)
  assert stage['exit_code']==stage['warnings']==stage['diagnostic_bytes']==0
  assert Path(stage['command'][stage['command'].index('-o')+1]).resolve()==target
  d['status']='Actual A6 independent peer object replacing all four A6 author objects';a6[n]=d
 elif d['source'] in old39:
  assert selected.parent==OLD/'evidence/objects' and d['source_sha256']==old39[d['source']]
  stage=next(r for r in oldv['runs'] if r['stage']==n)
  assert stage['exit_code']==0 and Path(stage['command'][-1]).resolve()==target
  d['status']='Accepted independent old39 object';research[n]=d
 elif target.is_relative_to(ROOT/'research'):
  assert n in old12,('Research cache outside exact whitelist',n,target)
  prev=old12[n]
  assert d['source']==prev['source'] and d['source_sha256']==prev['source_sha256']
  assert sha(selected)==prev['sha256'] and selected.resolve()==(ROOT/prev['selected_alias']).resolve()
  d['status']='Exact old12 whitelist alias, inherited accepted provenance; not reviewed anew';legacy[n]=d
 else:d['status']='Unchanged canonical/reference/package/toolchain cache, not rebuilt'
 artifacts=sorted(set([target]+list(target.parent.glob(target.name+'.*'))+list(target.parent.glob(target.stem+'.ir*'))))
 d['artifacts']=[]
 for artifact in artifacts:
  h=sha(artifact);oldhash[rel(artifact)]=h;d['artifacts'].append(dict(path=rel(artifact),sha256=h))
 cache[n]=d
assert len(research)==39 and len(legacy)==12 and len(a6)==4
save('cache-provenance.json',cache)
save('research-provenance.json',dict(old39=research,exact12=legacy,A6_independent_replacements=a6))
save('resolved-real-headers.json',{n:rel(p) for n,p in resolved.items()})
save('selected-cache-sidecars-before.json',oldhash)
pattern=re.compile(r'^(?:@\[[^\n]*?\]\s*)*(?P<private>private\s+)?(?:(?:noncomputable|public|protected)\s+)*(?P<kind>theorem|lemma|def|abbrev|instance|structure|class|inductive)\s+(?P<name>[^\s({:=]+)')
public=[];private=[];inventory={}
for p in sources:
 stack=[];ds=[];body=clean(p.read_text())
 assert not re.findall(r'\b(?:sorry|admit|axiom|sorryAx|unsafe|implemented_by)\b',body)
 for ln,raw in enumerate(body.splitlines(),1):
  line=raw.strip()
  if m:=re.match(r'^namespace\s+(\S+)',line):stack.append(('ns',m[1]));continue
  if re.match(r'^(?:(?:noncomputable|public)\s+)?section(?:\s|$)',line):stack.append(('section',''));continue
  if re.match(r'^end(?:\s|$)',line):
   if stack:stack.pop()
   continue
  if not (m:=pattern.match(line)):continue
  n=m['name'];n=n[len('_root_.'):] if n.startswith('_root_.') else '.'.join([x for k,x in stack if k=='ns']+[n])
  d=dict(kind=m['kind'],name=n,private=bool(m['private']),line=ln);ds.append(d)
  (private if d['private'] else public).append(n)
 inventory[rel(p)]=ds
assert len(public)==len(set(public))==70
save('declarations.json',inventory)
expected_generated=['Homeomorph.addRight.congr_simp']
audit=EV/'AxiomAudit.lean';audit.write_text('import OuterRimCharts\nimport OutsideInteriorCharts\nimport LocalInteriorCharts\n\n'+''.join('#print axioms '+n+'\n' for n in public+expected_generated))
config=EV/'environment.json';config.write_text(json.dumps(dict(LEAN_PATH=env['LEAN_PATH'],source_search_paths=list(map(str,search)),A6_author_objects_replaced=True,old39_independent_cache=True,exact12_whitelist=True,new_author_objects_excluded=True),indent=2)+'\n')
controls=[Path(__file__),ROOT/'research/build435stable/verify-current.py',TOOL,W/'FREEZE.json',W/'environment.json',W/'verify.py',W/'final_evidence/verification.json',OLD/'review-summary.json',OLD/'semantic-read.json',OLD/'evidence/verification.json',OLD/'evidence/freeze-input.json',OLD/'evidence/hashes-after.json',A6P/'evidence/verification.json',A6P/'evidence/hashes-after.json',audit,config]
controls += [W/p for p in freeze]
packages=[p for p in (ROOT/'stable435/formal/.lake/packages').iterdir() if p.is_dir() and not p.name.startswith('.')]
for directory in [ROOT/'stable435/formal',ROOT/'stable435/differential-geometry']+packages:
 for n in ['lakefile.toml','lakefile.lean','lake-manifest.json','lean-toolchain']:
  if (directory/n).is_file():controls.append(directory/n)
seen.update(p.resolve() for p in controls)
def hashes():return {rel(p):sha(p) for p in sorted(seen)}
before=hashes();save('source-config-before.json',before)
status('fresh-compilation',sources=7,public=70,private=len(private),headers=len(resolved),cache_artifacts=len(oldhash))
runs=[]
def run(label,p,output=None):
 cmd=[str(TOOL),'--root='+str(p.parent),str(p)]
 if output is not None:cmd+=['-o',str(output)]
 start=time.monotonic();r=subprocess.run(cmd,cwd=ROOT/'stable435/formal',env=env,capture_output=True,text=True)
 log=r.stdout+r.stderr;(EV/(label+'.log')).write_text(log)
 rec=dict(stage=label,exit_code=r.returncode,diagnostic_bytes=len(log.encode()),warnings=log.count('warning:'),command=cmd,seconds=round(time.monotonic()-start,3));runs.append(rec);save('runs.json',runs)
 print(label,r.returncode,len(log.encode()),flush=True)
 if r.returncode:print(log,flush=True);status('FAILED',module=label);raise SystemExit(r.returncode)
 return log
for i,p in enumerate(sources):
 run(p.stem,p,OBJ/(p.stem+'.olean'));status('fresh-compilation',complete=i+1,total=7,latest=p.stem)
probe=EV/'DeclarationInventory.lean'
probe.write_text('import OuterRimCharts\nimport OutsideInteriorCharts\nimport LocalInteriorCharts\n\nopen Lean Elab Command in\nrun_cmd do\n  let env ← getEnv\n  let targets : Array Name := #['+', '.join('`'+n for n in names)+']\n  for (n, _) in env.constants.toList do\n    if let some idx := env.getModuleIdxFor? n then\n      let m := env.header.moduleNames[idx.toNat]!\n      if targets.contains m then\n        liftIO <| IO.println s!"DECL\\t{m}\\t{n}\\t{n.isInternalDetail}\\t{isPrivateName n}"\n')
decllog=run('DeclarationInventory',probe);compiled=[];actual=[]
for line in decllog.splitlines():
 if not line.startswith('DECL\t'):continue
 _,mod,n,internal,priv=line.split('\t');d=dict(module=mod,name=n,internal_detail=internal=='true',private=priv=='true');compiled.append(d)
 if not d['private'] and not d['internal_detail']:actual.append(n)
save('compiled-declarations.json',compiled)
extra=sorted(set(actual)-set(public));missing=sorted(set(public)-set(actual));assert not missing
save('generated-public-census.json',dict(extra_generated_semantic_public=extra,missing_public=missing,source_scanned=public,compiled_semantic_public=sorted(actual)))
queries=public+extra
audit.write_text('import OuterRimCharts\nimport OutsideInteriorCharts\nimport LocalInteriorCharts\n\n'+''.join('#print axioms '+n+'\n' for n in queries))
# This generated congruence theorem was discovered by the preserved first
# inventory attempt; retain its query in the frozen audit from the beginning.
assert extra==expected_generated,('Unexpected generated semantic inventory',extra)
axlog=run('AxiomAudit',audit)
reported=re.findall(r"^'([^']+)' (?:depends on axioms:|does not depend on any axioms)",axlog,re.M)
axioms=sorted({x.strip() for a in re.findall(r'depends on axioms:\s*\[([^\]]*)\]',axlog) for x in a.split(',') if x.strip()})
status('rechecking-all-source-config-cache-sidecar-hashes')
after=hashes();save('source-config-after.json',after)
oldafter={p:sha(ROOT/p) for p in oldhash};save('selected-cache-sidecars-after.json',oldafter)
save('fresh-object-hashes.json',{rel(p):sha(p) for p in sorted(OBJ.rglob('*')) if p.is_file()})
unchanged=before==after and oldhash==oldafter
passed=(len(runs)==9 and all(r['exit_code']==r['warnings']==0 for r in runs) and all(r['diagnostic_bytes']==0 for r in runs[:7]) and reported==queries and set(axioms)<={'propext','Classical.choice','Quot.sound'} and unchanged and all(sha(W/p)==h for p,h in freeze.items()))
v=dict(pass_=passed,source_count=7,source_scanned_public_count=len(public),public_count=len(queries),private_helper_count=len(private),all_public_queries=queries,sources=expected,runs=runs,axioms=axioms,actual_header_source_count=len(resolved),implicit_Init_included=True,selected_old_modules=len(cache),selected_old_artifact_count=len(oldhash),old39_independent_objects=len(research),exact12_prerequisites=len(legacy),A6_independent_replacements=len(a6),generated_semantic_public=extra,header_config_hash_count=len(before),all_distinct_tracked_hash_count=len(set(before)|set(oldhash)),hashes_unchanged=unchanged,author_static_freeze_unchanged=all(sha(W/p)==h for p,h in freeze.items()),author_new_objects_excluded=True,unresolved_imports=[],missing_objects=[],forbidden_tokens=[],source_patches=[],toolchain=subprocess.check_output([str(TOOL),'--version'],text=True).strip(),scope='Independent complete7/all70 source declarations plus one generated public congruence theorem, with full semantic/private-helper review; fresh only own7, old39/whitelist12/A6peer and other cached bodies reused with actual header and loader sidecar hashes.',full_original_theorem_proved=False,utc=datetime.datetime.now(datetime.timezone.utc).isoformat())
v['pass']=v.pop('pass_');save('verification.json',v);status('PASS' if passed else 'FAIL',sources=7,public=len(queries),hashes_unchanged=unchanged)
raise SystemExit(0 if passed else 1)
