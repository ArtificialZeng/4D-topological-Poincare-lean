"""Author fresh two-source/all-public stable-capture check, explicit cached prerequisites."""
from pathlib import Path
import datetime,hashlib,json,os,re,subprocess,time
WORK=Path(__file__).resolve().parent;ROOT=WORK.parents[1]
EV=WORK/'stable-interior-capture-evidence';OBJ=EV/'objects'
EV.mkdir(exist_ok=True);OBJ.mkdir(exist_ok=True)
assert not list(OBJ.iterdir()),'Preserve completed evidence.'
CONFIG=WORK/'preclearing_peer_review/evidence/environment.json'
PRIOR=WORK/'preclearing_peer_review/evidence/verification.json'
prior=json.loads(PRIOR.read_text());assert prior['pass']
modules=['StableInteriorCapture','PreClearingStableCapture']
sources=[WORK/(n+'.lean') for n in modules]
queries=['Poincare4D.CoreReembedding.StableInteriorCapture.exists_stable_interior_capture','Poincare4D.WhitneyFillingPosition.exists_preclearing_stable_capture']
sha=lambda p:hashlib.sha256(p.read_bytes()).hexdigest()
assert sha(sources[0])=='1ebdf439ab31b4b8f43c446931a5dcc53e76829dd8683ecf9456b6ce021bff90'
assert all(sha(ROOT/p)==h for p,h in prior['sources'].items())
public=[];forbidden=[]
for p in sources:
 body=p.read_text();found=re.findall(r'^(?:theorem|lemma|def|abbrev|instance)\s+([^\s({:]+)',body,re.M)
 assert len(found)==1,(p,found)
 public.append(dict(source=str(p.relative_to(ROOT)),name=found[0],public_count=1))
 forbidden+=re.findall(r'\b(?:sorry|admit|axiom|sorryAx|implemented_by|unsafe)\b',body)
assert not forbidden
base=[p for p in json.loads(CONFIG.read_text())['LEAN_PATH'].split(os.pathsep) if Path(p).resolve()!=WORK]
fallbacks=[str(Path(p)/(n+'.olean')) for p in base for n in modules if (Path(p)/(n+'.olean')).is_file()]
assert not fallbacks,fallbacks
full=[str(OBJ)]+base
strict=[str(OBJ)]+[p for p in base if '/.lake/packages/' in p or '/toolchains/' in p]
configs=EV/'environment.json';configs.write_text(json.dumps(dict(LEAN_PATH=os.pathsep.join(full),strict_mathlib_only_LEAN_PATH=os.pathsep.join(strict),fresh_modules=modules,cached_preclearing_record=str(PRIOR.relative_to(ROOT)),fallbacks=fallbacks),indent=2)+'\n')
audit=EV/'AxiomAudit.lean';audit.write_text('import PreClearingStableCapture\n'+''.join('#print axioms '+q+'\n' for q in queries))
tracked=set(sources+[CONFIG,PRIOR,Path(__file__).resolve(),configs,audit])
tracked.update(ROOT/p for p in prior['sources'])
# Explicit cached imported preclearing objects and its previously tracked prerequisites.
for p in prior['before']:
 path=ROOT/p
 if path.suffix in ['.olean','.lean'] and path.is_file():tracked.add(path)
for module in ['PreClearingBoundaryCapture','HalfDiskSourceGeometry']:
 rel=Path(module+'.olean');p=next(Path(b)/rel for b in base if (Path(b)/rel).is_file());tracked.add(p)
hashes=lambda:{str(p.relative_to(ROOT)):sha(p) for p in sorted(tracked)}
before=hashes();(EV/'source-hashes-before.json').write_text(json.dumps(before,indent=2)+'\n')
TOOL=ROOT/'toolchains/lean-4.35.0-darwin_aarch64/bin/lean'
runs=[]
for p in sources+[audit]:
 env=os.environ.copy();env['LEAN_PATH']=os.pathsep.join(strict if p==sources[0] else full)
 cmd=[str(TOOL),'--root='+str(p.parent),str(p)]
 if p in sources:cmd+=['-o',str(OBJ/(p.stem+'.olean'))]
 start=time.monotonic();r=subprocess.run(cmd,cwd=ROOT/'stable435/formal',env=env,capture_output=True,text=True)
 log=r.stdout+r.stderr;(EV/(p.stem+'.log')).write_text(log)
 runs.append(dict(stage=p.stem,exit_code=r.returncode,diagnostic_bytes=len(log.encode()),warnings=log.count('warning:'),command=cmd,seconds=round(time.monotonic()-start,3)))
 print(p.stem,r.returncode,len(log.encode()),flush=True)
 if r.returncode:print(log,flush=True);break
log=(EV/'AxiomAudit.log').read_text() if len(runs)==3 else ''
reported=re.findall(r"^'([^']+)' (?:depends on axioms:|does not depend on any axioms)",log,re.M)
axioms=sorted({a.strip() for group in re.findall(r'depends on axioms:\s*\[([^\]]*)\]',log) for a in group.split(',') if a.strip()})
after=hashes();(EV/'source-hashes-after.json').write_text(json.dumps(after,indent=2)+'\n')
passed=len(runs)==3 and all(r['exit_code']==0 and r['warnings']==0 for r in runs) and all(r['diagnostic_bytes']==0 for r in runs[:-1]) and reported==queries and set(axioms)<={'propext','Classical.choice','Quot.sound'} and before==after
v=dict(pass_=passed,source_count=2,public_count=2,all_public_queries=queries,public_inventory=public,axioms=axioms,runs=runs,sources={str(p.relative_to(ROOT)):sha(p) for p in sources},tracked_hash_count=len(before),hashes_unchanged=before==after,forbidden_tokens=forbidden,scope='Author two-source fresh rebuild and all2 public. Generic StableInteriorCapture strictly Mathlib-only; actual consumer uses independently checked preclearing cache. Explicit source/object/config hashes, no full recursive-closure rebuild and no independent review claim.',recorded_utc=datetime.datetime.now(datetime.timezone.utc).isoformat(),toolchain=subprocess.check_output([str(TOOL),'--version'],text=True).strip())
v['pass']=v.pop('pass_');(EV/'verification.json').write_text(json.dumps(v,indent=2)+'\n')
if passed:
 for p in sources:
  (WORK/(p.stem+'-source-freeze.json')).write_text(json.dumps(dict(status='final_author_pass_frozen',sources={str(p.relative_to(ROOT)):sha(p)},public_count=1,evidence=str((EV/'verification.json').relative_to(ROOT))),indent=2)+'\n')
print('FINAL',passed,v['sources'],flush=True)
raise SystemExit(0 if passed else 1)
