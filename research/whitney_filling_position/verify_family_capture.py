"""Fresh author verification of raw finite-family capture; old geometry caches explicit."""
from pathlib import Path
import datetime,hashlib,json,os,re,subprocess,time
WORK=Path(__file__).resolve().parent;ROOT=WORK.parents[1]
EV=WORK/'family-preclearing-capture-evidence';OBJ=EV/'objects'
EV.mkdir(exist_ok=True);OBJ.mkdir(exist_ok=True)
assert not list(OBJ.iterdir()),'Preserve completed evidence.'
p=WORK/'FamilyPreClearingCapture.lean';CONFIG=WORK/'preclearing_peer_review/evidence/environment.json';PRIOR=WORK/'preclearing_peer_review/evidence/verification.json'
prior=json.loads(PRIOR.read_text());assert prior['pass']
sha=lambda p:hashlib.sha256(p.read_bytes()).hexdigest()
assert all(sha(ROOT/p)==h for p,h in prior['sources'].items())
ns='Poincare4D.WhitneyFillingPosition.'
primary=[ns+'PreClearingBandData',ns+'exists_family_preclearing_capture']
fields=['closedMap','a','χ','S','smoothχ','smoothS','movingClean','stationaryClean','cornerMinus','cornerPlus','target','formula','J','openJ','intervalJ','shared','fullFiber','diameterAvoid']
queries=primary+[ns+'PreClearingBandData.'+n for n in ['mk']+fields]
body=p.read_text();public=re.findall(r'^(theorem|lemma|def|abbrev|instance|structure)\s+([^\s({:]+)',body,re.M)
assert len(public)==2 and public==[('structure','PreClearingBandData'),('theorem','exists_family_preclearing_capture')]
forbidden=re.findall(r'\b(?:sorry|admit|axiom|sorryAx|implemented_by|unsafe)\b',body);assert not forbidden
base=json.loads(CONFIG.read_text())['LEAN_PATH'].split(os.pathsep)
assert str(WORK) not in base
fallbacks=[str(Path(b)/(p.stem+'.olean')) for b in base if (Path(b)/(p.stem+'.olean')).is_file()];assert not fallbacks
paths=[str(OBJ)]+base
conf=EV/'environment.json';conf.write_text(json.dumps(dict(LEAN_PATH=os.pathsep.join(paths),cached_preclearing_record=str(PRIOR.relative_to(ROOT)),fallbacks=fallbacks),indent=2)+'\n')
audit=EV/'AxiomAudit.lean';audit.write_text('import FamilyPreClearingCapture\n'+''.join('#print axioms '+q+'\n' for q in queries))
tracked={p,CONFIG,PRIOR,Path(__file__).resolve(),audit,conf}
for name in prior['before']:
 path=ROOT/name
 if path.suffix in ['.lean','.olean'] and path.is_file():tracked.add(path)
for module in ['PreClearingBoundaryCapture','HalfDiskSourceGeometry']:
 obj=next(Path(b)/(module+'.olean') for b in base if (Path(b)/(module+'.olean')).is_file());tracked.add(obj)
hashes=lambda:{str(q.relative_to(ROOT)):sha(q) for q in sorted(tracked)}
before=hashes();(EV/'source-hashes-before.json').write_text(json.dumps(before,indent=2)+'\n')
TOOL=ROOT/'toolchains/lean-4.35.0-darwin_aarch64/bin/lean'
env=os.environ.copy();env['LEAN_PATH']=os.pathsep.join(paths)
runs=[]
for source in [p,audit]:
 cmd=[str(TOOL),'--root='+str(source.parent),str(source)]
 if source==p:cmd+=['-o',str(OBJ/(p.stem+'.olean'))]
 start=time.monotonic();r=subprocess.run(cmd,cwd=ROOT/'stable435/formal',env=env,capture_output=True,text=True)
 log=r.stdout+r.stderr;(EV/(source.stem+'.log')).write_text(log)
 runs.append(dict(stage=source.stem,exit_code=r.returncode,diagnostic_bytes=len(log.encode()),warnings=log.count('warning:'),command=cmd,seconds=round(time.monotonic()-start,3)))
 print(source.stem,r.returncode,len(log.encode()),flush=True)
 if r.returncode:print(log,flush=True);break
log=(EV/'AxiomAudit.log').read_text() if len(runs)==2 else ''
reported=re.findall(r"^'([^']+)' (?:depends on axioms:|does not depend on any axioms)",log,re.M)
axioms=sorted({a.strip() for group in re.findall(r'depends on axioms:\s*\[([^\]]*)\]',log) for a in group.split(',') if a.strip()})
after=hashes();(EV/'source-hashes-after.json').write_text(json.dumps(after,indent=2)+'\n')
passed=len(runs)==2 and all(r['exit_code']==0 and r['warnings']==0 for r in runs) and runs[0]['diagnostic_bytes']==0 and reported==queries and set(axioms)<={'propext','Classical.choice','Quot.sound'} and before==after
v=dict(pass_=passed,source_count=1,public_declaration_count=2,primary_queries=primary,generated_structure_queries=queries[2:],total_axiom_query_count=len(queries),all_queries=queries,public_inventory=public,axioms=axioms,runs=runs,sources={str(p.relative_to(ROOT)):sha(p)},tracked_hash_count=len(before),hashes_unchanged=before==after,forbidden_tokens=forbidden,scope='Author fresh entire new source, both primary declarations plus constructor/all18 raw-field projections queried. Independently checked old preclearing source/object caches reused, explicit source/object/config hashes; no full recursive rebuild or independent author-source review claim.',recorded_utc=datetime.datetime.now(datetime.timezone.utc).isoformat(),toolchain=subprocess.check_output([str(TOOL),'--version'],text=True).strip())
v['pass']=v.pop('pass_');(EV/'verification.json').write_text(json.dumps(v,indent=2)+'\n')
if passed:(WORK/'FamilyPreClearingCapture-source-freeze.json').write_text(json.dumps(dict(status='final_author_pass_frozen',sources=v['sources'],public_count=2,primary_queries=primary,additional_generated_queries=queries[2:],evidence=str((EV/'verification.json').relative_to(ROOT))),indent=2)+'\n')
print('FINAL',passed,sha(p),flush=True)
raise SystemExit(0 if passed else 1)
