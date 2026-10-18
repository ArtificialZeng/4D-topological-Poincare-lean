"""Fresh author whole-source/public check of the actual Euclidean disk start data."""
from pathlib import Path
import datetime,hashlib,json,os,re,subprocess,time
WORK=Path(__file__).resolve().parent;ROOT=WORK.parents[1]
EV=WORK/'euclidean-start-evidence';OBJ=EV/'objects';EV.mkdir(exist_ok=True);OBJ.mkdir(exist_ok=True)
assert not list(OBJ.iterdir()),'Preserve completed evidence.'
p=WORK/'EuclideanDiskStartData.lean';CONFIG=WORK/'euclidean-start-environment.json'
sha=lambda p:hashlib.sha256(p.read_bytes()).hexdigest()
body=p.read_text();public=re.findall(r'^(theorem|lemma|def|abbrev|instance|structure)\s+([^\s({:]+)',body,re.M)
expected=['tangentPlane_eq_range','disjoint_tangent_of_difference_injective','exists_euclidean_start_data']
assert [n for _,n in public]==expected
queries=['Poincare4D.WhitneyExit.'+n for n in expected]
forbidden=re.findall(r'\b(?:sorry|admit|axiom|sorryAx|implemented_by|unsafe)\b',body);assert not forbidden
base=[b for b in json.loads(CONFIG.read_text())['LEAN_PATH'].split(os.pathsep) if Path(b).resolve()!=WORK]
fallbacks=[str(Path(b)/(p.stem+'.olean')) for b in base if (Path(b)/(p.stem+'.olean')).is_file()];assert not fallbacks
conf=EV/'environment.json';conf.write_text(json.dumps(dict(LEAN_PATH=os.pathsep.join([str(OBJ)]+base),new_module_fallbacks=fallbacks),indent=2)+'\n')
audit=EV/'AxiomAudit.lean';audit.write_text('import EuclideanDiskStartData\n'+''.join('#print axioms '+q+'\n' for q in queries))
tracked={p,CONFIG,conf,audit,Path(__file__).resolve(),WORK/'EuclideanDiskStartData-delta.json'};prereq={}
sources={'ActualEndpointClearing':ROOT/'research/core_reembedding/ActualEndpointClearing.lean','WhitneyGeneralPosition':ROOT/'research/core_reembedding/WhitneyGeneralPosition.lean','EndpointTangentRange':ROOT/'research/ordinary_endpoint_source/EndpointTangentRange.lean'}
for n,source in sources.items():
 obj=next((Path(b)/(n+'.olean') for b in base if (Path(b)/(n+'.olean')).is_file()),None);assert obj is not None,n
 tracked.update([source,obj]);prereq[n]=str(obj.relative_to(ROOT))
hashes=lambda:{str(q.relative_to(ROOT)):sha(q) for q in sorted(tracked)}
before=hashes();(EV/'source-hashes-before.json').write_text(json.dumps(before,indent=2)+'\n')
tool=ROOT/'toolchains/lean-4.35.0-darwin_aarch64/bin/lean';env=os.environ.copy();env['LEAN_PATH']=json.loads(conf.read_text())['LEAN_PATH'];runs=[]
for source in [p,audit]:
 cmd=[str(tool),'--root='+str(source.parent),str(source)]
 if source==p:cmd+=['-o',str(OBJ/(p.stem+'.olean'))]
 t=time.monotonic();r=subprocess.run(cmd,cwd=ROOT/'stable435/formal',env=env,capture_output=True,text=True);log=r.stdout+r.stderr
 (EV/(source.stem+'.log')).write_text(log);runs.append(dict(stage=source.stem,exit_code=r.returncode,diagnostic_bytes=len(log.encode()),warnings=log.count('warning:'),command=cmd,seconds=round(time.monotonic()-t,3)))
 print(source.stem,r.returncode,len(log.encode()),flush=True)
 if r.returncode:print(log,flush=True);break
log=(EV/'AxiomAudit.log').read_text() if len(runs)==2 else ''
reported=re.findall(r"^'([^']+)' (?:depends on axioms:|does not depend on any axioms)",log,re.M)
axioms=sorted({a.strip() for g in re.findall(r'depends on axioms:\s*\[([^\]]*)\]',log) for a in g.split(',') if a.strip()})
after=hashes();(EV/'source-hashes-after.json').write_text(json.dumps(after,indent=2)+'\n')
passed=len(runs)==2 and all(r['exit_code']==0 and r['warnings']==0 for r in runs) and runs[0]['diagnostic_bytes']==0 and reported==queries and set(axioms)<={'propext','Classical.choice','Quot.sound'} and before==after
v=dict(pass_=passed,source_count=1,public_count=3,all_public_queries=queries,public_inventory=public,private_helper_count=0,axioms=axioms,sources={str(p.relative_to(ROOT)):sha(p)},runs=runs,scope_hash_count=len(before),hashes_unchanged=before==after,forbidden_tokens=forbidden,prerequisite_objects=prereq,new_module_fallbacks=fallbacks,scope='Final-source author/compatibility check after minimal two-line coercion repair to root-written new source. Fresh whole1/all3 official4.35. Cached existing endpoint/general-position prerequisites explicitly recorded; immediate source/object/config hashes, not recursive rebuild or fully independent certification of an unmodified author source.',recorded_utc=datetime.datetime.now(datetime.timezone.utc).isoformat(),toolchain=subprocess.check_output([str(tool),'--version'],text=True).strip())
v['pass']=v.pop('pass_');(EV/'verification.json').write_text(json.dumps(v,indent=2)+'\n')
if passed:(WORK/'EuclideanDiskStartData-source-freeze.json').write_text(json.dumps(dict(status='final_author_pass_frozen',sources=v['sources'],public_count=3,all_public_queries=queries,evidence=str((EV/'verification.json').relative_to(ROOT))),indent=2)+'\n')
print('FINAL',passed,sha(p),flush=True);raise SystemExit(0 if passed else 1)
