"""Fresh final-source author check of the actual half-disk weak Whitney move."""
from pathlib import Path
import datetime,hashlib,json,os,re,shutil,subprocess,time
WORK=Path(__file__).resolve().parent;ROOT=WORK.parents[1]
EV=WORK/'half-disk-weak-move-evidence';OBJ=EV/'objects';CACHE=EV/'cached-prerequisite-objects'
EV.mkdir(exist_ok=True);OBJ.mkdir(exist_ok=True);CACHE.mkdir(exist_ok=True)
assert not list(OBJ.iterdir()) and not list(CACHE.iterdir()),'Preserve evidence.'
p=WORK/'HalfDiskWeakWhitneyMove.lean';CONFIG=WORK/'half-disk-weak-move-environment.json'
sha=lambda p:hashlib.sha256(p.read_bytes()).hexdigest()
body=p.read_text();public=re.findall(r'^(theorem|lemma|def|abbrev|instance|structure)\s+([^\s({:]+)',body,re.M)
assert public==[('theorem','exists_halfDisk_weak_whitney_move')]
query='Poincare4D.WhitneyExit.exists_halfDisk_weak_whitney_move'
forbidden=re.findall(r'\b(?:sorry|admit|axiom|sorryAx|implemented_by|unsafe)\b',body);assert not forbidden
original=json.loads(CONFIG.read_text())['LEAN_PATH'].split(os.pathsep)
tracked={p,CONFIG,Path(__file__).resolve()};prereq={}
# Isolate normal sibling caches, copying only actual verified dependencies,
# so the newly compiled target module has no normal-object fallback.
for n in ['ActualBandExit','EuclideanDiskStartData','UpperArcExitParameter','LocalBoundaryLift','BandExitTangent','HalfDiskActualPosition','SingleDiskClearing','HalfDiskActualClearing']:
 source=WORK/(n+'.lean');obj=next((Path(b)/(n+'.olean') for b in original if (Path(b)/(n+'.olean')).is_file()),None)
 assert obj is not None,n
 copied=CACHE/(n+'.olean');shutil.copy2(obj,copied)
 assert sha(copied)==sha(obj)
 tracked.update([source,obj,copied]);prereq[n]=dict(source=str(source.relative_to(ROOT)),original_object=str(obj.relative_to(ROOT)),cached_object=str(copied.relative_to(ROOT)))
base=[b for b in original if Path(b).resolve()!=WORK]
base=[str(CACHE)]+base
transfer_source=ROOT/'research/whitney_boundary_consumer/ClearedBoundaryTransfer.lean'
transfer_object=next(Path(b)/'ClearedBoundaryTransfer.olean' for b in base if (Path(b)/'ClearedBoundaryTransfer.olean').is_file())
tracked.update([transfer_source,transfer_object])
fallbacks=[str(Path(b)/(p.stem+'.olean')) for b in base if (Path(b)/(p.stem+'.olean')).is_file()];assert not fallbacks
# The entire six-source filling result is a previously verified direct input.
filling_record=ROOT/'research/whitney_filling_position/whole-interior-bundle-evidence/verification.json'
filling=json.loads(filling_record.read_text());assert filling['pass']
assert all(sha(ROOT/rel)==h for rel,h in filling['sources'].items())
tracked.add(filling_record)
for rel in filling['sources']:
 source=ROOT/rel;tracked.add(source)
 n=source.stem;obj=next((Path(b)/(n+'.olean') for b in base if (Path(b)/(n+'.olean')).is_file()),None)
 assert obj is not None,n
 tracked.add(obj)
conf=EV/'environment.json';conf.write_text(json.dumps(dict(LEAN_PATH=os.pathsep.join([str(OBJ)]+base),cached_prerequisites=prereq,new_module_fallbacks=fallbacks,filling6_record=str(filling_record.relative_to(ROOT))),indent=2)+'\n')
audit=EV/'AxiomAudit.lean';audit.write_text('import HalfDiskWeakWhitneyMove\n#print axioms '+query+'\n');tracked.update([conf,audit])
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
passed=len(runs)==2 and all(r['exit_code']==0 and r['warnings']==0 for r in runs) and runs[0]['diagnostic_bytes']==0 and reported==[query] and set(axioms)<={'propext','Classical.choice','Quot.sound'} and before==after
v=dict(pass_=passed,source_count=1,public_count=1,all_public_queries=[query],public_inventory=public,axioms=axioms,sources={str(p.relative_to(ROOT)):sha(p)},runs=runs,scope_hash_count=len(before),hashes_unchanged=before==after,forbidden_tokens=forbidden,prerequisite_objects=prereq,new_module_fallbacks=fallbacks,scope='Author fresh entire actual weak-move producer/all1 official4.35. Explicit previously compiled sibling caches, verified clearing transfer and frozen six-source filling caches reused; source/object/config hashes recorded. Not a full recursive rebuild or independent author-source review.',recorded_utc=datetime.datetime.now(datetime.timezone.utc).isoformat(),toolchain=subprocess.check_output([str(tool),'--version'],text=True).strip())
v['pass']=v.pop('pass_');(EV/'verification.json').write_text(json.dumps(v,indent=2)+'\n')
if passed:(WORK/'HalfDiskWeakWhitneyMove-source-freeze.json').write_text(json.dumps(dict(status='final_author_pass_frozen',sources=v['sources'],public_count=1,all_public_queries=[query],evidence=str((EV/'verification.json').relative_to(ROOT))),indent=2)+'\n')
print('FINAL',passed,sha(p),flush=True);raise SystemExit(0 if passed else 1)
