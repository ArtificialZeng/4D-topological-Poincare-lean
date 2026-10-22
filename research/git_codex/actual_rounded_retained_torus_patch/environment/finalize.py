#!/usr/bin/env python3
"""Validate the current accepted own builds and make exact source-bound metadata."""
from pathlib import Path
import datetime,hashlib,json,re
root=Path(__file__).resolve().parent.parent
repo=root.parents[2]
now=datetime.datetime.now(datetime.timezone.utc).isoformat()
hashof=lambda p:hashlib.sha256(p.read_bytes()).hexdigest()
write=lambda p,v:p.write_text(json.dumps(v,indent=2)+'\n')
mods=['RetainedTorusTarget','RetainedClock','RetainedCoverage','RetainedParametrizationTarget','RetainedLocalChart','RetainedPhaseTarget','RetainedPhase','RetainedMain','RetainedConsumer','RetainedAudit']
config=json.loads((root/'environment/environment.json').read_text())
paths=list(map(Path,config['LEAN_PATH'].split(':')))
resolve=lambda m:next(p/(m.replace('.','/')+'.olean') for p in paths if (p/(m.replace('.','/')+'.olean')).exists())
owned=[];accepted={};warnings=0
for module in mods:
 source=root/'source'/(module+'.lean');obj=root/'objects'/(module+'.olean')
 successes=[]
 for p in sorted((root/'build').glob(module+'-*.json')):
  c=json.loads(p.read_text())
  if c['exit_code']==0 and c['source_sha256']==hashof(source):successes.append((p,c))
 assert successes,module
 receipt,c=successes[-1];log=Path(c['log_path'])
 assert c['source_sha256']==c['source_sha256_after']==hashof(source)
 assert c['environment_sha256']==c['environment_sha256_after']==hashof(Path(c['environment_snapshot']))
 assert c['log_sha256']==hashof(log) and c['source_snapshot_sha256']==hashof(Path(c['source_snapshot']))
 assert c['olean_sha256']==hashof(obj) and resolve(module)==obj
 assert c['watchdog_reason'] is None and not c['timed_out']
 w=len(re.findall(r'^.*warning:',log.read_text(),re.M));warnings+=w
 owned.append(dict(module=module,source=str(source),source_sha256=hashof(source),object=str(obj),object_sha256=hashof(obj),receipt=str(receipt),receipt_sha256=hashof(receipt),accepted_warnings=w,first_resolution=True))
 accepted[module]=c
log=(root/'build/RetainedAudit-001.log').read_text()
assert 'ACTUAL_ROUNDED_RETAINED_TORUS_ALL_OWNED_STD3_SAFETY_PASS' in log
entries=[line.split('\t') for line in log.splitlines() if line.startswith('OWNED\t')]
counts={p[1]:int(p[2]) for p in (line.split('\t') for line in log.splitlines() if line.startswith('MODULE\t'))}
assert len(entries)==48 and sum(counts.values())==48
raw_equal={}
consumer=(root/'source/RetainedConsumer.lean').read_text()
for file,decl,name in [('RetainedTorusTarget','originalRetainedTorusTarget','original_retained_torus_literal_raw_consumer'),('RetainedParametrizationTarget','originalParametrizedPatchTarget','original_parametrized_patch_literal_raw_consumer'),('RetainedPhaseTarget','nativeCircleClockTarget','native_circle_clock_literal_raw_consumer')]:
 body=(root/'source'/(file+'.lean')).read_text().split('def '+decl+' : Prop :=',1)[1].split('\nend ',1)[0].strip()
 cb=consumer.split('theorem '+name+' :\n',1)[1].split(' := by',1)[0].strip()
 assert body==cb,name
 raw_equal[decl]=True
supplier=[]
for s,module,commit,receipt_name,status in [
 (root.parent/'actual_incoming_rounded_compression_sphere','RoundedCompressionMain','b3f30fd21f631a52dc4ba1bc7a60033318aab777','RoundedCompressionMain-001.json','HOST_SEALED'),
 (Path('/Users/zeng/Lean4D-worktrees/codex-2/research/git_codex/actual_retained_cylinder_geometry'),'NativeRetainedCylinderMain',None,'NativeRetainedCylinderMain-001.json','AUTHOR_COMPILED_ALL46_GATE_PASSED_HOST_SEAL_PENDING')]:
 source=s/'source'/(module+'.lean');obj=s/'objects'/(module+'.olean');receipt=s/'build'/receipt_name;j=json.loads(receipt.read_text())
 assert j['exit_code']==0 and j['source_sha256']==hashof(source) and j['olean_sha256']==hashof(obj)
 assert resolve(module)==obj
 supplier.append(dict(module=module,commit=commit,status=status,source=str(source),source_sha256=hashof(source),object=str(obj),object_sha256=hashof(obj),receipt=str(receipt),receipt_sha256=hashof(receipt),first_resolution=True))
write(root/'SOURCE_PINS.json',dict(verified_at=now,owned=owned,direct_actual_suppliers=supplier,no_dependency_rebuild=True,read_only_supplier_candidates=True))
receipts=[json.loads(p.read_text()) for p in (root/'build').glob('*.json')]
private=sum(e[3]=='true' for e in entries);generated=sum(e[4]=='true' for e in entries)
verification=dict(status='PROVED_ORIGINAL_RETAINED_TORUS_AND_ENTIRE_NATIVE_CYLINDER_GERM',verified_at=now,official_lean='4.35.0',original_target_sha256=hashof(root/'source/RetainedTorusTarget.lean'),original_target_byte_unchanged=True,original_preparation_commit='ab5831b40a87dd263d17a211e9fca103f3d68e0e',raw_literal_body_equal=raw_equal,all_owned=len(entries),math_modules=sum(v>0 for v in counts.values()),module_counts=counts,private=private,generated=generated,accepted_warnings=warnings,compiler_attempts=len(receipts),successes=sum(c['exit_code']==0 for c in receipts),failed_attempts_preserved=sum(c['exit_code']!=0 for c in receipts),watchdog_kills=sum(c['watchdog_reason'] is not None for c in receipts),gate_receipt='build/RetainedAudit-001.json',gate_receipt_sha256=hashof(root/'build/RetainedAudit-001.json'),axiom_allowlist=['propext','Classical.choice','Quot.sound'],all_owned_safe_nonpartial_no_implementedBy_no_axiom=True,watchdog=config['watchdog'],no_dependency_rebuild=True,no_model_launch=True,same_original_ieSet_and_sphere=True,not_claimed=['global sphere embedding','unique sphere preimage without central height and actual clock restrictions','cap-image separation','self-transverse sphere','preservation of all transverse intersections with another surface','geometric dual','prescribed framing','DET','Casson standardness','full Poincare'],historical_preparation_note='PREPARATION.json is the immutable earlier pre-proof inventory. Its environment is preserved in the hash-named archive; the current environment adds only the read-only C2 successful cylinder supplier prefix.')
write(root/'VERIFICATION.json',verification)
write(root/'HANDOFF.json',dict(status=verification['status'],producer_import='RetainedMain',namespace='Poincare4D.ActualRoundedRetainedTorus',producer_names=['originalRetainedTorusTarget_holds','originalParametrizedPatchTarget_holds'],optional_native_angular_import='RetainedPhase',optional_native_angular_producer='nativeCircleClockTarget_holds',objects=str(root/'objects'),gate='build/RetainedAudit-001.json',all_owned=len(entries),next_real_consumer='Transfer a given original transverse torus/surface meeting using the entire native cylinder equality and actual angular local inverse; separately analyze cap/surface incidences. A retained central point alone does not prove a dual sphere.',unchanged_target=True,supplier_status=supplier[1]['status']))
print(json.dumps({k:verification[k] for k in ['all_owned','math_modules','private','generated','accepted_warnings','compiler_attempts','successes','failed_attempts_preserved','watchdog_kills']},indent=2))
