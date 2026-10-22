#!/usr/bin/env python3
"""Verify exact executed source, logs, objects, environment and all-owned gate."""
from pathlib import Path
import hashlib,json,re
root=Path(__file__).resolve().parent.parent
hashof=lambda p:hashlib.sha256(Path(p).read_bytes()).hexdigest()
e=json.loads((root/'environment/environment.json').read_text())
paths=e['LEAN_PATH'].split(':')
assert paths[0]==str(root/'objects')
compiler_hash='d1d9c26a539f54fe839d2aa7760bf1ac1dd76a30b26e2c9684bebf2900038fcf'
assert hashof(e['lean'])==compiler_hash
wrapper_hash=hashof(root/'environment/build.py')
owned=['ZeroCornerSignTarget','ZeroCornerNativeContinuity','ZeroCornerSignConstancy','ZeroCornerSignConsumer']
accepted=[]; by_module={}; attempts=[]
for module in owned+['AuditZeroCornerSign']:
 source=root/'source'/(module+'.lean')
 candidates=[]
 for q in sorted((root/'build').glob(module+'-*.json')):
  r=json.loads(q.read_text())
  if r['exit_code']==0 and r['source_sha256']==hashof(source): candidates.append((q,r))
 assert candidates,module
 q,r=candidates[-1]
 assert r['raw_exit_code']==0 and r['watchdog_reason'] is None and r['error'] is None and not r['timed_out']
 assert r['source_sha256']==r['source_sha256_after']==hashof(source)==hashof(r['source_snapshot'])==r['source_snapshot_sha256']
 assert hashof(r['log_path'])==r['log_sha256']
 assert hashof(r['olean_path'])==r['olean_sha256']
 assert r['environment_sha256']==r['environment_sha256_after']==hashof(r['environment_snapshot'])==hashof(root/'environment/environment.json')
 assert r['wrapper_sha256']==r['wrapper_sha256_after']==hashof(r['wrapper_snapshot'])==wrapper_hash
 assert r['command'][0]==e['lean'] and r['command'][-1]==r['olean_path']
 assert '-DautoImplicit=false' in r['command']
 assert not re.search(r'\b(?:warning|error):',Path(r['log_path']).read_text()),q.name
 by_module[module]=r
 accepted.append(dict(receipt=str(q),receipt_sha256=hashof(q),module=module,source=str(source),source_sha256=hashof(source),object=r['olean_path'],object_sha256=r['olean_sha256'],log=r['log_path'],log_sha256=r['log_sha256'],exit_code=0))
for module,r in by_module.items():
 for dep in re.findall(r'^import\s+(\S+)',Path(r['source_snapshot']).read_text(),re.M):
  if dep in by_module:assert by_module[dep]['finished_at']<r['started_at'],(module,dep)
frozen=json.loads((root/'TARGET_FREEZE.json').read_text())
assert hashof(frozen['target'])==frozen['sha256']
assert by_module['ZeroCornerSignTarget']['finished_at']<by_module['ZeroCornerNativeContinuity']['started_at']
normalize=lambda s:re.sub(r'\s+','',s)
raw=(root/'source/ZeroCornerSignTarget.lean').read_text().split('def zeroCornerSignConstancyTarget : Prop :=',1)[1].split('\n\nend ',1)[0]
consumer=(root/'source/ZeroCornerSignConsumer.lean').read_text()
exact=consumer.split('theorem exact_raw_zero_corner_sign_consumer :',1)[1].split('\n  zeroCornerSignConstancyTarget_holds',1)[0].rsplit(' :=',1)[0]
assert normalize(raw)==normalize(exact)
expanded=consumer.split('theorem expanded_native_zero_corner_sign_consumer :',1)[1].split(' := by',1)[0]
expected=raw.replace('let D := actualLowerDeterminant O T Q S a b A E',\
'let D := fun t : ℝ => normalDet\n      (firstCoordinateVelocity O T Q S a b E.edges.F.C₀.chart A.arcs.leftExtension t)\n      (mfderiv (𝓡∂ 4) 𝓘(ℝ,E2) (ambientNormal Q S) (A.arcs.leftExtension t)\n        (lowerNativeLift O T a γL (CanonicalSphereArcNormal.canonicalNativeNormal γL) t))')
assert normalize(expected)==normalize(expanded)
pins_for_definition=json.loads((root/'SOURCE_PINS.json').read_text())
root_target_source=Path(next(r['source'] for r in pins_for_definition['suppliers'] if r['module']=='ZeroCornerDeterminantTarget')).read_text()
det_body=root_target_source.split('(E : OpenTwoMatchedEdges O T Q S a b A γL γR) (t : ℝ) : ℝ :=',1)[1].split('/-- Actual original',1)[0]
literal_body=expanded.split('let D := fun t : ℝ =>',1)[1].split('\n    0 < η',1)[0]
assert normalize(det_body)==normalize(literal_body)

gate=by_module['AuditZeroCornerSign']; log=Path(gate['log_path']).read_text()
rows=[l.split('\t') for l in log.splitlines() if l.startswith('AUDIT\t')]
counts={x[1]:int(x[2]) for l in log.splitlines() if l.startswith('MODULE\t') for x in [l.split('\t')]}
assert set(counts)==set(owned)
assert len(rows)==len({r[2] for r in rows})==sum(counts.values())
assert 'COUNT\t'+str(len(rows)) in log
assert 'STD3\t#[propext, Classical.choice, Quot.sound]' in log
allowed={'propext','Classical.choice','Quot.sound'}
for row in rows:assert set(re.findall(r'[\w.]+',row[5])).issubset(allowed)
for token in ['.setExporting false','ci.isUnsafe','ci.isPartial','getImplementedBy?','ci.isAxiom','collectAxioms n']:
 assert token in Path(gate['source_snapshot']).read_text()
for q in sorted((root/'build').glob('*.json')):
 r=json.loads(q.read_text())
 for field,digest in [('source_snapshot','source_snapshot_sha256'),('log_path','log_sha256'),('environment_snapshot','environment_sha256'),('wrapper_snapshot','wrapper_sha256')]:
  assert hashof(r[field])==r[digest],(q,field)
 attempts.append(dict(receipt=str(q),receipt_sha256=hashof(q),exit_code=r['exit_code'],watchdog_reason=r['watchdog_reason']))
pins=json.loads((root/'SOURCE_PINS.json').read_text())
for row in pins['suppliers']:
 assert hashof(row['source'])==row['source_sha256']
 assert hashof(row['object_first_resolved'])==row['object_sha256']
 actual=next((Path(d)/(row['module']+'.olean') for d in paths if (Path(d)/(row['module']+'.olean')).exists()),None)
 assert str(actual)==row['object_first_resolved']
 receipt=row['existing_source_object_receipt']
 if receipt:
  assert hashof(receipt['receipt'])==receipt['receipt_sha256']
  assert receipt['source_sha256']==row['source_sha256'] and receipt['olean_sha256']==row['object_sha256']
  if 'log_path' in receipt:assert hashof(receipt['log_path'])==receipt['log_sha256']
for row in pins['base_environments']:assert hashof(row['path'])==row['sha256']
print(json.dumps(dict(status='ACTUAL_ZERO_CORNER_SIGN_CONSTANCY_PROVED_STD3_SAFETY_PASS',
compiler=dict(path=e['lean'],sha256=compiler_hash,version='Lean 4.35.0 official Release',commit='eb6cafb7290e8bd5f2937522d8d804f58f02bafc'),target=frozen,
raw_target_and_expanded_native_consumer='PASS',all_owned_count=len(rows),module_counts=counts,
private_declaration_count=sum(r[3]=='true' for r in rows),internal_generated_declaration_count=sum(r[4]=='true' for r in rows),
allowed_axioms=sorted(allowed),owned_axiom_unsafe_partial_implementedBy_found=False,warnings_in_accepted_logs=0,
source_log_object_environment_wrapper_bindings='PASS',frozen_target_before_proof='PASS',local_import_build_chronology='PASS',
accepted_builds=accepted,all_attempts=attempts,unsuccessful_attempt_count=sum(a['exit_code']!=0 for a in attempts),
named_source_object_supplier_receipts_checked=sum(r['existing_source_object_receipt'] is not None for r in pins['suppliers']),
older_supplier_receipt_qualifications=[r['module'] for r in pins['suppliers'] if r['existing_source_object_receipt'] is None],
native_total_tangent_topology_used=True,ambientNormal_global_smoothness_assumed=False,positive_orientation_input=False,
nonzero_coefficient_from_actual_root_ratio=True,one_corner_compared=False,two_corner_compatible_signs_proved=False,
canonical_whitney_section_extension_proved=False,full_original_freedman_complete=False,
current_environment_sha256=hashof(root/'environment/environment.json'),wrapper_sha256=wrapper_hash,
dependency_rebuild=False,git_operations=False,new_models_or_agents=False,foreign_writes=False,independent_peer_review='NOT_PERFORMED_BY_AUTHOR'),indent=2))
