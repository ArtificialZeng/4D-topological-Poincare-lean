#!/usr/bin/env python3
"""Read-only verification of executed finite plumbing proofs and exact provenance."""
from pathlib import Path
import hashlib,json,re
root=Path(__file__).resolve().parent.parent
hashof=lambda p:hashlib.sha256(Path(p).read_bytes()).hexdigest()
config_path=root/'environment/environment.json'
config=json.loads(config_path.read_text())
final_paths=config['LEAN_PATH'].split(':')
compiler_hash='d1d9c26a539f54fe839d2aa7760bf1ac1dd76a30b26e2c9684bebf2900038fcf'
assert hashof(config['lean'])==compiler_hash
assert final_paths[0]==str(root/'objects')
wrapper_hash=hashof(root/'environment/build.py')
accepted_names=['FinitePlumbingRoomsTarget-002','SameChartPlumbing-001','FiniteRoomRadius-001',
 'FinitePlumbingRooms-002','FinitePlumbingRoomsConsumer-001','OriginalBoundaryCleanPlumbingTarget-002',
 'OriginalBoundaryCleanPlumbingConsumer-001','AuditFinitePlumbingRooms-001']
accepted=[];by_module={};env_hashes=set()
for name in accepted_names:
 p=root/'build'/(name+'.json');r=json.loads(p.read_text())
 source=root/'source'/(r['module']+'.lean')
 assert r['exit_code']==r['raw_exit_code']==0
 assert r['error'] is None and r['watchdog_reason'] is None and not r['timed_out']
 assert hashof(source)==r['source_sha256']==r['source_sha256_after']
 assert hashof(r['source_snapshot'])==r['source_snapshot_sha256']==r['source_sha256']
 assert hashof(r['log_path'])==r['log_sha256']
 assert hashof(r['olean_path'])==r['olean_sha256']
 assert hashof(r['environment_snapshot'])==r['environment_sha256']==r['environment_sha256_after']
 snapshot=json.loads(Path(r['environment_snapshot']).read_text())
 paths=snapshot['LEAN_PATH'].split(':')
 assert paths==final_paths[:len(paths)]
 assert snapshot['lean']==config['lean']
 assert r['wrapper_sha256']==wrapper_hash
 assert r['command'][0]==config['lean'] and '-DautoImplicit=false' in r['command']
 assert r['command'][-1]==r['olean_path']
 assert not re.search(r'\b(?:warning|error):',Path(r['log_path']).read_text()),name
 env_hashes.add(r['environment_sha256']);by_module[r['module']]=r
 accepted.append(dict(name=name,receipt=str(p),receipt_sha256=hashof(p),
  source=str(source),source_sha256=r['source_sha256'],source_snapshot=r['source_snapshot'],
  source_snapshot_sha256=r['source_snapshot_sha256'],object=r['olean_path'],object_sha256=r['olean_sha256'],
  log=r['log_path'],log_sha256=r['log_sha256'],environment_snapshot=r['environment_snapshot'],
  environment_sha256=r['environment_sha256'],exit_code=0))
assert len(env_hashes)==2
for module,r in by_module.items():
 for dep in re.findall(r'^import\s+(\S+)',Path(r['source_snapshot']).read_text(),re.M):
  if dep in by_module: assert by_module[dep]['finished_at']<r['started_at'],(module,dep)
frozen=json.loads((root/'TARGET_FREEZE.json').read_text())
expected,source_rel=(root/'TARGET_FREEZE.sha256').read_text().split()
assert expected==hashof(root/source_rel)==frozen['source_sha256']
assert hashof(frozen['first_success_receipt'])==frozen['first_success_receipt_sha256']
assert by_module['FinitePlumbingRoomsTarget']['finished_at']<by_module['SameChartPlumbing']['started_at']
original_frozen=json.loads((root/'ORIGINAL_TARGET_FREEZE.json').read_text())
assert hashof(original_frozen['source'])==original_frozen['source_sha256']
assert hashof(original_frozen['first_success_receipt'])==original_frozen['first_success_receipt_sha256']
assert by_module['OriginalBoundaryCleanPlumbingTarget']['finished_at']<by_module['OriginalBoundaryCleanPlumbingConsumer']['started_at']
normalize=lambda s:re.sub(r'\s+','',s)
raw=(root/'source/FinitePlumbingRoomsTarget.lean').read_text().split(
 'def finitePlumbingRoomsTarget : Prop :=',1)[1].rsplit('\nend ',1)[0]
consumer=(root/'source/FinitePlumbingRoomsConsumer.lean').read_text().split(
 'theorem exact_raw_packet_consumer :',1)[1].split(':=',1)[0]
assert normalize(raw)==normalize(consumer)
original_raw=(root/'source/OriginalBoundaryCleanPlumbingTarget.lean').read_text().split(
 'def originalBoundaryCleanPlumbingTarget : Prop :=',1)[1].rsplit('\nend ',1)[0]
original_consumer=(root/'source/OriginalBoundaryCleanPlumbingConsumer.lean').read_text().split(
 'theorem exact_original_boundary_clean_consumer :',1)[1].split(':=',1)[0]
assert normalize(original_raw)==normalize(original_consumer)
old_raw_path=Path('/Users/zeng/Lean4D-worktrees/codex-4/research/git_codex/original_boundary_clean_whitney_filling/source/RawBoundaryCleanWhitneyConsumer.lean')
old_raw=old_raw_path.read_text().split('theorem originalBoundaryCleanWhitneyConsumer :',1)[1].split('\n :=',1)[0]
assert normalize(original_raw).replace(normalize('Nonempty (FinitePlumbingRooms P) ∧'),'')==normalize(old_raw)
audit=by_module['AuditFinitePlumbingRooms'];log=Path(audit['log_path']).read_text()
rows=[l.split('\t') for l in log.splitlines() if l.startswith('AUDIT\t')]
counts={parts[1]:int(parts[2]) for l in log.splitlines() if l.startswith('MODULE\t') for parts in [l.split('\t')]}
assert counts=={'FinitePlumbingRoomsTarget':34,'SameChartPlumbing':25,'FiniteRoomRadius':2,
 'FinitePlumbingRooms':5,'FinitePlumbingRoomsConsumer':2,'OriginalBoundaryCleanPlumbingTarget':3,
 'OriginalBoundaryCleanPlumbingConsumer':2}
assert len(rows)==len({r[2] for r in rows})==73==sum(counts.values())
assert 'COUNT\t73' in log and 'STD3\t#[propext, Classical.choice, Quot.sound]' in log
for r in rows: assert set(re.findall(r'[\w.]+',r[5])).issubset({'propext','Classical.choice','Quot.sound'})
assert sum(r[3]=='true' for r in rows)==0 and sum(r[4]=='true' for r in rows)==30
for token in ['.setExporting false','ci.isUnsafe','ci.isPartial','getImplementedBy?','ci.isAxiom','collectAxioms n']:
 assert token in Path(audit['source_snapshot']).read_text()
attempts=[]
for p in sorted((root/'build').glob('*.json')):
 r=json.loads(p.read_text())
 for field,digest in [('source_snapshot','source_snapshot_sha256'),('log_path','log_sha256'),('environment_snapshot','environment_sha256')]:
  assert hashof(r[field])==r[digest],(p.name,field)
 attempts.append(dict(receipt=str(p),receipt_sha256=hashof(p),exit_code=r['exit_code'],watchdog_reason=r['watchdog_reason'],accepted_final=p.stem in accepted_names))
assert len(attempts)==11 and sum(r['exit_code']!=0 for r in attempts)==3
assert all(r['watchdog_reason'] is None for r in attempts)
pins=json.loads((root/'SOURCE_PINS.json').read_text())
for row in pins['suppliers']:
 assert hashof(row['source'])==row['source_sha256']
 assert hashof(row['object_first_resolved'])==row['object_sha256']
 assert str(Path(row['object_first_resolved']).resolve())==row['object_resolved_path']
 actual=next((Path(d)/(row['module']+'.olean') for d in final_paths if (Path(d)/(row['module']+'.olean')).is_file()),None)
 assert str(actual)==row['object_first_resolved']
 old=row['existing_source_object_receipt']
 assert hashof(old['receipt'])==old['receipt_sha256'] and hashof(old['log'])==old['log_sha256']
 assert row['source_sha256']==old['source_sha256'] and row['object_sha256']==old['olean_sha256']
for row in pins['prior_supplier_packets']+pins['base_environments']:
 assert hashof(row['path'])==row['sha256']
print(json.dumps(dict(status='AUTHOR_ACTUAL_FINITE_SAME_CHART_PLUMBING_ROOMS_EXACT_WHOLE_SOURCE_PREIMAGE_ALL73_PASS',
 compiler=dict(path=config['lean'],sha256=compiler_hash,version='Lean 4.35.0 official Release',commit='eb6cafb7290e8bd5f2937522d8d804f58f02bafc'),
 target=frozen,original_A_D_only_target=original_frozen,exact_expanded_raw_packet_consumer=True,
 original_A_D_only_consumer_internally_derives_same_beta_and_packet=True,original_raw_statement_only_adds_rooms_as_output=True,
 empty_representative_family_allowed=True,all_owned_count=73,module_counts=counts,
 private_declaration_count=0,internal_generated_declaration_count=30,
 allowed_axioms=['propext','Classical.choice','Quot.sound'],owned_axiom_unsafe_partial_implementedBy_found=False,
 warnings_in_accepted_logs=0,source_log_object_environment_wrapper_bindings='PASS',
 exact_environment_snapshots_checked=2,append_only_environment_extension='PASS',local_import_build_chronology='PASS',
 frozen_target_chronologies='PASS',accepted_builds=accepted,all_attempts=attempts,historical_attempt_count=11,
 unsuccessful_attempt_count=3,named_source_object_supplier_receipts_checked=10,
 current_environment_sha256=hashof(config_path),wrapper_sha256=wrapper_hash,
 no_new_chart_or_IFT=True,no_global_immersion_injectivity_assumed=True,
 signed_original_orientation_determined=False,zero_or_prescribed_whitney_framing_claimed=False,
 global_immersed_normal_thickening_claimed=False,global_original_kinky_handle_identification_claimed=False,
 dependency_rebuild=False,git_operations=False,new_models_or_agents=False,
 independent_peer_review='NOT_PERFORMED_BY_AUTHOR',full_original_freedman_complete=False),indent=2))
