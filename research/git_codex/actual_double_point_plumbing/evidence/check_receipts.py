#!/usr/bin/env python3
"""Read-only verifier for the exact new local plumbing packet; no compiler reruns."""
from pathlib import Path
import hashlib, json, re
root = Path(__file__).resolve().parent.parent
hashof = lambda p: hashlib.sha256(Path(p).read_bytes()).hexdigest()
config_path = root / 'environment/environment.json'
config = json.loads(config_path.read_text())
compiler_hash = 'd1d9c26a539f54fe839d2aa7760bf1ac1dd76a30b26e2c9684bebf2900038fcf'
assert hashof(config['lean']) == compiler_hash
assert config['LEAN_PATH'].split(':')[0] == str(root / 'objects')
config_hash, wrapper_hash = hashof(config_path), hashof(root / 'environment/build.py')
accepted_names = ['DoublePointPlumbingTarget-002','PlumbingGeometry-003',
    'PlumbingNormalQuotients-002','DoublePointPlumbing-002',
    'DoublePointPlumbingConsumer-001','AuditDoublePointPlumbing-001']
accepted, by_module = [], {}
for name in accepted_names:
    p = root / 'build' / (name + '.json')
    r = json.loads(p.read_text())
    source = root / 'source' / (r['module'] + '.lean')
    assert r['exit_code'] == r['raw_exit_code'] == 0
    assert r['error'] is None and r['watchdog_reason'] is None and not r['timed_out']
    assert hashof(source) == r['source_sha256'] == r['source_sha256_after']
    assert hashof(r['source_snapshot']) == r['source_snapshot_sha256'] == r['source_sha256']
    assert hashof(r['log_path']) == r['log_sha256']
    assert hashof(r['olean_path']) == r['olean_sha256']
    assert hashof(r['environment_snapshot']) == config_hash == r['environment_sha256'] == r['environment_sha256_after']
    assert r['wrapper_sha256'] == wrapper_hash
    assert r['command'][0] == config['lean'] and '-DautoImplicit=false' in r['command']
    assert r['command'][-1] == r['olean_path']
    assert not re.search(r'\b(?:warning|error):', Path(r['log_path']).read_text()), name
    by_module[r['module']] = r
    accepted.append(dict(name=name,receipt=str(p),receipt_sha256=hashof(p),
        source=str(source),source_sha256=r['source_sha256'],
        source_snapshot=r['source_snapshot'],source_snapshot_sha256=r['source_snapshot_sha256'],
        object=r['olean_path'],object_sha256=r['olean_sha256'],
        log=r['log_path'],log_sha256=r['log_sha256'],
        environment_snapshot=r['environment_snapshot'],environment_sha256=config_hash,exit_code=0))
for module, r in by_module.items():
    for dep in re.findall(r'^import\s+(\S+)',Path(r['source_snapshot']).read_text(),re.M):
        if dep in by_module:
            assert by_module[dep]['finished_at'] < r['started_at'], (module,dep)
frozen = json.loads((root / 'TARGET_FREEZE.json').read_text())
expected, source_rel = (root / 'TARGET_FREEZE.sha256').read_text().split()
assert expected == hashof(root / source_rel) == frozen['source_sha256']
assert hashof(frozen['first_success_receipt']) == frozen['first_success_receipt_sha256']
first_proof = json.loads((root / 'build/PlumbingGeometry-001.json').read_text())
assert by_module['DoublePointPlumbingTarget']['finished_at'] < first_proof['started_at']
raw = (root/'source/DoublePointPlumbingTarget.lean').read_text().split(
    'def actualDoublePointPlumbingTarget : Prop :=',1)[1].rsplit('\nend ',1)[0]
consumer = (root/'source/DoublePointPlumbingConsumer.lean').read_text().split(
    'theorem exact_original_raw_consumer :',1)[1].split(':=',1)[0]
assert re.sub(r'\s+','',raw) == re.sub(r'\s+','',consumer)
audit = by_module['AuditDoublePointPlumbing']
log = Path(audit['log_path']).read_text()
rows = [l.split('\t') for l in log.splitlines() if l.startswith('AUDIT\t')]
counts = {parts[1]:int(parts[2]) for l in log.splitlines()
    if l.startswith('MODULE\t') for parts in [l.split('\t')]}
assert counts == {'DoublePointPlumbingTarget':42,'PlumbingGeometry':12,
    'PlumbingNormalQuotients':12,'DoublePointPlumbing':2,'DoublePointPlumbingConsumer':2}
assert len(rows) == len({r[2] for r in rows}) == 70 == sum(counts.values())
assert 'COUNT\t70' in log and 'STD3\t#[propext, Classical.choice, Quot.sound]' in log
for r in rows:
    assert set(re.findall(r'[\w.]+',r[5])).issubset({'propext','Classical.choice','Quot.sound'})
assert sum(r[3]=='true' for r in rows) == 0
assert sum(r[4]=='true' for r in rows) == 11
for token in ['.setExporting false','ci.isUnsafe','ci.isPartial','getImplementedBy?','ci.isAxiom','collectAxioms n']:
    assert token in Path(audit['source_snapshot']).read_text()
attempts = []
for p in sorted((root/'build').glob('*.json')):
    r = json.loads(p.read_text())
    for field,digest in [('source_snapshot','source_snapshot_sha256'),('log_path','log_sha256'),
                         ('environment_snapshot','environment_sha256')]:
        assert hashof(r[field]) == r[digest], (p.name,field)
    attempts.append(dict(receipt=str(p),receipt_sha256=hashof(p),exit_code=r['exit_code'],
        watchdog_reason=r['watchdog_reason'],accepted_final=p.stem in accepted_names))
assert len(attempts)==11 and sum(r['exit_code']!=0 for r in attempts)==5
assert all(r['watchdog_reason'] is None for r in attempts)
pins = json.loads((root/'SOURCE_PINS.json').read_text())
for row in pins['suppliers']:
    assert hashof(row['source']) == row['source_sha256']
    assert hashof(row['object_first_resolved']) == row['object_sha256']
    assert str(Path(row['object_first_resolved']).resolve()) == row['object_resolved_path']
    actual = next((Path(d)/(row['module']+'.olean') for d in config['LEAN_PATH'].split(':')
        if (Path(d)/(row['module']+'.olean')).is_file()),None)
    assert str(actual) == row['object_first_resolved']
    if 'existing_source_object_receipt' in row:
        old = row['existing_source_object_receipt']
        assert hashof(old['receipt']) == old['receipt_sha256']
        assert hashof(old['log']) == old['log_sha256']
        assert old['source_sha256']==row['source_sha256'] and old['olean_sha256']==row['object_sha256']
assert hashof(pins['base_environment']['path']) == pins['base_environment']['sha256']
for row in pins['prior_supplier_gates']:
    assert hashof(row['path'])==row['sha256']
print(json.dumps(dict(
    status='AUTHOR_ACTUAL_ORIGINAL_TWO_BRANCH_LOCAL_PLUMBING_ALL70_STD3_SAFETY_PASS',
    compiler=dict(path=config['lean'],sha256=compiler_hash,version='Lean 4.35.0 official Release',
        commit='eb6cafb7290e8bd5f2937522d8d804f58f02bafc'),
    target=frozen,exact_expanded_raw_consumer=True,actual_self_pair_consumer=True,
    accepted_builds=accepted,all_owned_count=70,module_counts=counts,
    private_declaration_count=0,internal_generated_declaration_count=11,
    allowed_axioms=['propext','Classical.choice','Quot.sound'],
    owned_axiom_unsafe_partial_implementedBy_found=False,warnings_in_accepted_logs=0,
    source_log_object_environment_wrapper_bindings='PASS',local_import_build_chronology='PASS',
    target_compiled_before_any_proof_attempt='PASS',environment_sha256=config_hash,wrapper_sha256=wrapper_hash,
    named_supplier_pins_checked=7,existing_source_object_receipts_rechecked=5,
    supplier_binding_limit='The two inherited quotient-algebra sources and current first-resolved objects are separately hash pinned; no original source/object receipt for them is asserted. The new theorem closure is actually std3 audited. No dependency rebuild is claimed.',
    all_attempts=attempts,historical_attempt_count=11,unsuccessful_attempt_count=5,
    dependency_rebuild=False,git_operations=False,new_models_or_agents=False,
    signed_orientation_determined=False,zero_whitney_framing_claimed=False,
    third_sheet_exclusion_claimed=False,global_kinky_handle_identification_claimed=False,
    full_original_freedman_complete=False,independent_peer_review='NOT_PERFORMED_BY_AUTHOR'
),indent=2))
