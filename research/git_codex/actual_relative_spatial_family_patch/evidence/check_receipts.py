#!/usr/bin/env python3
"""Read-only source, object, log, environment and all-owned audit verification."""
from pathlib import Path
import json, hashlib, re

root = Path(__file__).resolve().parent.parent
hashof = lambda p: hashlib.sha256(Path(p).read_bytes()).hexdigest()
config = json.loads((root / 'environment/environment.json').read_text())
expected_compiler = 'd1d9c26a539f54fe839d2aa7760bf1ac1dd76a30b26e2c9684bebf2900038fcf'
assert hashof(config['lean']) == expected_compiler
assert config['LEAN_PATH'].split(':')[0] == str(root / 'objects')
config_hash = hashof(root / 'environment/environment.json')
wrapper_hash = hashof(root / 'environment/build.py')
accepted_names = [
    'RelativeSpatialFamilyTarget-002', 'SupportedSpatialPatch-002',
    'RelativeSpatialFamilyPatch-002', 'RelativeSuspensionVelocity-002',
    'RelativeSpatialFamilyConsumer-001', 'AuditRelativeSpatialFamily-001']
accepted = []
by_module = {}
for name in accepted_names:
    p = root / 'build' / (name + '.json')
    r = json.loads(p.read_text())
    source = root / 'source' / (r['module'].replace('.', '/') + '.lean')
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
    log = Path(r['log_path']).read_text()
    assert not re.search(r'\b(?:warning|error):', log), name
    by_module[r['module']] = r
    accepted.append(dict(name=name, receipt=str(p), receipt_sha256=hashof(p),
        source=str(source), source_sha256=r['source_sha256'],
        snapshot=r['source_snapshot'], snapshot_sha256=r['source_snapshot_sha256'],
        object=r['olean_path'], object_sha256=r['olean_sha256'],
        log=r['log_path'], log_sha256=r['log_sha256'],
        environment_snapshot=r['environment_snapshot'], environment_sha256=config_hash,
        exit_code=0))
for module, r in by_module.items():
    for dep in re.findall(r'^import\s+(\S+)', Path(r['source_snapshot']).read_text(), re.M):
        if dep in by_module:
            assert by_module[dep]['finished_at'] < r['started_at'], (module, dep)

frozen = json.loads((root / 'TARGET_FREEZE.json').read_text())
expected, source_rel = (root / 'TARGET_FREEZE.sha256').read_text().split()
assert expected == hashof(root / source_rel) == frozen['source_sha256']
assert hashof(frozen['first_success_receipt']) == frozen['first_success_receipt_sha256']
first = by_module['RelativeSpatialFamilyTarget']
assert first['finished_at'] < by_module['SupportedSpatialPatch']['started_at']
raw = (root / 'source/RelativeSpatialFamilyTarget.lean').read_text().split(
    'def relativeSpatialFamilyTarget : Prop :=', 1)[1].rsplit('\nend ', 1)[0]
consumer = (root / 'source/RelativeSpatialFamilyConsumer.lean').read_text().split(
    'theorem original_record_expanded_consumer :', 1)[1].split(':=', 1)[0]
assert re.sub(r'\s+', '', raw) == re.sub(r'\s+', '', consumer)

audit = by_module['AuditRelativeSpatialFamily']
log = Path(audit['log_path']).read_text()
rows = [line.split('\t') for line in log.splitlines() if line.startswith('AUDIT\t')]
module_counts = {parts[1]: int(parts[2]) for line in log.splitlines()
    if line.startswith('MODULE\t') for parts in [line.split('\t')]}
assert len(rows) == len({row[2] for row in rows}) == 56 == sum(module_counts.values())
assert module_counts == {'RelativeSpatialFamilyTarget': 38, 'SupportedSpatialPatch': 4,
    'RelativeSpatialFamilyPatch': 2, 'RelativeSuspensionVelocity': 10, 'RelativeSpatialFamilyConsumer': 2}
assert 'COUNT\t56' in log and 'STD3\t#[propext, Classical.choice, Quot.sound]' in log
for row in rows:
    assert set(re.findall(r'[\w.]+', row[5])).issubset({'propext', 'Classical.choice', 'Quot.sound'})
audit_source = Path(audit['source_snapshot']).read_text()
for token in ['.setExporting false', 'ci.isUnsafe', 'ci.isPartial', 'getImplementedBy?', 'ci.isAxiom', 'collectAxioms n']:
    assert token in audit_source
private_count = sum(row[3] == 'true' for row in rows)
internal_count = sum(row[4] == 'true' for row in rows)
assert private_count == 0 and internal_count == 7

attempts = []
for p in sorted((root / 'build').glob('*.json')):
    r = json.loads(p.read_text())
    for field, digest in [('source_snapshot', 'source_snapshot_sha256'), ('log_path', 'log_sha256'),
                          ('environment_snapshot', 'environment_sha256')]:
        assert hashof(r[field]) == r[digest], (p.name, field)
    attempts.append(dict(receipt=str(p), receipt_sha256=hashof(p), exit_code=r['exit_code'],
        watchdog_reason=r['watchdog_reason'], accepted_final=p.stem in accepted_names))
assert len(attempts) == 10 and sum(row['exit_code'] != 0 for row in attempts) == 3
assert all(row['watchdog_reason'] is None for row in attempts)

pins = json.loads((root / 'SOURCE_PINS.json').read_text())
for row in pins['suppliers']:
    assert hashof(row['source']) == row['source_sha256']
    assert hashof(row['object_first_resolved']) == row['object_sha256']
    assert str(Path(row['object_first_resolved']).resolve()) == row['object_resolved_path']
    actual = next((Path(d) / (row['module'].replace('.', '/') + '.olean')
        for d in config['LEAN_PATH'].split(':')
        if (Path(d) / (row['module'].replace('.', '/') + '.olean')).is_file()), None)
    assert str(actual) == row['object_first_resolved']
    if 'existing_source_object_receipt' in row:
        old = row['existing_source_object_receipt']
        assert hashof(old['receipt']) == old['receipt_sha256']
        assert row['source_sha256'] == old['source_sha256']
        assert row['object_sha256'] == old['olean_sha256']
for field in ['prior_supplier_handoff', 'base_environment']:
    assert hashof(pins[field]['path']) == pins[field]['sha256']

print(json.dumps(dict(
    status='AUTHOR_ORIGINAL_TIME_DEPENDENT_RELATIVE_SPATIAL_FIELD_ALL_OWNED_STD3_SAFETY_PASS',
    compiler=dict(path=config['lean'], sha256=expected_compiler, version='Lean 4.35.0 official Release',
        commit='eb6cafb7290e8bd5f2937522d8d804f58f02bafc'),
    target=frozen, exact_expanded_consumer=True, original_normalized_family_consumer=True,
    accepted_builds=accepted, all_owned_count=56, module_counts=module_counts,
    private_declaration_count=private_count, internal_generated_declaration_count=internal_count,
    allowed_axioms=['propext', 'Classical.choice', 'Quot.sound'],
    owned_axiom_unsafe_partial_implementedBy_found=False, warnings_in_accepted_logs=0,
    source_log_object_environment_wrapper_bindings='PASS', local_import_build_chronology='PASS',
    environment_sha256=config_hash, wrapper_sha256=wrapper_hash,
    inherited_supplier_pins_checked=len(pins['suppliers']),
    supplier_binding_limit='Named sources and inherited first-resolved objects separately pinned; only NativeLocalRateCutoff has its existing source/object receipt explicitly rechecked. No inherited dependency rebuild certificate is invented.',
    all_attempts=attempts, historical_attempt_count=10, unsuccessful_attempt_count=3,
    dependency_rebuild=False, git_operations=False, new_models_or_agents=False,
    independent_peer_review='NOT_PERFORMED_BY_AUTHOR', full_original_freedman_complete=False
), indent=2))
