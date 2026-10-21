#!/usr/bin/env python3
"""Seal this scope only after its exact current proofs and all-owned gate pass."""
import datetime, hashlib, json, pathlib, re

root = pathlib.Path(__file__).resolve().parent.parent
hashof = lambda p: hashlib.sha256(p.read_bytes()).hexdigest()
gate_source = root / 'source/AuditNativeFiniteRelativeFinal.lean'
matches = [(p, json.loads(p.read_text())) for p in
    (root / 'build').glob('AuditNativeFiniteRelativeFinal-*.json')]
gate_path, gate = max(((p, d) for p, d in matches if d['exit_code'] == 0
    and d['source_sha256'] == hashof(gate_source)), key=lambda pair: pair[0].name)
log = pathlib.Path(gate['log_path']).read_text()
for marker in ('FINITE_RELATIVE_CRITICAL_FINAL_ALL_OWNED_STD3_SAFETY_PASS',
               'FINITE_RELATIVE_CRITICAL_FINAL_TWO_EXPANDED_RAW_CONSUMERS_PASS'):
    assert marker in log
counts = {m: int(n) for m, n in re.findall(r'^MODULE\t(\S+)\t(\d+)$', log, re.M)}
total = int(re.search(r'^COUNT\t(\d+)$', log, re.M)[1])
assert sum(counts.values()) == total
assert len(re.findall(r'^AUDIT\t', log, re.M)) == total
assert set(counts) == {p.stem for p in (root / 'source').glob('*.lean')}
freeze = json.loads((root / 'TARGET_FREEZE.json').read_text())
assert hashof(pathlib.Path(freeze['target'])) == freeze['sha256']
selected, failed = [], []
for source in sorted((root / 'source').glob('*.lean')):
    candidates = [(p, json.loads(p.read_text())) for p in
        (root / 'build').glob(source.stem + '-*.json')]
    path, data = max(((p, d) for p, d in candidates if d['exit_code'] == 0
        and d['source_sha256'] == hashof(source)), key=lambda pair: pair[0].name)
    assert data['source_sha256_after'] == hashof(source)
    assert data['source_snapshot_sha256'] == hashof(pathlib.Path(data['source_snapshot']))
    assert data['log_sha256'] == hashof(pathlib.Path(data['log_path']))
    assert data['olean_sha256'] == hashof(pathlib.Path(data['olean_path']))
    assert data['environment_sha256'] == hashof(pathlib.Path(data['environment_snapshot']))
    assert data['environment_sha256'] == data['environment_sha256_after']
    assert data['environment_sha256'] == hashof(root / 'environment/environment.json')
    assert data['wrapper_sha256'] == hashof(root / 'environment/build.py')
    assert data['watchdog_reason'] is None
    assert data['finished_at'] <= gate['finished_at'], 'Re-run final gate after new builds'
    selected.append(dict(module=source.stem, source=str(source), source_sha256=hashof(source),
        receipt=str(path), receipt_sha256=hashof(path), log=data['log_path'],
        log_sha256=data['log_sha256'], olean=data['olean_path'], olean_sha256=data['olean_sha256'],
        peak_rss_bytes=data['peak_rss_bytes'],
        warnings=pathlib.Path(data['log_path']).read_text().count(': warning:')))
for path in sorted((root / 'build').glob('*.json')):
    data = json.loads(path.read_text())
    if data['exit_code'] != 0:
        assert data['source_snapshot_sha256'] == hashof(pathlib.Path(data['source_snapshot']))
        assert data['log_sha256'] == hashof(pathlib.Path(data['log_path']))
        failed.append(dict(receipt=str(path), exit_code=data['exit_code'],
            log=data['log_path'], watchdog_reason=data['watchdog_reason']))
for entry in json.loads((root / 'provenance/READ_ONLY_INPUTS.json').read_text())['read_only_inputs']:
    assert hashof(pathlib.Path(entry['path'])) == entry['sha256'], 'Read-only input changed'
supplier = json.loads((root / 'provenance/ACTUAL_SUPPLIER.json').read_text())
assert hashof(pathlib.Path(supplier['source'])) == supplier['source_sha256']
assert hashof(pathlib.Path(supplier['object'])) == supplier['object_sha256']
version = (root / 'provenance/lean-version.txt').read_text().strip()
assert 'version 4.35.0,' in version and 'Release' in version
checkpoint = json.loads((root / 'CHECKPOINT1.json').read_text())
assert checkpoint['status'] == 'AUTHOR_COMPILED_RAW_RELATIVE_BATCH_ALL_OWNED_STD3_SAFE'
receipt = dict(task='CX-CODEX2-RELATIVE-FINITE-CRITICAL-SET',
    status='BOTH_CHECKPOINTS_AUTHOR_COMPILED_EXACT_RAW_FINALS_ALL_OWNED_STD3_SAFE',
    recorded_at_utc=datetime.datetime.now(datetime.timezone.utc).isoformat(),
    official_compiler=version, target_freeze=freeze, selected_builds=selected,
    module_counts=counts, all_owned_declarations=total,
    final_gate=str(gate_path), checkpoint1=str(root / 'CHECKPOINT1.json'),
    allowed_axioms=['propext','Classical.choice','Quot.sound'],
    rejects=['owned axiom','unsafe','partial','implementedBy'], private_generated_included=True,
    expanded_original_data_consumers=2, preserved_failed_builds=failed,
    residual_named_prop_inputs=[],
    residual_scope=['Actual pair selection and closed-window separation',
        'Marked handle-realization/trace comparisons', 'Proper protected infinite scheduling',
        'Trading, end improvements, normalization N, DET and same-W product'],
    original_endpoint_regularity='Derived internally from original D.inStrip and D.neg',
    physical_end_equality=True, exact_actual_criticality_iff=True,
    actual_remaining_morseIndex_equality=True, prior_scopes_preserved=True,
    git_used=False, models_dispatched=False, integration_written=False, pushed=False)
(root / 'RECEIPT.json').write_text(json.dumps(receipt, indent=2) + '\n')
files = sorted(p for p in root.rglob('*') if p.is_file()
    and 'objects' not in p.relative_to(root).parts and p.name != 'MANIFEST.json')
(root / 'MANIFEST.json').write_text(json.dumps(dict(task=receipt['task'], scope=str(root),
    receipt=str(root / 'RECEIPT.json'), artifacts=[dict(path=str(p), sha256=hashof(p),
    bytes=p.stat().st_size) for p in files]), indent=2) + '\n')
print('PASS: both frozen raw Targets; all current source/object/log/snapshot bindings;')
print('all-owned std3/safety for', total, 'declarations; preserved failures:', len(failed))
print(root / 'RECEIPT.json')
