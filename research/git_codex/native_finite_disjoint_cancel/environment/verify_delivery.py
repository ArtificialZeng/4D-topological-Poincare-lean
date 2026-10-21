#!/usr/bin/env python3
"""Verify both assigned checkpoints and seal source-bound receipts/manifests.

This validates existing compiler evidence; it does not recompile dependencies.
"""
import datetime, hashlib, json, pathlib, re

root = pathlib.Path(__file__).resolve().parent.parent
first = root.parent / 'native_cancel_pair_strip_final'
hashof = lambda p: hashlib.sha256(p.read_bytes()).hexdigest()
gate_source = root / 'source/AuditNativeFiniteDisjointCancel.lean'
gate_matches = [(p, json.loads(p.read_text())) for p in
    (root / 'build').glob('AuditNativeFiniteDisjointCancel-*.json')]
combined_gate, gate_data = max(((p, d) for p, d in gate_matches
    if d['exit_code'] == 0 and d['source_sha256'] == hashof(gate_source)),
    key=lambda pair: pair[0].name)
gate_log = pathlib.Path(gate_data['log_path']).read_text()
for marker in ('FINITE_DISJOINT_AND_STRIP_FINAL_ALL_OWNED_STD3_SAFETY_PASS',
               'FINITE_DISJOINT_AND_STRIP_FINAL_EXACT_RAW_UNCONDITIONAL_CONSUMERS_PASS'):
    assert marker in gate_log
counts = {m: int(n) for m, n in re.findall(r'^MODULE\t(\S+)\t(\d+)$', gate_log, re.M)}
total = int(re.search(r'^COUNT\t(\d+)$', gate_log, re.M)[1])
assert sum(counts.values()) == total
assert len(re.findall(r'^AUDIT\t', gate_log, re.M)) == total
all_modules = {s.stem for r in (first, root) for s in (r / 'source').glob('*.lean')}
assert set(counts) == all_modules, 'The combined gate must cover both source inventories'
all_receipts = {}
for scope in (first, root):
    selected, failed = [], []
    for source in sorted((scope / 'source').glob('*.lean')):
        matches = []
        for path in (scope / 'build').glob(source.stem + '-*.json'):
            data = json.loads(path.read_text())
            if data['exit_code'] == 0 and data['source_sha256'] == hashof(source):
                matches.append((path, data))
        assert matches, 'No passing receipt for ' + str(source)
        path, data = max(matches, key=lambda pair: pair[0].name)
        assert data['source_sha256_after'] == hashof(source)
        assert data['source_snapshot_sha256'] == hashof(pathlib.Path(data['source_snapshot']))
        assert data['log_sha256'] == hashof(pathlib.Path(data['log_path']))
        assert data['olean_sha256'] == hashof(pathlib.Path(data['olean_path']))
        assert data['environment_sha256'] == hashof(pathlib.Path(data['environment_snapshot']))
        assert data['environment_sha256'] == data['environment_sha256_after']
        assert data['environment_sha256'] == hashof(scope / 'environment/environment.json')
        assert data['wrapper_sha256'] == hashof(scope / 'environment/build.py')
        assert data['watchdog_reason'] is None
        assert data['finished_at'] <= gate_data['finished_at'], 'Re-run the combined gate after new builds'
        selected.append(dict(module=source.stem, source=str(source), source_sha256=hashof(source),
            receipt=str(path), receipt_sha256=hashof(path), log=data['log_path'],
            log_sha256=data['log_sha256'], olean=data['olean_path'], olean_sha256=data['olean_sha256'],
            peak_rss_bytes=data['peak_rss_bytes'],
            warnings=pathlib.Path(data['log_path']).read_text().count(': warning:')))
    for path in sorted((scope / 'build').glob('*.json')):
        data = json.loads(path.read_text())
        if data['exit_code'] != 0:
            assert data['source_snapshot_sha256'] == hashof(pathlib.Path(data['source_snapshot']))
            assert data['log_sha256'] == hashof(pathlib.Path(data['log_path']))
            failed.append(dict(receipt=str(path), exit_code=data['exit_code'],
                log=data['log_path'], watchdog_reason=data['watchdog_reason']))
    freeze_path = (root / 'TARGET_FREEZE.json') if scope == root else (
        first.parent / 'native_cancel_pair_strip/TARGET_FREEZE.json')
    freeze = json.loads(freeze_path.read_text())
    assert hashof(pathlib.Path(freeze['target'])) == freeze['sha256']
    for entry in json.loads((scope / 'provenance/READ_ONLY_INPUTS.json').read_text())['read_only_inputs']:
        assert hashof(pathlib.Path(entry['path'])) == entry['sha256'], 'Read-only input changed'
    supplier = json.loads((scope / 'provenance/ACTUAL_SUPPLIER.json').read_text())
    assert hashof(pathlib.Path(supplier['source'])) == supplier['source_sha256']
    assert hashof(pathlib.Path(supplier['object'])) == supplier['object_sha256']
    version = (scope / 'provenance/lean-version.txt').read_text().strip()
    assert 'version 4.35.0,' in version and 'Release' in version
    own_counts = {item['module']: counts[item['module']] for item in selected}
    receipt = dict(task='CX-CODEX2-STRIP-FINAL-AND-FINITE-BATCH',
        checkpoint=2 if scope == root else 1,
        status='AUTHOR_COMPILED_UNCONDITIONAL_EXACT_RAW_TARGET_ALL_OWNED_STD3_SAFE',
        recorded_at_utc=datetime.datetime.now(datetime.timezone.utc).isoformat(),
        official_compiler=version, frozen_target=freeze, selected_builds=selected,
        own_module_counts=own_counts, all_owned_declarations=sum(own_counts.values()),
        combined_all_owned_declarations=total, combined_gate=str(combined_gate),
        allowed_axioms=['propext','Classical.choice','Quot.sound'],
        rejects=['owned axiom','unsafe','partial','implementedBy'],
        includes_private_and_generated=True, preserved_failed_builds=failed,
        residual_named_prop_inputs=[],
        residual_scope=['Actual pair selection and closed-window separation',
            'Physical-end-relative support and handle-realization traces',
            'Proper protected infinite scheduling', 'Trading, normalization N, DET, same-W product'],
        supplier=str(scope / 'provenance/ACTUAL_SUPPLIER.json'),
        previous_scopes_read_only=True, git_used=False, models_dispatched=False,
        integration_written=False, pushed=False)
    (scope / 'RECEIPT.json').write_text(json.dumps(receipt, indent=2) + '\n')
    all_receipts[scope.name] = str(scope / 'RECEIPT.json')
for scope in (first, root):
    files = sorted(p for p in scope.rglob('*') if p.is_file()
        and 'objects' not in p.relative_to(scope).parts and p.name != 'MANIFEST.json')
    manifest = dict(task='CX-CODEX2-STRIP-FINAL-AND-FINITE-BATCH', scope=str(scope),
        receipt=str(scope / 'RECEIPT.json'),
        artifacts=[dict(path=str(p), sha256=hashof(p), bytes=p.stat().st_size) for p in files])
    (scope / 'MANIFEST.json').write_text(json.dumps(manifest, indent=2) + '\n')
print('PASS: both frozen Targets, all current sources/objects, logs and snapshots,')
print('all-owned std3/safety across', total, 'declarations; failed logs preserved.')
for scope, receipt in all_receipts.items():
    print(scope + ': ' + receipt)
