#!/usr/bin/env python3
"""Bind each current source/object to a passing official build and the all-owned gate."""
import hashlib, json, pathlib, re

root = pathlib.Path(__file__).resolve().parent.parent
hashof = lambda p: hashlib.sha256(p.read_bytes()).hexdigest()
freeze = json.loads((root / 'TARGET_FREEZE.json').read_text())
assert hashof(pathlib.Path(freeze['target'])) == freeze['sha256'], 'Frozen target changed'
selected = []
for source in sorted((root / 'source').glob('*.lean')):
    matches = []
    for receipt in (root / 'build').glob(source.stem + '-*.json'):
        data = json.loads(receipt.read_text())
        if data['exit_code'] == 0 and data['source_sha256'] == hashof(source):
            matches.append((receipt, data))
    assert matches, 'No passing receipt for current ' + str(source)
    receipt, data = max(matches, key=lambda pair: pair[0].name)
    assert data['source_sha256_after'] == data['source_sha256']
    assert data['source_snapshot_sha256'] == hashof(pathlib.Path(data['source_snapshot']))
    assert data['log_sha256'] == hashof(pathlib.Path(data['log_path']))
    assert data['olean_sha256'] == hashof(pathlib.Path(data['olean_path']))
    assert data['environment_sha256'] == hashof(pathlib.Path(data['environment_snapshot']))
    assert data['environment_sha256'] == data['environment_sha256_after']
    assert data['watchdog_reason'] is None
    log = pathlib.Path(data['log_path']).read_text()
    selected.append(dict(module=source.stem, source=str(source), source_sha256=hashof(source),
        receipt=str(receipt), receipt_sha256=hashof(receipt), log=data['log_path'],
        log_sha256=data['log_sha256'], olean=data['olean_path'], olean_sha256=data['olean_sha256'],
        peak_rss_bytes=data['peak_rss_bytes'], warnings=log.count(': warning:')))
gate = next(item for item in selected if item['module'] == 'AuditNativeCancelPairStrip')
log = pathlib.Path(gate['log']).read_text()
assert 'LEAD013_PAIR_STRIP_ALL_OWNED_STD3_SAFETY_PASS' in log
assert 'LEAD013_PAIR_STRIP_EXACT_RAW_CONDITIONAL_CONSUMERS_PASS' in log
counts = dict((module, int(n)) for module, n in re.findall(r'^MODULE\t(\S+)\t(\d+)$', log, re.M))
assert set(counts) == {item['module'] for item in selected}
total = int(re.search(r'^COUNT\t(\d+)$', log, re.M)[1])
assert sum(counts.values()) == total
failed = []
for receipt in sorted((root / 'build').glob('*.json')):
    data = json.loads(receipt.read_text())
    if data.get('exit_code') != 0:
        assert pathlib.Path(data['source_snapshot']).exists()
        assert data['log_sha256'] == hashof(pathlib.Path(data['log_path']))
        failed.append(dict(receipt=str(receipt), exit_code=data['exit_code'],
            watchdog_reason=data['watchdog_reason'], log=data['log_path']))
out = dict(task='LEAD-013', status='AUTHOR_COMPILED_CONDITIONAL_ALL_OWNED_STD3_SAFETY_PASS',
    original_theorem_complete=False, unconditional_pair_cancellation=False,
    residual_raw_prop='Poincare4D.NativeRelativeCriticalSwap.NativeCancelModificationTargets.nativeReachBottomTarget',
    core_hypothesis='Poincare4D.NativeRelativeCriticalSwap.NativeCancelModificationTargets.nativeCancelModificationTarget',
    target_freeze=freeze, official_version=(root / 'provenance/lean-version.txt').read_text().strip(),
    selected_builds=selected, all_owned_declarations=total, module_counts=counts,
    allowed_axioms=['propext','Classical.choice','Quot.sound'],
    rejects=['owned axioms','unsafe','partial','implementedBy'],
    includes_private_and_generated=True, expanded_raw_consumers=2,
    preserved_failed_builds=failed, source_modules=len(selected),
    direct_dependencies=str(root / 'provenance/DIRECT_DEPENDENCIES.json'),
    lead005_status=str(root / 'provenance/LEAD005_STATUS.json'),
    plan=str(root.parent / 'normalization_lane_plan/PLAN.md'),
    plan_sha256=hashof(root.parent / 'normalization_lane_plan/PLAN.md'))
(root / 'RECEIPT.json').write_text(json.dumps(out, indent=2) + '\n')
print('PASS: current sources/objects, frozen Target, raw consumers, all-owned std3/safety;', total, 'declarations;', len(failed), 'failed logs preserved')
