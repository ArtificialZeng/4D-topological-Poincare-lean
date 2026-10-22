#!/usr/bin/env python3
"""Verify actual compiler receipts, target chronology and full owned audit."""
import datetime
import hashlib
import json
import pathlib
import re
import subprocess

root = pathlib.Path(__file__).resolve().parent.parent
sha = lambda p: hashlib.sha256(p.read_bytes()).hexdigest()
config = json.loads((root / 'environment/environment.json').read_text())
compiler = pathlib.Path(config['lean'])
version = subprocess.run([str(compiler), '--version'], stdout=subprocess.PIPE,
                         stderr=subprocess.STDOUT, text=True, check=True, timeout=15)
assert 'version 4.35.0,' in version.stdout and 'Release' in version.stdout, version.stdout
freezes = []
for filename, module in [('TARGET_FREEZE.json', 'NativeBoundaryTarget'),
                          ('NUMERIC_TARGET_FREEZE.json', 'NativeBoundaryNumericTarget')]:
    p = root / filename
    d = json.loads(p.read_text())
    assert sha(root / 'source' / (module + '.lean')) == d['source_sha256']
    rp = pathlib.Path(d['target_receipt'])
    assert sha(rp) == d['target_receipt_sha256']
    r = json.loads(rp.read_text())
    assert r['exit_code'] == 0 and r['source_sha256'] == d['source_sha256']
    freezes.append((filename, module, d, r))
attempts = []
for path in sorted((root / 'build').glob('*.json')):
    r = json.loads(path.read_text())
    if 'command' not in r:
        continue
    assert sha(pathlib.Path(r['source_snapshot'])) == r['source_snapshot_sha256'] == r['source_sha256'], path
    assert r['source_sha256_after'] == r['source_sha256'], path
    assert sha(pathlib.Path(r['log_path'])) == r['log_sha256'], path
    assert sha(pathlib.Path(r['environment'])) == r['environment_sha256'], path
    assert r['cwd'] == str(root) and r['command'][0] == config['lean'], path
    assert '-DautoImplicit=false' in r['command'], path
    if r['module'] != 'NativeBoundaryTarget':
        assert freezes[0][3]['finished_at'] <= r['started_at'], path
    if r['module'] in ['NativeBoundaryNumeric', 'NativeBoundaryConsumers', 'AuditBoundary']:
        assert freezes[1][3]['finished_at'] <= r['started_at'], path
    attempts.append((path, r))
latest = {}
for source in sorted((root / 'source').glob('*.lean')):
    matches = [(p, r) for p, r in attempts if r['module'] == source.stem
               and r['exit_code'] == 0 and r['source_sha256'] == sha(source)]
    assert matches, source
    p, r = max(matches, key=lambda pr: int(pr[0].stem.rsplit('-', 1)[1]))
    assert sha(pathlib.Path(r['olean_path'])) == r['olean_sha256'], p
    latest[source.stem] = {'receipt': str(p), 'receipt_sha256': sha(p),
                           'source_sha256': sha(source), 'olean_sha256': r['olean_sha256']}
audit = json.loads(pathlib.Path(latest['AuditBoundary']['receipt']).read_text())
log = pathlib.Path(audit['log_path']).read_text()
for marker in ['BOUNDARY_ALL_OWNED_PRIVATE_GENERATED_STD3_SAFETY_PASS',
               'BOUNDARY_EXACT_RAW_FINAL_FINITE_THREE_STRATUM_NUMERIC_AND_EXPANDED_CONSUMERS_PASS']:
    assert marker in log, marker
counts = {n: int(c) for n, c in re.findall(r'^MODULE\t(\w+)\t(\d+)$', log, re.M)}
assert set(counts) == set(latest) and all(c > 0 for c in counts.values())
total = int(re.search(r'^COUNT\t(\d+)$', log, re.M).group(1))
assert sum(counts.values()) == total
entries = [l.split('\t') for l in log.splitlines() if l.startswith(('AUDIT\t', 'AUDIT_CURRENT\t'))]
assert len(entries) == total
for suffix in ['exact_raw_finite_forbidden_target', 'exact_raw_final_target',
               'exact_raw_three_stratum_windows_target', 'exact_raw_numeric_windows_target',
               'expanded_original_three_stratum_consumer']:
    assert re.search(r'^AUDIT\tNativeBoundaryConsumers\tPoincare4D\.NativeBoundaryConsumers\.' + suffix + r'\t', log, re.M), suffix

port_path = root / 'environment/family_port.json'
port = json.loads(port_path.read_text())
assert sha(pathlib.Path(port['read_only_original'])) == port['original_sha256']
assert sha(pathlib.Path(port['local_port'])) == port['local_sha256']
assert sha(pathlib.Path(port['exact_diff']['path'])) == port['exact_diff']['sha256']

binding_path = root / 'environment/supplier_bindings.json'
bindings = json.loads(binding_path.read_text())
banks = [pathlib.Path(p) for p in config['LEAN_PATH'].split(':')]
for item in bindings['suppliers']:
    module = item['module']
    obj = next(p / (module + '.olean') for p in banks if (p / (module + '.olean')).is_file())
    assert str(obj) == item['object'] and sha(obj) == item['object_sha256'], module
    assert sha(pathlib.Path(item['source'])) == item['source_sha256'], module
    assert item['matching_actual_success_receipts'], module
    for entry in item['matching_actual_success_receipts']:
        p = pathlib.Path(entry['path'])
        assert sha(p) == entry['sha256'], p
        r = json.loads(p.read_text())
        assert r['exit_code'] == 0 and r['source_sha256'] == item['source_sha256'], p
        if 'olean_sha256' in r:
            assert r['olean_sha256'] == sha(obj), p
        if 'log_path' in entry:
            assert sha(pathlib.Path(entry['log_path'])) == entry['log_sha256_now'], p
        if 'log_sha256' in r:
            assert sha(pathlib.Path(r['log_path'])) == r['log_sha256'], p
        if 'source_snapshot_sha256' in r:
            assert sha(pathlib.Path(r['source_snapshot'])) == r['source_snapshot_sha256'], p
result = {
    'kind': 'actual_receipt_integrity_and_owned_audit_coverage_verification',
    'verified_at': datetime.datetime.now(datetime.timezone.utc).isoformat(), 'status': 'PASS',
    'frozen_targets': {module: d['source_sha256'] for _, module, d, _ in freezes},
    'target_before_proof_build_chronology': 'PASS',
    'compiler_attempts_checked': len(attempts),
    'failure_receipts': [str(p) for p, r in attempts if r['exit_code'] != 0],
    'current_successful_receipts': latest, 'owned_module_count': len(latest),
    'owned_declaration_count': total, 'module_counts': counts,
    'private_declaration_count': sum(e[-3] == 'true' for e in entries),
    'internal_detail_declaration_count': sum(e[-2] == 'true' for e in entries),
    'verifier_sha256': sha(pathlib.Path(__file__)),
    'official_compiler': {'path': str(compiler), 'sha256': sha(compiler),
                          'version_command': [str(compiler), '--version'], 'version_output': version.stdout.strip()},
    'supplier_binding_verification': {'path': str(binding_path), 'sha256': sha(binding_path),
                                     'supplier_count': len(bindings['suppliers']), 'status': 'PASS'},
    'remaining_gap_for_frozen_targets': None, 'temporary_core_hypotheses': [],
    'outside_scope': ['critical-index 2/3 and controlled local moves', 'good pairs/protected trajectories/cancellation scheduling',
                      'Whitney/DET/marked2-3', 'original smooth-input hypothesis, SAME-W product and original Poincare theorem'],
    'commit_sha': None,
}
(root / 'build/verification.json').write_text(json.dumps(result, indent=2) + '\n')
print(json.dumps({k: result[k] for k in ['status', 'compiler_attempts_checked', 'owned_module_count',
                                      'owned_declaration_count', 'private_declaration_count',
                                      'internal_detail_declaration_count']}, indent=2))
