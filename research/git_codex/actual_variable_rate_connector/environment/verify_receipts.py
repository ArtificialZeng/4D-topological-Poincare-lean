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
for filename, module in [('TARGET_FREEZE.json', 'VariableRateTarget'), ('SPEED_TARGET_FREEZE.json', 'VariableRateSpeedTarget')]:
    p = root / filename
    d = json.loads(p.read_text())
    assert sha(root / 'source' / (module + '.lean')) == d['source_sha256']
    rp = pathlib.Path(d['target_receipt'])
    assert sha(rp) == d['target_receipt_sha256']
    r = json.loads(rp.read_text())
    assert r['exit_code'] == 0 and r['source_sha256'] == d['source_sha256']
    freezes.append((filename, module, d, r))
attempts = []
metadata_failures = []
for path in sorted((root / 'build').glob('*.json')):
    r = json.loads(path.read_text())
    if 'command' not in r:
        if 'check_command' in r:
            assert r['exit_code'] != 0, path
            assert sha(pathlib.Path(r['source_snapshot'])) == r['source_snapshot_sha256'], path
            assert sha(pathlib.Path(r['log_path'])) == r['log_sha256'], path
            metadata_failures.append(str(path))
        continue
    assert sha(pathlib.Path(r['source_snapshot'])) == r['source_snapshot_sha256'] == r['source_sha256'], path
    assert r['source_sha256_after'] == r['source_sha256'], path
    assert sha(pathlib.Path(r['log_path'])) == r['log_sha256'], path
    assert sha(pathlib.Path(r['environment'])) == r['environment_sha256'], path
    assert r['cwd'] == str(root) and r['command'][0] == config['lean'], path
    assert '-DautoImplicit=false' in r['command'], path
    if r['module'] != 'VariableRateTarget':
        assert freezes[0][3]['finished_at'] <= r['started_at'], path
    if r['module'] in ['VariableRateClock', 'VariableRateProfile', 'VariableRateRetiming', 'VariableRateSpeedConsumers']:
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
audit = json.loads(pathlib.Path(latest['AuditVariableRate']['receipt']).read_text())
log = pathlib.Path(audit['log_path']).read_text()
for marker in ['VARIABLE_RATE_ALL_OWNED_PRIVATE_GENERATED_STD3_SAFETY_PASS',
               'VARIABLE_RATE_EXACT_RAW_CP1_CP2_AND_EXPANDED_ORIGINAL_CONSUMERS_PASS']:
    assert marker in log, marker
counts = {n: int(c) for n, c in re.findall(r'^MODULE\t(\w+)\t(\d+)$', log, re.M)}
assert set(counts) == set(latest) and all(c > 0 for c in counts.values())
total = int(re.search(r'^COUNT\t(\d+)$', log, re.M).group(1))
assert sum(counts.values()) == total
entries = [l.split('\t') for l in log.splitlines() if l.startswith(('AUDIT\t', 'AUDIT_CURRENT\t'))]
assert len(entries) == total
for module, namespace, suffixes in [
    ('VariableRateConsumers', 'VariableRateConsumers', ['exact_raw_field_target', 'exact_raw_protected_connector_target', 'expanded_variable_rate_original_field_consumer']),
    ('VariableRateSpeedConsumers', 'VariableRateSpeedConsumers', ['exact_raw_rate_matched_target', 'expanded_normalized_original_speed_consumer'])]:
    for suffix in suffixes:
        assert re.search(r'^AUDIT\t' + module + r'\tPoincare4D\.' + namespace + r'\.' + suffix + r'\t', log, re.M), suffix

binding_path = root / 'environment/supplier_bindings.json'
bindings = json.loads(binding_path.read_text())
banks = [pathlib.Path(p) for p in config['LEAN_PATH'].split(':')]
for item in bindings['suppliers']:
    module = item['module']
    relative = pathlib.Path(*module.split('.')).with_suffix('.olean')
    obj = next(p / relative for p in banks if (p / relative).is_file())
    assert str(obj) == item['object'] and sha(obj) == item['object_sha256'], module
    if 'source' in item:assert sha(pathlib.Path(item['source'])) == item['source_sha256'], module
    if not item['matching_actual_success_receipts']:assert item.get('binding_limit'), module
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
reused_counts = {n: int(c) for n, c in re.findall(r'^REUSED_MODULE\t([\w.]+)\t(\d+)$', log, re.M)}
assert set(reused_counts) == {'DifferentialGeometry.Topology.Manifold.Path.Regularity', 'DifferentialGeometry.Topology.Manifold.Path.Reparametrization'}
reused_total = int(re.search(r'^REUSED_COUNT\t(\d+)$', log, re.M).group(1))
assert reused_total == sum(reused_counts.values()) and all(c > 0 for c in reused_counts.values())
assert len([l for l in log.splitlines() if l.startswith('REUSE\t')]) == reused_total
assert 'VARIABLE_RATE_BOTH_UNCHANGED_REUSED_PATH_MODULES_STD3_SAFETY_PASS' in log
overlay_path = root / 'environment/supplier_overlay.json'
overlay = json.loads(overlay_path.read_text())
inherited = overlay['inherited_overlay']
inherited_path = pathlib.Path(inherited['path'])
assert sha(inherited_path) == inherited['sha256']
old_overlay = json.loads(inherited_path.read_text())
assert not (root / 'objects/DifferentialGeometry').exists()
for item in old_overlay['created_symlinks']:
    path = pathlib.Path(item['path'])
    assert path.is_relative_to(pathlib.Path(overlay['predecessor_scope']) / 'objects') and path.is_symlink()
    assert path.resolve() == pathlib.Path(item['target']).resolve()
for path, receipt in attempts:
    if receipt.get('supplier_compile'):
        assert sha(pathlib.Path(receipt['source_path'])) == receipt['source_sha256'], path
        assert pathlib.Path(receipt['olean_path']).is_relative_to(root / 'objects'), path
result = {
    'kind': 'actual_receipt_integrity_and_owned_audit_coverage_verification',
    'verified_at': datetime.datetime.now(datetime.timezone.utc).isoformat(), 'status': 'PASS',
    'frozen_targets': {module: d['source_sha256'] for _, module, d, _ in freezes},
    'target_before_proof_build_chronology': 'PASS',
    'compiler_attempts_checked': len(attempts),
    'failure_receipts': [str(p) for p, r in attempts if r['exit_code'] != 0],
    'metadata_failure_receipts': metadata_failures,
    'required_unchanged_supplier_compiles': [str(p) for p, r in attempts if r.get('supplier_compile')],
    'current_successful_receipts': latest, 'owned_module_count': len(latest),
    'owned_declaration_count': total, 'module_counts': counts,
    'private_declaration_count': sum(e[-3] == 'true' for e in entries),
    'internal_detail_declaration_count': sum(e[-2] == 'true' for e in entries),
    'verifier_sha256': sha(pathlib.Path(__file__)),
    'official_compiler': {'path': str(compiler), 'sha256': sha(compiler),
                          'version_command': [str(compiler), '--version'], 'version_output': version.stdout.strip()},
    'supplier_binding_verification': {'path': str(binding_path), 'sha256': sha(binding_path),
                                     'supplier_count': len(bindings['suppliers']),
                                     'source_receipt_bound_count': sum(bool(i['matching_actual_success_receipts']) for i in bindings['suppliers']),
                                     'inherited_binding_limits': [i['module'] for i in bindings['suppliers'] if not i['matching_actual_success_receipts']],
                                     'status': 'PASS_WITH_EXPLICIT_INHERITED_BINDING_LIMITS'},
    'remaining_gap_for_frozen_targets': None, 'temporary_core_hypotheses': [],
    'outside_scope': ['selected-pair continuous level path and normalized original model-field band placement; full model balls and protected family/basin',
                      'global low/high cancellation and scheduling', 'Whitney/DET/M3',
                      'smooth-input, SAME-W product and original Poincare theorem'],
    'reused_path_modules_std3_safety': {'counts': reused_counts, 'declaration_count': reused_total, 'status': 'PASS'},
    'supplier_overlay': {'path': str(overlay_path), 'sha256': sha(overlay_path), 'links_checked': len(old_overlay['created_symlinks']), 'status': 'PASS'},
    'commit_sha': None,
}
(root / 'build/verification.json').write_text(json.dumps(result, indent=2) + '\n')
print(json.dumps({k: result[k] for k in ['status', 'compiler_attempts_checked', 'owned_module_count',
                                      'owned_declaration_count', 'private_declaration_count',
                                      'internal_detail_declaration_count']}, indent=2))
