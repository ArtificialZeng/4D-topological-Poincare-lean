#!/usr/bin/env python3
"""Bind the final local artifacts to their official receipts and target freeze."""
import hashlib, json, pathlib
root = pathlib.Path(__file__).resolve().parent.parent
sha = lambda p: hashlib.sha256(p.read_bytes()).hexdigest()
modules = ['CompactTriadGeometry', 'TriadPresentationTarget', 'TriadPresentation', 'AuditTriadPresentation']
result = {'design_only': True, 'original_theorem_complete': False, 'modules': {}}
for name in modules:
    receipts = sorted((root / 'build').glob(name + '-*.json'))
    receipt = receipts[-1]
    r = json.loads(receipt.read_text())
    source = root / 'source' / (name + '.lean')
    checks = {
        'exit_zero': r['exit_code'] == 0,
        'not_killed': r['watchdog_kill'] is None,
        'source': sha(source) == r['source_sha256'] == r['source_sha256_after'],
        'snapshot': sha(pathlib.Path(r['source_snapshot'])) == r['source_snapshot_sha256'] == sha(source),
        'log': sha(pathlib.Path(r['log_path'])) == r['log_sha256'],
        'environment': sha(pathlib.Path(r['environment'])) == r['environment_sha256'],
        'object': r['exit_code'] == 0 and sha(pathlib.Path(r['olean_path'])) == r['olean_sha256'],
    }
    assert all(checks.values()), (name, checks)
    result['modules'][name] = {'receipt': str(receipt.relative_to(root)), 'checks': checks,
        'failed_official': sum(json.loads(p.read_text())['exit_code'] != 0 for p in receipts)}
for line in (root / 'TARGET_FREEZE.sha256').read_text().splitlines():
    digest, name = line.split('  ', 1)
    assert sha(root / name) == digest, name
log = (root / 'build' / (result['modules']['AuditTriadPresentation']['receipt'].split('/')[-1].replace('.json', '.log'))).read_text()
assert 'EXACT_FROZEN_TYPE\tPASS' in log
result['frozen_targets_match'] = True
result['exact_frozen_type_pass'] = True
(root / 'VALIDATION.json').write_text(json.dumps(result, indent=2) + '\n')
print('All final sources, snapshots, logs, objects, environment and frozen target hashes match.')
