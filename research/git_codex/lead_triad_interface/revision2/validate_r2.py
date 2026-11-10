#!/usr/bin/env python3
"""Read-only checks of R1; write validation only in revision2/."""
import hashlib, json, pathlib, re
root = pathlib.Path(__file__).resolve().parent.parent
sha = lambda p: hashlib.sha256(p.read_bytes()).hexdigest()
old = json.loads((root / 'revision2/R1_PRESERVATION.json').read_text())
assert all((root / n).is_file() and sha(root / n) == h for n, h in old.items())
modules = ['TriadRegularizationTargetR2', 'TriadRegularizationR2', 'ProductCollarComparisonR2', 'AuditTriadRegularizationR2']
out = {'status': 'BLOCKED', 'full_instances': 0, 'r1_unchanged_files': len(old), 'receipts': {}}
for name in modules:
    ps = sorted((root / 'build').glob(name + '-*.json'))
    p = ps[-1]; r = json.loads(p.read_text()); source = root / 'source' / (name + '.lean')
    assert r['exit_code'] == 0 and r['watchdog_kill'] is None
    assert sha(source) == r['source_sha256'] == r['source_sha256_after']
    assert sha(pathlib.Path(r['source_snapshot'])) == r['source_snapshot_sha256'] == sha(source)
    assert sha(pathlib.Path(r['log_path'])) == r['log_sha256']
    assert sha(pathlib.Path(r['olean_path'])) == r['olean_sha256']
    assert sha(pathlib.Path(r['environment'])) == r['environment_sha256']
    out['receipts'][name] = {'receipt': str(p.relative_to(root)), 'exit_code': 0,
        'failed_official': sum(json.loads(q.read_text())['exit_code'] != 0 for q in ps)}
for l in (root / 'TARGET_FREEZE_R2.sha256').read_text().splitlines():
    h, n = l.split('  ', 1); assert sha(root / n) == h
out['negative_probes'] = {}
for stem, expected in [('RejectedBoundaryErasureR2', '`boundary` is not a field'),
                       ('RejectedIndependentIncidenceR2', 'q = S.boundary')]:
    dirs = sorted((root / 'dev/probe/runs').glob('*-' + stem))
    p = dirs[-1]; log = (p / 'log.txt').read_text()
    assert 'exit=1 killed=None' in log and expected in log
    out['negative_probes'][stem] = {'run': str(p.relative_to(root)), 'exit_code': 1,
                                  'expected_rejection_verified': True}
log = (root / 'build/AuditTriadRegularizationR2-001.log').read_text()
assert 'EXACT_PARTIAL_FROZEN_TYPE_PASS' in log
out['audit_counts'] = [x for x in log.splitlines() if x.startswith(('MODULE\t','COUNT\t'))]
(root / 'revision2/VALIDATION_R2.json').write_text(json.dumps(out, indent=2) + '\n')
print('R1 unchanged; four partial receipts/freeze and two expected rejection diagnostics verified.')
