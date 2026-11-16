from pathlib import Path
from datetime import datetime
import hashlib, json, re
root = Path(__file__).resolve().parent
sha = lambda p: hashlib.sha256(Path(p).read_bytes()).hexdigest()
modules = json.loads((root / 'R4f_MODULES.json').read_text()) + ['SBA5AuditR4f']
freeze = []
for manifest in sorted(root.glob('*FREEZE*.sha256')):
    count = 0
    for line in manifest.read_text().splitlines():
        if not line.strip(): continue
        expected, name = line.split('  ', 1)
        p = Path(name)
        if not p.is_absolute(): p = root / p
        assert sha(p) == expected, (manifest.name, name)
        count += 1
    freeze.append({'manifest': manifest.name, 'entries': count, 'sha256': sha(manifest)})
rows = []
for module in modules:
    receipts = sorted((root / 'build').glob(module + '-[0-9][0-9][0-9].json'))
    assert len(receipts) == 1, (module, receipts)
    receipt = receipts[0]
    d = json.loads(receipt.read_text())
    assert d['exit_code'] == 0 and d['watchdog_kill'] is None, module
    source = root / 'source' / (module + '.lean')
    source_sha = sha(source)
    assert source_sha == d['source_sha256'] == d['source_sha256_after'] == d['source_snapshot_sha256'], module
    assert sha(d['source_snapshot']) == source_sha, module
    for path, digest in [('olean_path', 'olean_sha256'), ('log_path', 'log_sha256')]:
        assert sha(d[path]) == d[digest], (module, path)
    assert sha(d['environment']) == d['environment_sha256'], module
    assert d['peak_rss_kb'] < 8 * 1024 * 1024, module
    content = source.read_text()
    assert len(content.splitlines()) <= 300, module
    assert not re.search(r'\b(sorry|admit|sorryAx|unsafe|partial|implemented_by|native_decide|axiom)\b', content), module
    probes = []
    passing = []
    started = datetime.fromisoformat(d['started_at']).timestamp()
    for run in sorted((root / 'dev/probe/runs').glob('[0-9][0-9][0-9]-' + module)):
        log = run / 'log.txt'
        snapshot = run / (module + '.lean.txt')
        match = re.search(r'exit=(\d+) killed=([^\s]+)', log.read_text())
        if not match: continue
        probes.append({'run': run.name, 'exit_code': int(match[1]), 'killed': match[2]})
        if match[1] == '0' and sha(snapshot) == source_sha and log.stat().st_mtime <= started:
            passing.append(run.name)
    assert passing, ('no preceding byte-identical successful probe', module)
    rows.append({'module': module, 'receipt': str(receipt.relative_to(root)),
        'receipt_sha256': sha(receipt), 'exit_code': 0, 'source_sha256': source_sha,
        'object_sha256': d['olean_sha256'], 'log_sha256': d['log_sha256'],
        'peak_rss_kb': d['peak_rss_kb'], 'lines': len(content.splitlines()),
        'prior_byte_identical_passing_probes': passing, 'all_probes': probes})
audit = (root / 'build/SBA5AuditR4f-001.log').read_text() if (root / 'build/SBA5AuditR4f-001.log').exists() else Path(json.loads((root / 'build/SBA5AuditR4f-001.json').read_text())['log_path']).read_text()
assert 'AUDIT_R4f_PASS owned=620 theorems=474 closure=83816' in audit
assert 'AUDIT_R4f_NEW closure=83592' in audit
result = {'status': 'partial; cone/outside and strict local proved; only local endpoints remain',
    'final_theorem': 'Poincare4D.SBA5.R4.smoothStage_of_A2certified_of_endpoints',
    'exact_hypotheses': ['Poincare4D.ParentCollarLead.pcollA2CertifiedTargetR2',
        'Poincare4D.SBA5.R4.LocalEndpointTargetR4'],
    'conclusion': 'Poincare4D.SmoothStageLead.smoothStageTarget',
    'modules': rows, 'freeze_checks': freeze, 'new_official_failures': 0,
    'all_official_builds_followed_passing_identical_probes': True,
    'counterexample_established': False,
    'completed': ['boundaryConeCaseTargetR4_holds', 'boundaryOutsideCaseTargetR4_holds',
        'common_strict_local', 'local_coordinate_derivative_invertible',
        'endpoint_polar_single_formula', 'endpoint_cutoff_hasFDeriv_zero',
        'endpoint_redesign_smooth (conditional calculus bridge)',
        'endpoint_redesign_derivative_eq (conditional calculus bridge)',
        'boundaryLocalCaseTargetR4_iff_endpoints', 'two-hypothesis conditional terminal'],
    'pending': ['localEndpointTargetR4_holds', 'boundaryLocalCaseTargetR4_holds',
        'parentCompatibilityTargetR4_holds', 'smoothStage_of_A2certified'],
    'audit': {'owned': 620, 'theorems': 474, 'closure': 83816, 'new_closure': 83592,
        'axioms': ['propext', 'Quot.sound', 'Classical.choice'],
        'throws_on_unknown_constants': True, 'excludes_SBA5R4ParentCompat': True},
    'edge_import_probe': {'module': 'PCTSEdgeCompat', 'run': 183, 'exit_code': 1,
        'reason': 'objects not on the prepared path; no environment change made'},
    'inspection_deviation': 'An initial symbol search produced oversized truncated output; subsequent calls were reduced.'}
excluded = root / 'source/SBA5R4ParentCompat.lean'
old = json.loads((root / 'build/SBA5R4ParentCompat-003.json').read_text())
assert sha(excluded) == old['source_sha256_after']
result['excluded_source_unchanged'] = True
(root / 'VERIFICATION_R4f.json').write_text(json.dumps(result, indent=2) + '\n')
print(f'VERIFICATION_R4f_PASS modules={len(rows)} official_exits=0 manifests={len(freeze)}')
