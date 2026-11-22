#!/usr/bin/env python3
"""Bind the integrated original geometry and the exact native cancellation suppliers."""
import hashlib
import json
import subprocess
from pathlib import Path

root = Path(__file__).resolve().parents[1]
repo = root.parents[2]
worktrees = repo.parent
original = root.parent / 'lead_h2_b2s7_protected_collar_obstruction'
desk = worktrees / 'codex-desk/research/git_codex'
codex = worktrees / 'codex/research/git_codex'
orig_rev = '167b2b150cf09ced9fd42f4f04ee4abd53df7b07'
native_rev = '400cd4d3fb7cdb79c92655aaf068d75500a2a0f3'
hash_of = lambda p: hashlib.sha256(p.read_bytes()).hexdigest()
configs = [original / 'environment/environment.json']
for packet in ['native_cancel_interior_badset', 'native_cancel_avoiding_transit',
               'native_cancel_end_neighborhood']:
    configs.append(desk / packet / 'environment/environment.json')
envs = [json.loads(path.read_text()) for path in configs]
lean = envs[0]['lean']
assert all(env['lean'] == lean for env in envs)
paths = list(dict.fromkeys([str(root / 'objects'),
    *(p for env in envs for p in env['LEAN_PATH'].split(':'))]))
spec = [
    (original, 'B2SFixedCollarTarget', 1, orig_rev),
    (original, 'B2SFixedCollar', 4, orig_rev),
    (original, 'B2SCollarCrossingOrbit', 3, orig_rev),
    (desk / 'native_cancel_interior_badset', 'NativeCancelInteriorBadSet', 3, native_rev),
    (codex / 'native_cancel_field_assembly', 'NativeCancelFieldAssembly', 5, native_rev),
    (desk / 'native_cancel_modification', 'NativeCancelDynamicsTools', 1, native_rev),
    (desk / 'native_cancel_avoiding_transit', 'NativeAvoidingTransit', 3, native_rev),
    (codex / 'native_normal_chart_interior', 'NativeNormalChartInterior', 1, native_rev),
    (codex / 'native_relative_cancel_modification', 'NativeRelativeCancelTransit', 2, None),
    (desk / 'native_cancel_chosen_transit', 'NativeCancelChosenTransit', 2, native_rev),
]
bindings = {}
for packet, mod, number, revision in spec:
    receipt = packet / 'build' / f'{mod}-{number:03}.json'
    r = json.loads(receipt.read_text())
    assert r['exit_code'] == 0 and not any(r.get(k) for k in ('watchdog_kill', 'timed_out')), receipt
    assert r['command'][0] == lean, receipt
    source = packet / 'source' / (mod + '.lean')
    digest = r['source_sha256']
    assert r['source_sha256_after'] == digest == hash_of(source), source
    assert hash_of(Path(r['log_path'])) == r['log_sha256'], receipt
    snapshot = Path(r.get('source_snapshot', receipt.with_suffix('.source.lean.txt')))
    if snapshot.exists():
        assert hash_of(snapshot) == digest, snapshot
    if 'environment_sha256' in r:
        environment = Path(r.get('environment_snapshot', r['environment']))
        if hash_of(environment) != r['environment_sha256']:
            environment = Path(r['environment']).parent / 'archive' / (r['environment_sha256'] + '.json')
        assert hash_of(environment) == r['environment_sha256'], environment
    if revision:
        for path in (source, receipt):
            relative = Path('research/git_codex') / packet.name / path.relative_to(packet)
            blob = subprocess.check_output(['git', '-C', str(repo), 'show', f'{revision}:{relative}'])
            assert hashlib.sha256(blob).hexdigest() == hash_of(path), path
    resolved = next(Path(p) / (mod + '.olean') for p in paths
                    if (Path(p) / (mod + '.olean')).exists())
    assert hash_of(resolved) == r['olean_sha256'], resolved
    bindings[mod] = {'commit': revision, 'source': str(source), 'source_sha256': digest,
                     'receipt': str(receipt), 'receipt_sha256': hash_of(receipt),
                     'resolved_olean': str(resolved), 'olean_sha256': r['olean_sha256']}
config = {'lean': lean, 'LEAN_PATH': ':'.join(paths), 'max_seconds': 240, 'max_rss_gb': 8}
for name, data in [('environment', config), ('supplier-bindings', bindings)]:
    (root / 'environment' / f'{name}.json').write_text(json.dumps(data, indent=2) + '\n')
print('Pinned:', ', '.join(bindings))
