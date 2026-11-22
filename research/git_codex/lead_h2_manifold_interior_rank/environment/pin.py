#!/usr/bin/env python3
"""Bind the original statements, atlas, solver and radial consumer to their receipts."""
import hashlib
import json
import subprocess
from pathlib import Path

root = Path(__file__).resolve().parents[1]
repo = root.parents[2]
integrated = repo.parent / 'integration'
hash_of = lambda p: hashlib.sha256(p.read_bytes()).hexdigest()
atlas = 'lead_h2_manifold_atlas_bridge'
radial = 'lead_h2_general_radial_source'
spec = [
    ('B2SLocalStatements', 'lead_h2_b2_spike', 2, None),
    ('B2SAtlasTarget', atlas, 1, '5e01cc0804'),
    ('B2SAtlasLocalCharts', atlas, 1, '5e01cc0804'),
    ('B2SAtlasBridge', atlas, 1, '5e01cc0804'),
    ('B2SAtlasDiskSelfFinite', atlas, 1, '5e01cc0804'),
    ('B2SGeneralRadialShift', radial, 2, 'daaf2eb7b3'),
    ('B2SGeneralRadialSource', radial, 2, 'daaf2eb7b3'),
    ('B2SGeneralRadialBridge', radial, 1, 'daaf2eb7b3'),
    ('OpenHomotopyMain', 'actual_relative_immersion_open_homotopy', 1, None),
    ('B2SInteriorRank', 'lead_h2_disk_interior_rank', 1, None),
]
radial_config = integrated / 'research/git_codex' / radial / 'environment/environment.json'
config = json.loads(radial_config.read_text())
paths = [str(root / 'objects'), *config['LEAN_PATH'].split(':')]
bindings = {}
for mod, scope, number, integration in spec:
    relative = Path('research/git_codex') / scope
    owner = integrated if integration else repo
    packet = owner / relative
    receipt = packet / 'build' / f'{mod}-{number:03}.json'
    r = json.loads(receipt.read_text())
    assert r['exit_code'] == 0 and not any(r.get(k) for k in (
        'guard', 'watchdog_kill', 'watchdog_reason', 'timed_out')), receipt
    cmd = r['command']
    assert cmd[0] == config['lean'] and '-DmaxHeartbeats=8000000' in cmd, receipt
    obj = Path(cmd[cmd.index('-o') + 1])
    author = obj.parent.parent
    source = packet / 'source' / (mod + '.lean')
    env = Path(r.get('environment', author / 'environment/environment.json'))
    log = Path(r.get('log_path', author / 'build' / receipt.with_suffix('.log').name))
    snapshot = Path(r.get('source_snapshot', receipt.with_suffix('.source.lean.txt')))
    digest = r['source_sha256']
    assert r['source_sha256_after'] == digest, receipt
    for p, h in [(source, digest), (snapshot, digest), (env, r['environment_sha256']),
                 (log, r['log_sha256']), (obj, r['olean_sha256'])]:
        assert hash_of(p) == h, p
    if integration:
        for p in (source, receipt):
            git_blob = subprocess.check_output(
                ['git', '-C', str(repo), 'show', f'{integration}:{p.relative_to(integrated)}'])
            assert hashlib.sha256(git_blob).hexdigest() == hash_of(p), p
    match = next((Path(p) / (mod + '.olean') for p in paths
                  if (Path(p) / (mod + '.olean')).is_file()), None)
    if match is None:
        paths.append(str(obj.parent))
        match = obj
    assert hash_of(match) == r['olean_sha256'], match
    bindings[mod] = {
        'integration': integration, 'source': str(source), 'source_sha256': digest,
        'receipt': str(receipt), 'receipt_sha256': hash_of(receipt),
        'resolved_olean': str(match), 'olean_sha256': r['olean_sha256'],
    }
config['LEAN_PATH'] = ':'.join(dict.fromkeys(paths))
for name, data in [('environment', config), ('supplier-bindings', bindings)]:
    (root / 'environment' / (name + '.json')).write_text(json.dumps(data, indent=2) + '\n')
print('Source-bound modules:', ', '.join(bindings))
