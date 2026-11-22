#!/usr/bin/env python3
"""Bind the frozen input modules and the actual native flow laws."""
import hashlib
import json
import subprocess
from pathlib import Path

root = Path(__file__).resolve().parents[1]
repo = root.parents[2]
base = '0d22773f4b6cbdf70eb3a212816671366f875a56'
hash_of = lambda p: hashlib.sha256(p.read_bytes()).hexdigest()
spike = 'lead_h2_b2_spike'
flow = 'native_relative_critical_swap'
config = json.loads((root.parent / spike / 'environment/environment.json').read_text())
paths = [str(root / 'objects'), *config['LEAN_PATH'].split(':')]
bindings = {}
for mod, scope, version in [
    ('B2SData', spike, 3), ('B2SLocalStatements', spike, 2), ('B2SStatements', spike, 1),
    ('NativeRelativeGradientFlow', flow, 2), ('NativeGradientFlowLaws', flow, 3),
]:
    packet = root.parent / scope
    receipt = packet / 'build' / f'{mod}-{version:03}.json'
    r = json.loads(receipt.read_text())
    cmd = r['command']
    assert r['exit_code'] == 0 and cmd[0] == config['lean'], receipt
    assert r.get('watchdog_kill') is None, receipt
    obj = Path(cmd[cmd.index('-o') + 1])
    source = packet / ('source' if scope == spike else '') / (mod + '.lean')
    assert r['source_sha256'] == r['source_sha256_after'] == hash_of(source), source
    for file in (source, receipt):
        blob = subprocess.check_output(['git', '-C', str(repo), 'show',
                                        f'{base}:{file.relative_to(repo)}'])
        assert hashlib.sha256(blob).hexdigest() == hash_of(file), file
    resolved = next(Path(p) / (mod + '.olean') for p in paths
                    if (Path(p) / (mod + '.olean')).is_file())
    assert resolved.resolve() == obj.resolve(), resolved
    digest = hash_of(resolved)
    if scope == spike:
        assert digest == r['olean_sha256'], obj
        for key in ['source_snapshot', 'log_path', 'environment']:
            path = Path(r[key])
            tag = 'log_sha256' if key == 'log_path' else key + '_sha256'
            assert hash_of(path) == r[tag], path
    bindings[mod] = {
        'source': str(source), 'source_sha256': hash_of(source), 'receipt': str(receipt),
        'receipt_sha256': hash_of(receipt), 'resolved_olean': str(resolved),
        'olean_sha256': digest, 'receipt_has_olean_sha256': scope == spike,
    }
config['LEAN_PATH'] = ':'.join(paths)
for key in ('scope', 'objects', 'source_dir'):
    config.pop(key, None)
for name, data in [('environment', config), ('supplier-bindings', bindings)]:
    (root / 'environment' / (name + '.json')).write_text(json.dumps(data, indent=2) + '\n')
print('Pinned:', ', '.join(bindings))
