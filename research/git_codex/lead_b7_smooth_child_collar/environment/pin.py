#!/usr/bin/env python3
"""Check the successful source-bound receipts and construct the local import path."""
import hashlib
import json
from pathlib import Path

root = Path(__file__).resolve().parents[1]
suppliers = root.parent
hash_of = lambda p: hashlib.sha256(p.read_bytes()).hexdigest()
modules = {
    'B7BSeamCollarCompression': 'lead_b7b_seam_collar_compression',
    'B7BBranchStrip': 'lead_b7b_pasted_branch_compression',
    'B7BPastedBranch': 'lead_b7b_pasted_branch_compression',
    'B7BBranchBoundary': 'lead_b7b_pasted_branch_compression',
    'B7ABlockInclusionSmooth': 'lead_b7a_block_inclusion_smooth',
    'B7ProtectedCore': 'lead_b7_collar_protected_spines',
    'B7StripAvoidance': 'lead_b7_collar_protected_spines',
    'B7ProtectedSpines': 'lead_b7_collar_protected_spines',
}
bindings, preferred, inherited = {}, [], []
for mod, scope in modules.items():
    packet = suppliers / scope
    receipt_path = packet / 'build' / (mod + '-001.json')
    r = json.loads(receipt_path.read_text())
    assert r['exit_code'] == 0 and r['watchdog_kill'] is None, mod
    checks = {
        packet / 'source' / (mod + '.lean'): r['source_sha256'],
        receipt_path.with_suffix('.source.lean.txt'): r['source_sha256'],
        Path(r['environment']): r['environment_sha256'],
        Path(r['olean_path']): r['olean_sha256'],
        Path(r['log_path']): r['log_sha256'],
    }
    for path, digest in checks.items():
        assert hash_of(path) == digest, path
    bindings[mod] = {'receipt': str(receipt_path.relative_to(root.parent.parent.parent)),
                     'receipt_sha256': hash_of(receipt_path),
                     'source_sha256': r['source_sha256'],
                     'olean_path': r['olean_path'], 'olean_sha256': r['olean_sha256']}
    preferred.append(str(Path(r['olean_path']).parent))
    env = json.loads(Path(r['environment']).read_text())
    inherited.extend(env['LEAN_PATH'].split(':'))
    lean = env['lean']
paths = list(dict.fromkeys([str(root / 'objects'), *preferred, *inherited]))
for mod, binding in bindings.items():
    actual = next(Path(path) / (mod + '.olean') for path in paths
                  if (Path(path) / (mod + '.olean')).is_file())
    assert str(actual) == binding['olean_path'], actual
config = {'lean': lean, 'LEAN_PATH': ':'.join(paths), 'max_seconds': 240, 'max_rss_gb': 8}
for filename, contents in [('environment.json', config), ('supplier-bindings.json', bindings)]:
    (root / 'environment' / filename).write_text(json.dumps(contents, indent=2) + '\n')
print('Verified receipt bindings for', ', '.join(bindings))
for path in paths:
    if path.endswith('/.lake/build/lib/lean'):
        print(path)
