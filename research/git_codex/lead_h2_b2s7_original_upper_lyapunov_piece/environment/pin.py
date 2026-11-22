#!/usr/bin/env python3
"""Bind the literal suppliers and document every shadowed object for their names."""

import hashlib
import json
from pathlib import Path
import subprocess
import sys

root = Path(__file__).resolve().parents[1]
worktree = root.parents[2]
worktrees = worktree.parent
central = root.parent / 'lead_h2_b2s7_original_central_lyapunov_gap'
peer = worktrees / 'codex-3/research/git_codex'
upper_model = peer / 'lead_h2_b2s7_original_upper_model_lift'
upper_original = peer / 'lead_h2_b2s7_original_upper_transverse_potential'
profile = peer / 'lead_h2_b2s7_original_calibrated_upper_profile'
config = json.loads((root / 'environment/environment.json').read_text())
paths = [Path(p) for p in config['LEAN_PATH'].split(':')]
central_rev = '450d8d226a979832197ac76af3cf346ef6a86e97'
upper_model_rev = 'dc17c55f7325fd7f91f8fd28e44a0ba2119855d3'
upper_original_rev = '431f198761c95db792ffa35d5674eba62f8ec733'
dg_rev = 'fd2f07fba4c6c102ba626c59153ad98da8f0d442'
dg = Path(config['lean']).parents[3] / 'stable435/differential-geometry'


def sha(data):
    return hashlib.sha256(data).hexdigest()


def digest(path):
    return sha(path.read_bytes())


def resolve(module, expected):
    name = Path(*module.split('.')).with_suffix('.olean')
    hits = [p / name for p in paths if (p / name).is_file()]
    assert hits and digest(hits[0]) == expected, (module, hits)
    return {'selected_object': str(hits[0]), 'olean_sha256': expected,
            'shadowed_objects': [{'path': str(p), 'sha256': digest(p)} for p in hits[1:]]}


def bind(author, commit, module, attempt, dormant=False):
    source = author / 'source' / f'{module}.lean'
    commit_path = f'research/git_codex/{author.name}/source/{module}.lean'
    blob = subprocess.check_output(['git', '-C', str(worktree), 'show', f'{commit}:{commit_path}'])
    source_hash = sha(blob)
    assert digest(source) == source_hash, source
    receipt = author / 'build' / f'{module}-{attempt:03}.json'
    r = json.loads(receipt.read_text())
    assert r['exit_code'] == 0 and r.get('watchdog_kill') is None, receipt
    assert r['command'][0] == config['lean'], receipt
    assert r['source_sha256'] == r.get('source_sha256_after', source_hash) == source_hash, receipt
    assert digest(Path(r['source_snapshot'])) == source_hash, receipt
    assert digest(Path(r['olean_path'])) == r['olean_sha256'], receipt
    compiled = {'object': r['olean_path'], 'olean_sha256': r['olean_sha256']} if dormant else resolve(module, r['olean_sha256'])
    return {'module': module, 'source': str(source), 'source_sha256': source_hash,
            'commit': commit, 'commit_path': commit_path, 'receipt': str(receipt),
            'receipt_sha256': digest(receipt), **compiled}


entries = {}
def insert(row):
    module = row['module']
    if module in entries:
        assert entries[module]['olean_sha256'] == row['olean_sha256'], module
        return
    entries[module] = row

for name, attempt in {
    'B2SCentralLyapunovTarget': 1, 'B2SCentralLyapunovRates': 2,
    'B2SCentralLyapunovRoom': 2, 'B2SCentralLyapunov': 5,
}.items():
    insert(bind(central, central_rev, name, attempt))
for name in [
    'B2SUpperModelLift','B2SOriginalUpperModelLift','B2SOriginalUpperModelCoordinates',
    'B2SOriginalUpperModelSection','B2SOriginalUpperModelGlue',
    'B2SOriginalUpperModelSupplier','B2SOriginalUpperModelRegularValue',
]:
    insert(bind(upper_model, upper_model_rev, name, 1))

central_manifest = central / 'environment/supplier-bindings.json'
assert central_manifest.read_bytes() == subprocess.check_output(
    [sys.executable, str(central / 'environment/pin.py')]), central_manifest
for row in json.loads(central_manifest.read_text())['suppliers']:
    insert({**row, **resolve(row['module'], row['olean_sha256'])})

donors = []
for original_name, imported_name in [
    ('B2SOriginalUpperRay', 'B2SProfileUpperRay'),
    ('B2SOriginalUpperPotential', 'B2SProfileUpperPotential'),
]:
    record = bind(upper_original, upper_original_rev, original_name, 1, dormant=True)
    source = Path(record['source']).read_text()
    renamed = source.replace('crossing_height_strictAnti', 'upper_crossing_height_strictAnti')
    renamed = renamed.replace('import B2SOriginalUpperRay', 'import B2SProfileUpperRay')
    actual = profile / 'source' / (imported_name + '.lean')
    assert actual.read_text() == renamed, actual
    assert entries[imported_name]['source_sha256'] == digest(actual)
    donors.append({**record, 'compiled_rename': imported_name, 'compiled_rename_sha256': digest(actual)})

relative = Path('DifferentialGeometry/Topology/Morse/Cancellation/Crossing/CrossFieldBand.lean')
reference = dg / relative
blob = subprocess.check_output(['git', '-C', str(dg), 'show', f'{dg_rev}:{relative}'])
assert sha(blob) == digest(reference), reference

print(json.dumps({'suppliers': list(entries.values()), 'upper_source_donors': donors,
    'central_manifest': {'path': str(central_manifest), 'sha256': digest(central_manifest)},
    'reference': {'path': str(reference), 'sha256': digest(reference), 'commit': dg_rev}
}, indent=2))
