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
height = root.parent / 'lead_h2_b2s7_original_height_mixed_inverse'
common = root.parent / 'lead_h2_b2s7_original_common_regular_tube'
cal = worktrees / 'codex-3/research/git_codex/lead_h2_b2s7_original_common_calibrated_patch'
span = worktrees / 'integration/research/git_codex/lead_h2_b2s7_original_mixed_transverse_span'
config = json.loads((root / 'environment/environment.json').read_text())
paths = [Path(p) for p in config['LEAN_PATH'].split(':')]
height_rev = '7e1ff812ac78281e57297817bcb811109b6bb4c9'
span_rev = 'b0453afb8d9dfb3406b7c5c759f8998c85172e37'
cal_rev = '5f1069d71c1395779f06e2d97308d8ee9f99b9db'
common_rev = 'ec0709f9f98ad1a75903b084da222f07a4187997'
mathlib_rev = '56a005855ea17e0b0958f73ec801ae140b0a1679'
mathlib = Path(config['lean']).parents[3] / 'stable435/formal/.lake/packages/mathlib'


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


def bind(author, commit, module, attempt):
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
    return {'module': module, 'source': str(source), 'source_sha256': source_hash,
            'commit': commit, 'commit_path': commit_path, 'receipt': str(receipt),
            'receipt_sha256': digest(receipt), **resolve(module, r['olean_sha256'])}


source_modules = [
    (height, height_rev, {
        'B2SHeightMixedTarget': 1, 'B2SHeightMixedDifferential': 2, 'B2SHeightMixedInverse': 4,
        'B2SHeightMixedOrbit': 2, 'B2SHeightMixedControl': 5, 'B2SHeightMixedUniform': 3,
        'B2SHeightMixedQuadratic': 1,
    }),
    (cal, cal_rev, {
        'B2SCommonCalibratedRoom': 1, 'B2SCommonCalibratedAxis': 1,
        'B2SCommonCalibratedRates': 1, 'B2SCommonCalibratedComparison': 2,
    }),
    (common, common_rev, {'B2SCommonRegularCutoff': 3, 'B2SCommonRegularBlend': 2}),
    (span, span_rev, {
        'B2SOriginalRecenterMixedGerms': 2, 'B2SOriginalRecenterMixedDifferentials': 2,
        'B2SOriginalMixedActualSpan': 2,
    }),
]
entries = {}
def insert(row):
    module = row['module']
    if module in entries:
        assert entries[module]['olean_sha256'] == row['olean_sha256'], module
        return
    entries[module] = row

for owner, commit, modules in source_modules:
    for module, attempt in modules.items():
        insert(bind(owner, commit, module, attempt))

height_manifest = height / 'environment/supplier-bindings.json'
assert height_manifest.read_bytes() == subprocess.check_output(
    [sys.executable, str(height / 'environment/pin.py')]), height_manifest
for row in json.loads(height_manifest.read_text())['suppliers']:
    insert({**row, **resolve(row['module'], row['olean_sha256'])})

span_manifest = span / 'environment/supplier-bindings.json'
for row in json.loads(span_manifest.read_text())['direct_selected_sources']:
    source = Path(row['source']['path'])
    receipt = Path(row['receipt']['path'])
    prefix = source.parents[1]
    attempt = int(receipt.stem.rsplit('-', 1)[1])
    entry = bind(prefix, row['revision'], row['module'], attempt)
    for field in ['source', 'receipt', 'olean']:
        label = 'object' if field == 'olean' else field
        assert row[label]['sha256'] == entry[f'{field}_sha256'], row['module']
    insert(entry)

# The calibration manifest is read-only. Its generator writes into its author's scope.
cal_manifest = cal / 'environment/ORIGINAL-BINDINGS.json'
cal_bindings = json.loads(cal_manifest.read_text())
for row in cal_bindings['bindings']:
    if row['module'] in entries:
        assert row['olean_sha256'] == entries[row['module']]['olean_sha256'], row['module']

name = 'Mathlib.Analysis.Calculus.ContDiff.Deriv'
relative = Path(*name.split('.')).with_suffix('.lean')
source = mathlib / relative
blob = subprocess.check_output(['git', '-C', str(mathlib), 'show', f'{mathlib_rev}:{relative}'])
assert sha(blob) == digest(source), source
cache = mathlib / '.lake/build/lib/lean' / relative.with_suffix('.olean')
insert({'module': name, 'commit': mathlib_rev, 'source': str(source),
        'source_sha256': digest(source), 'baseline_cache': str(cache), **resolve(name, digest(cache))})

print(json.dumps({'suppliers': list(entries.values()), 'upstream_manifests': [
    {'path': str(p), 'sha256': digest(p)} for p in [height_manifest, span_manifest, cal_manifest]
]}, indent=2))
