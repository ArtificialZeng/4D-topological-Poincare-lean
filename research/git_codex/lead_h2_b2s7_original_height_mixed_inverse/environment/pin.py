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
mixed = root.parent / 'lead_h2_b2s7_original_mixed_projection_derivative'
upper_model = worktrees / 'codex-3/research/git_codex/lead_h2_b2s7_original_upper_transverse_potential'
paths = [Path(p) for p in json.loads((root / 'environment/environment.json').read_text())['LEAN_PATH'].split(':')]

mixed_commit = 'c80431ab45addea788c993fbbe718ef8ecaa86ea'
upper_model_commit = '431f198761c95db792ffa35d5674eba62f8ec733'
mathlib_commit = '56a005855ea17e0b0958f73ec801ae140b0a1679'
toolchain = Path(json.loads((root / 'environment/environment.json').read_text())['lean'])
mathlib = toolchain.parents[3] / 'stable435/formal/.lake/packages/mathlib'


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
    assert r['source_sha256'] == r.get('source_sha256_after', source_hash) == source_hash, receipt
    assert digest(Path(r['source_snapshot'])) == source_hash, receipt
    assert digest(Path(r['olean_path'])) == r['olean_sha256'], receipt
    return {'module': module, 'source': str(source), 'source_sha256': source_hash,
            'commit': commit, 'commit_path': commit_path, 'receipt': str(receipt),
            'receipt_sha256': digest(receipt), **resolve(module, r['olean_sha256'])}


mixed_modules = {
    'B2SOriginalMixedTarget': 1, 'B2SOriginalMixedLift': 5, 'B2SOriginalMixedFlow': 5,
    'B2SOriginalMixedChain': 3, 'B2SOriginalMixedRank': 3, 'B2SOriginalMixedSpan': 3,
}
entries = [bind(mixed, mixed_commit, name, attempt) for name, attempt in mixed_modules.items()]
entries.append(bind(upper_model, upper_model_commit, 'B2SUpperTransverseModel', 1))
mixed_manifest = mixed / 'environment/supplier-bindings.json'
assert mixed_manifest.read_bytes() == subprocess.check_output(
    [sys.executable, str(mixed / 'environment/pin.py')]), mixed_manifest
for old in json.loads(mixed_manifest.read_text())['suppliers']:
    entries.append({**old, **resolve(old['module'], old['olean_sha256'])})

for name in [
    'Mathlib.Geometry.Manifold.LocalDiffeomorph',
    'Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff',
    'Mathlib.Analysis.Calculus.ContDiff.RCLike',
    'Mathlib.Analysis.Normed.Operator.BoundedLinearMaps',
]:
    relative = Path(*name.split('.')).with_suffix('.lean')
    source = mathlib / relative
    blob = subprocess.check_output(['git', '-C', str(mathlib), 'show', f'{mathlib_commit}:{relative}'])
    assert sha(blob) == digest(source), source
    cache = mathlib / '.lake/build/lib/lean' / relative.with_suffix('.olean')
    entries.append({'module': name, 'commit': mathlib_commit, 'source': str(source),
                    'source_sha256': digest(source), 'baseline_cache': str(cache),
                    **resolve(name, digest(cache))})

print(json.dumps({'suppliers': entries, 'mixed_manifest': str(mixed_manifest),
                  'mixed_manifest_sha256': digest(mixed_manifest)}, indent=2))
