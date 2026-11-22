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
common = root.parent / 'lead_h2_b2s7_original_common_regular_tube'
upper = worktrees / 'codex-3/research/git_codex/lead_h2_b2s7_original_calibrated_upper_profile'
lower = worktrees / 'integration/research/git_codex/lead_h2_b2s7_original_lower_axial_control'
paths = [Path(p) for p in json.loads((root / 'environment/environment.json').read_text())['LEAN_PATH'].split(':')]

common_commit = 'ec0709f9f98ad1a75903b084da222f07a4187997'
upper_commit = '2319addecbbbed82a4d9722039e86c83c832c868'
lower_commit = 'cb923d09c360b9385076e1ac4553ad4d85e4171b'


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


entries = []
for owner, commit, modules in [
    (common, common_commit, {
        'B2SCommonRegularTarget': 3, 'B2SCommonRegularOrbit': 4, 'B2SCommonRegularTube': 2,
        'B2SCommonRegularRead': 3, 'B2SCommonRegularField': 5,
    }),
    (upper, upper_commit, {
        'B2SProfileUpperRay': 1, 'B2SProfileSectionBounds': 2, 'B2SProfileUpperPotential': 1,
        'B2SOriginalUpperProfile': 1, 'B2SProfileLowerAxis': 1, 'B2SProfileCalibration': 1,
        'B2SUpperProfileScalar': 2,
    }),
    (lower, lower_commit, {
        'B2SOriginalLowerAxialDirection': 4, 'B2SOriginalLowerAxialLocus': 3,
    }),
]:
    entries.extend(bind(owner, commit, module, attempt) for module, attempt in modules.items())

common_manifest = common / 'environment/supplier-bindings.json'
assert common_manifest.read_bytes() == subprocess.check_output(
    [sys.executable, str(common / 'environment/pin.py')]), common_manifest
for old in json.loads(common_manifest.read_text())['suppliers']:
    entries.append({**old, **resolve(old['module'], old['olean_sha256'])})

print(json.dumps({'suppliers': entries, 'common_manifest': str(common_manifest),
                  'common_manifest_sha256': digest(common_manifest)}, indent=2))
