#!/usr/bin/env python3
"""Bind selected supplier modules to their actual sources and successful receipts."""
import hashlib
import json
from pathlib import Path
import subprocess

root = Path(__file__).resolve().parents[1]
worktree = root.parents[2]
worktrees = worktree.parent
config = json.loads((root / 'environment/environment.json').read_text())
paths = [Path(p) for p in config['LEAN_PATH'].split(':')]
native = worktrees / 'codex/research/git_codex/native_relative_critical_swap'
dg = Path(config['lean']).parents[3] / 'stable435/differential-geometry'
swept = root.parent / 'lead_h2_b2s7_original_swept_clearance'
orbit = root.parent / 'lead_h2_b2s7_protected_collar_obstruction'
original = worktrees / 'codex/research/git_codex/lead_h2_b2_spike'
lower = worktrees / 'codex/research/git_codex/native_single_target_lowering'
positive = worktrees / 'deepseek-4/research/git_deepseek/DS-179-native-positive-time-change'
time_commit = '4daf9fb9e42037a996fcce0d9dd79f02ce10cbe8'
swept_commit = '96eddfbcc6b15fd0f3b9f75aa7bbd29c2a4dc77b'
orbit_commit = 'a1f5945c92ced74efbe770326e8b355c62318691'
original_commit = '1cca3d4883e41301dd4d890642d01b614a230ac2'
native_commit = '4852636ff04237b0797f7ca9b058712eaa1f99bf'
dg_commit = 'fd2f07fba4c6c102ba626c59153ad98da8f0d442'
transv = 'DifferentialGeometry.Topology.Morse.Rearrangement.Transversality'
model = 'DifferentialGeometry.Topology.Morse.Strip.Foundations.ModelField'

def digest(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()

def sha_bytes(data):
    return hashlib.sha256(data).hexdigest()

def git_blob(repo, commit, name):
    return subprocess.check_output(['git', '-C', str(repo), 'show', commit + ':' + str(name)])

def bind(module, source, receipt, repo=None, commit=None, rel=None):
    record = json.loads(receipt.read_text())
    path = Path(*module.split('.')).with_suffix('.olean')
    resolved = next(base / path for base in paths if (base / path).is_file())
    author_obj = Path(record.get('olean_path', record['command'][-1]))
    assert record['exit_code'] == 0, receipt
    assert record['source_sha256'] == digest(source), source
    assert record.get('source_sha256_after', digest(source)) == digest(source), receipt
    assert digest(resolved) == digest(author_obj) == record.get('olean_sha256', digest(author_obj)), resolved
    if repo is not None:
        assert digest(source) == sha_bytes(git_blob(repo, commit, rel)), source
    return {
        'module': module, 'source': str(source), 'source_sha256': digest(source),
        'object': str(resolved), 'olean_sha256': digest(resolved),
        'author_object': str(author_obj), 'receipt': str(receipt),
        'receipt_sha256': digest(receipt), 'commit': commit, 'commit_path': str(rel) if rel else None,
    }

def project(module, author, receipt, commit, prefix='source'):
    path = Path(prefix) / (module + '.lean')
    return bind(module, author / path, author / 'build' / receipt, worktree, commit,
        author.relative_to(author.parents[2]) / path)

transv_path = Path(*transv.split('.')).with_suffix('.lean')
model_path = Path(*model.split('.')).with_suffix('.lean')
result = [
    project('B2SData', original, 'B2SData-003.json', original_commit),
    project('B2SStatements', original, 'B2SStatements-001.json', original_commit),
    project('B2SCollarCrossingOrbit', orbit, 'B2SCollarCrossingOrbit-003.json', orbit_commit),
    project('B2SSweptClearance', swept, 'B2SSweptClearance-002.json', swept_commit),
    project('NativePositiveTimeChange', positive, 'NativePositiveTimeChange-003.json', time_commit),
    project('NativeLoweringFlowTransport', lower, 'NativeLoweringFlowTransport-002.json', time_commit),
    project('NativeRelativeGradientFlow', native, 'NativeRelativeGradientFlow-002.json', native_commit, ''),
    bind(transv, dg / transv_path, native / 'build/Reference-Transversality.json',
        dg, dg_commit, transv_path),
    bind(model, native / 'reference_compat' / model_path, native / 'build/Reference-ModelField-Compat.json'),
]
print(json.dumps(result, indent=2))
