#!/usr/bin/env python3
"""Bind the author objects and extract the pure Euclidean lift from the pinned source."""
import hashlib
import json
from pathlib import Path
import subprocess

root = Path(__file__).resolve().parent.parent
prior = root.parent / 'lead_h2_b2s8_original_return_state/environment'
author = Path('/Users/zeng/Lean4D-worktrees/codex/research/git_codex/native_relative_critical_swap')
dg = Path('/Users/zeng/.codex/.chatgpt-projects/g-p-6ad1415d97d4819196422fe58fd19182/stable435/differential-geometry')
commit = 'fd2f07fba4c6c102ba626c59153ad98da8f0d442'
rel = 'DifferentialGeometry/Topology/Morse/Cancellation/Crossing/CrossFieldLift.lean'

def read_json(path):
    return json.loads(path.read_text())

def digest(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()

def write_json(name, data):
    (root / 'environment' / name).write_text(json.dumps(data, indent=2) + '\n')

cfg = read_json(prior / 'environment.json')
overlay = Path(cfg['LEAN_PATH'].split(':')[1])
cfg['LEAN_PATH'] = ':'.join(map(str, (root / 'objects', overlay)))
write_json('environment.json', cfg)
manifest = read_json(prior / 'ORIGINAL-BINDINGS.json')
for ref in (prior / 'environment.json', prior / 'ORIGINAL-BINDINGS.json', author / 'environment.json'):
    manifest['author_environments'].append(dict(path=str(ref), sha256=digest(ref)))
for name, attempt in (('NativeRegularFlowDomain', 3), ('NativeGradientFlowLaws', 3),
                      ('NativeGradientRegularTransport', 5)):
    source = author / (name + '.lean')
    olean = overlay / (name + '.olean')
    receipt = author / 'build' / f'{name}-{attempt:03d}.json'
    r = read_json(receipt)
    assert r['exit_code'] == 0 and r['source_sha256'] == r['source_sha256_after'] == digest(source)
    assert str(source) in r['command'] and r['command'][0] == cfg['lean']
    assert olean.resolve() == author / 'objects' / (name + '.olean')
    assert r['command'][-2:] == ['-o', str(olean.resolve())]
    manifest['bindings'].append(dict(module=name, source=str(source), source_sha256=digest(source),
        olean=str(olean), olean_sha256=digest(olean), resolved_olean=str(olean.resolve()),
        receipt=str(receipt), receipt_sha256=digest(receipt)))
source_path = dg / rel
committed = subprocess.check_output(['git', '-C', str(dg), 'show', f'{commit}:{rel}'])
assert committed == source_path.read_bytes()
port = b''.join(committed.splitlines(keepends=True)[23:271])
assert port.startswith(b'def liftScale ') and port.endswith(b'end ModelLift\n')
header = b'''import DifferentialGeometry.Topology.Morse.Strip.Foundations.ModelField

set_option autoImplicit false

open Set Filter
open scoped Manifold ContDiff _root_.Topology RealInnerProductSpace

noncomputable section
namespace Poincare4D.B2S.UpperModel

open DifferentialGeometry DifferentialGeometry.Topology
open DifferentialGeometry.Topology.Morse.CellAttachment (morseNorm morseNormalForm negPart posPart recombine)

variable {n : `N}

'''.replace(b'`N', 'ℕ'.encode())
port_path = root / 'source/B2SUpperModelLift.lean'
port_path.write_bytes(header + port + b'\nend Poincare4D.B2S.UpperModel\n')
manifest['euclidean_port'] = dict(source=str(source_path), source_sha256=digest(source_path),
    commit=commit, first_line=24, last_line=271, body_sha256=hashlib.sha256(port).hexdigest(),
    local_source=str(port_path), local_source_sha256=digest(port_path))
write_json('ORIGINAL-BINDINGS.json', manifest)
