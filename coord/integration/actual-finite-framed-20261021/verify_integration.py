#!/usr/bin/env python3
"""Scoped integration check; reuse fixed dependency objects, never rebuild them.

This compiles the actual integrated terminal sources into a NEW local bank.
It is not an author run, a clean full-project build, or a proof of Poincare.
"""
import datetime
import hashlib
import json
import os
from pathlib import Path
import subprocess

ROOT = Path('/Users/zeng/Lean4D-worktrees/integration')
HERE = Path(__file__).resolve().parent
OUT = HERE / 'verification'
OUT.mkdir(exist_ok=True)
(OUT / 'objects').mkdir(exist_ok=True)
base_path = Path('/Users/zeng/Lean4D-worktrees/codex/research/git_codex/target_window_signed_quadrant_pasting/environment/environment.json')
base = json.loads(base_path.read_text())
environment = os.environ.copy()
environment['LEAN_PATH'] = ':'.join([
    str(OUT / 'objects'),
    '/Users/zeng/Lean4D-worktrees/codex/research/git_codex/actual_finite_framed_assembly/objects',
    '/Users/zeng/Lean4D-worktrees/claude/research/git_claude/depth_design/objects',
    '/Users/zeng/Lean4D-worktrees/claude/research/git_claude/multichild_framed/objects',
    '/Users/zeng/Lean4D-worktrees/claude/research/git_claude/multichild_framed/mathlib-objects',
    '/Users/zeng/Lean4D-worktrees/deepseek-4/research/git_deepseek/DS-165-actual-bidisk-boundary-extension/objects',
    base['LEAN_PATH'],
])
for key in ('LEAN_SYSROOT', 'LEAN_SRC_PATH'):
    environment.pop(key, None)
digest = lambda p: hashlib.sha256(p.read_bytes()).hexdigest()
version = subprocess.check_output([base['lean'], '--version'], text=True).strip()
assert '4.35.0' in version, version
sources = [
    ROOT / 'research/git_codex/actual_finite_framed_assembly/source/ActualWholeFiniteFramedHandle.lean',
    ROOT / 'research/git_claude/depth_design/DepthRootLift.lean',
]
probe = OUT / 'IntegratedFiniteTerminals.lean'
probe.write_text('''import ActualWholeFiniteFramedHandle
import DepthRootLift
#check @Poincare4D.ActualFiniteFramedAssembly.actualFiniteFilledFramed
#check @Poincare4D.ActualDepthDesign.rootDepthDesign
#print axioms Poincare4D.ActualFiniteFramedAssembly.actualFiniteFilledFramed
#print axioms Poincare4D.ActualDepthDesign.rootDepthDesign
''')
sources.append(probe)
receipts = []
for source in sources:
    stem = source.stem
    attempt = len(list(OUT.glob(stem + '-*.json'))) + 1
    label = stem + '-' + str(attempt).zfill(3)
    before = digest(source)
    command = [base['lean'], '-DautoImplicit=false', '-DmaxHeartbeats=8000000',
               '--root=' + str(source.parent), str(source), '-o', str(OUT / 'objects' / (stem + '.olean'))]
    started = datetime.datetime.now(datetime.timezone.utc).isoformat()
    result = subprocess.run(command, cwd=ROOT, env=environment, text=True,
                            stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
    log = OUT / (label + '.log')
    log.write_text(result.stdout)
    receipt = dict(kind='ROOT_SCOPED_INTEGRATION_VERIFICATION_NOT_AUTHOR_RUN',
                   source=str(source), source_sha256=before,
                   source_sha256_after=digest(source), command=command, cwd=str(ROOT),
                   started_at=started, finished_at=datetime.datetime.now(datetime.timezone.utc).isoformat(),
                   exit_code=result.returncode, log_path=str(log), log_sha256=digest(log))
    (OUT / (label + '.json')).write_text(json.dumps(receipt, indent=2) + '\n')
    receipts.append(receipt)
    print(stem, 'exit', result.returncode, flush=True)
    assert before == digest(source), 'Integrated source changed during verification'
    assert result.returncode == 0, result.stdout[:1000] + '\nFull diagnostics retained in ' + str(log)
    assert 'sorryAx' not in result.stdout and "declaration uses 'sorry'" not in result.stdout
(OUT / 'result.json').write_text(json.dumps(dict(
    compiler=version, reused_dependency_environment=str(base_path),
    LEAN_PATH=environment['LEAN_PATH'], receipts=receipts,
    dependency_rebuild=False, author_worktree_write=False,
    full_clean_build=False, original_theorem_complete=False), indent=2) + '\n')
