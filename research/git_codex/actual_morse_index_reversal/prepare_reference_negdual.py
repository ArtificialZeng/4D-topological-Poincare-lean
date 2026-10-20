"""Reuse reference leaf objects; compile only a genuinely missing unchanged NegDual.
No reference source/old-bank writes, no shell execution, no cache overwrite.
"""
from pathlib import Path
import hashlib, json, os, shutil, subprocess, time

p = Path(__file__).resolve().parent
e = json.loads((p / 'environment.json').read_text())
meta_path = p / 'REFERENCE_NEGDUAL.json'
meta = json.loads(meta_path.read_text())
source = Path(meta['source'])
sha = lambda path: hashlib.sha256(path.read_bytes()).hexdigest()
if sha(source) != meta['source_sha256']:
    raise SystemExit('Reference source differs from frozen hash; preserve and stop')
refroot = source.parents[4]
union = p / 'dependency_objects' / 'DifferentialGeometry'
old_union = Path('/Users/zeng/Lean4D-worktrees/codex/research/git_codex/actual_native_stage_inclusion_pi1/dependency_objects/DifferentialGeometry')
if not union.exists():
    shutil.copytree(old_union, union, symlinks=True)
out = union / 'Topology/Morse/Rearrangement/NegDual.olean'
out.parent.mkdir(parents=True, exist_ok=True)
if not out.parent.resolve().is_relative_to(p):
    raise SystemExit('Refuse object output outside this own scope')
if out.exists():
    if out.is_symlink() or sha(out) != meta['object_sha256']:
        raise SystemExit('Unexpected existing NegDual object; preserve and stop')
    print('Frozen reference source/object hashes match; no Lean process invoked')
else:
    # Source lives at refroot/DifferentialGeometry/Topology/Morse/Rearrangement/NegDual.lean.
    if source.relative_to(refroot).as_posix() != 'DifferentialGeometry/Topology/Morse/Rearrangement/NegDual.lean':
        raise SystemExit('Unexpected reference root')
    command = [e['lean'], '--root=' + str(refroot), str(source), '-o', str(out)]
    start = time.monotonic()
    result = subprocess.run(command, cwd=p, env=dict(os.environ, LEAN_PATH=e['LEAN_PATH']),
                            capture_output=True, text=True)
    stem = p / 'build' / 'ReferenceNegDual-replay'
    stem.parent.mkdir(exist_ok=True)
    stem.with_suffix('.txt').write_text(result.stdout + result.stderr)
    receipt = dict(command=command, source_sha256=sha(source), exit_code=result.returncode,
                   seconds=time.monotonic() - start, unchanged_reference_source=True)
    stem.with_suffix('.json').write_text(json.dumps(receipt, indent=2) + '\n')
    if result.returncode or 'warning:' in result.stdout + result.stderr:
        raise SystemExit('Reference build did not pass; actual diagnostics preserved')
    print('Built only missing unchanged NegDual; no other reference rebuild')
