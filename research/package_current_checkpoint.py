"""Freeze and package the current verified baseline and labelled research.

Does not modify previous checkpoints, reference originals, or canonical code.
The current handoff metadata is supplied separately and checked against the
saved canonical verification record before copying or creating an archive.
"""
from pathlib import Path
from zoneinfo import ZoneInfo
import datetime
import hashlib
import json
import os
import shutil
import subprocess
import zipfile

root = Path(__file__).resolve().parents[1]
sha = lambda p: hashlib.sha256(p.read_bytes()).hexdigest()
main = json.loads((root / 'research/build435stable/main-verification.json').read_text())
assert main['verification_passed'] and not main['full_original_theorem_proved']
assert all(sha(root / p) == h for p, h in main['sources'].items())
manifest = json.loads((root / 'research/current-handoff.json').read_text())
assert manifest['canonical']['local_modules'] == main['module_count']
assert manifest['canonical']['queries'] == main['axiom_check_count']
reuse = json.loads((root / 'research/reference-reuse/current-reuse.json').read_text())
assert reuse['formal_modules'] == main['module_count']
now = datetime.datetime.now(ZoneInfo('Asia/Shanghai'))
stage = root / 'exports' / ('poincare4d-checkpoint-' + now.strftime('%Y%m%d-%H%M%S'))
stage.mkdir(parents=True, exist_ok=False)
copied_hashes = {}

def copy(p):
    rel = p.relative_to(root)
    dest = stage / rel
    dest.parent.mkdir(parents=True, exist_ok=True)
    content = p.read_bytes()
    dest.write_bytes(content)
    copied_hashes[str(rel)] = hashlib.sha256(content).hexdigest()

def walk(base, skip):
    for cur, ds, fs in os.walk(base):
        ds[:] = [d for d in ds if d not in skip and not d.startswith('objects')]
        for name in fs:
            p = Path(cur) / name
            if p.is_file() and not p.is_symlink():
                yield p

for p in walk(root / 'stable435/formal', {'.lake', '.git', '__pycache__'}):
    if p.suffix in {'.lean', '.toml', '.json', '.md', '.txt', '.yml', '.yaml'} or p.name in {'lean-toolchain', 'LICENSE', 'LICENSE.txt'}:
        copy(p)
for mod in reuse['reference_modules']:
    copy(root / 'stable435/differential-geometry' / Path(*mod.split('.')).with_suffix('.lean'))
for n in ['lakefile.toml', 'lake-manifest.json', 'lean-toolchain', 'LICENSE', 'LICENSE.md', 'README.md']:
    p = root / 'stable435/differential-geometry' / n
    if p.exists():
        copy(p)
aggregate = stage / 'stable435/differential-geometry/DifferentialGeometry.lean'
aggregate.write_text('-- Export aggregate of the canonical dependency closure.\n' +
                     ''.join('import ' + m + '\n' for m in sorted(reuse['reference_modules'])))
omitted = []
recent = ('dumbbell_', 'connelly_', 'two_sided_', 'sphere_tube_side', 'cut_fold_boundary',
          'exterior_local', 'periodic_tube_side', 'standard_', 'long_cylinder_',
          'square_three_side_', 'slice_fold_', 'triangular_', 'claude_',
          'recognition_reduction', 'compact_cell_refinement',
          'compact_engulfing_endpoint', 'core_casson_target')
for p in walk(root / 'research', {'.git', '.lake', '__pycache__', 'checkpoints', 'PoincareConjecture', 'node_modules'}):
    rel = p.relative_to(root / 'research')
    if p.suffix not in {'.lean', '.py', '.json', '.md', '.txt', '.log', '.patch', '.diff', '.toml', '.yaml', '.yml'}:
        continue
    if p.suffix == '.json' and p.stat().st_size > 131072 and not rel.parts[0].startswith(recent) and rel.parts[0] not in {'build435stable', 'reference-reuse'}:
        omitted.append(str(p.relative_to(root)))
        continue
    copy(p)
for p in walk(root / 'analysis', {'.git', '.lake', '__pycache__', 'node_modules'}):
    if p.suffix in {'.lean', '.py', '.json', '.md', '.txt', '.log', '.patch', '.toml', '.yaml', '.yml'}:
        copy(p)
for n in ['STATUS.md', 'checkpoint.md', 'problem.md', 'source.md', 'AGENTS.md']:
    p = root / n
    if p.exists():
        copy(p)
for p, h in main['sources'].items():
    copy(root / p)
    assert sha(stage / p) == h
# Require a coherent snapshot: changes during copying cause a failure, never a
# misleading "integrity verified" label. Keep the staging directory to inspect.
assert all(sha(root / p) == h for p, h in copied_hashes.items())
shutil.copy2(root / 'research/checkpoint-consultation.md', stage / 'CLAUDE_核心问题.md')
shutil.copy2(root / 'research/current-handoff-intro.md', stage / 'START_HERE_交接说明.md')
(stage / 'tools').mkdir(exist_ok=True)
shutil.copy2(root / 'research/verify_checkpoint_bundle.py', stage / 'tools/verify_bundle.py')
manifest.update(created_local=now.isoformat(), omitted_large_historical_records=omitted,
                fresh_rebuild_of_export_performed=False,
                reference_closure_modules=len(reuse['reference_modules']))
(stage / 'HANDOFF_MANIFEST.json').write_text(json.dumps(manifest, ensure_ascii=False, indent=2) + '\n')
hashes = {str(p.relative_to(stage)): sha(p) for p in sorted(stage.rglob('*')) if p.is_file()}
(stage / 'SHA256SUMS.json').write_text(json.dumps(hashes, ensure_ascii=False, indent=2) + '\n')
subprocess.run(['python3', str(stage / 'tools/verify_bundle.py')], check=True)
archive = stage.with_suffix('.zip')
with zipfile.ZipFile(archive, 'w', zipfile.ZIP_DEFLATED, compresslevel=9) as z:
    for p in sorted(stage.rglob('*')):
        if p.is_file():
            z.write(p, arcname=str(Path(stage.name) / p.relative_to(stage)))
with zipfile.ZipFile(archive) as z:
    assert z.testzip() is None
    for name, digest in hashes.items():
        assert hashlib.sha256(z.read(stage.name + '/' + name)).hexdigest() == digest
record = dict(archive=str(archive), bytes=archive.stat().st_size, sha256=sha(archive),
              payload_files=len(hashes), integrity_verified=True,
              canonical_modules=main['module_count'], canonical_queries=main['axiom_check_count'],
              original_theorem_complete=False)
(root / 'exports/latest-checkpoint.json').write_text(json.dumps(record, ensure_ascii=False, indent=2) + '\n')
archive.with_suffix('.zip.sha256').write_text(record['sha256'] + '  ' + archive.name + '\n')
print(json.dumps(record, ensure_ascii=False, indent=2))
