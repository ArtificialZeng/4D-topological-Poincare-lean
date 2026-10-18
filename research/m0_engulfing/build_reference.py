"""Build only missing reference imports into this experiment's object directory.

Reference sources are read-only. A failed dependency is recorded, not replaced
by an axiom or admitted theorem. This is an interface experiment, not a release
build of the Poincare theorem.
"""
from pathlib import Path
import concurrent.futures
import hashlib
import json
import os
import re
import subprocess
import time

ROOT = Path(__file__).resolve().parents[2]
WORK = Path(__file__).resolve().parent
REF = ROOT / 'stable435/differential-geometry'
MATHLIB = ROOT / 'stable435/formal/.lake/packages/mathlib'
BIN = ROOT / 'toolchains/lean-4.35.0-darwin_aarch64/bin/lean'
OBJECTS = WORK / 'reference_objects'
LOGS = WORK / 'reference_logs'
OBJECTS.mkdir(exist_ok=True)
LOGS.mkdir(exist_ok=True)
ENV = os.environ.copy()
ENV.update(json.loads((ROOT / 'research/core_reembedding/family-development-environment.json').read_text()))
OLD_ROOTS = [Path(x) for x in ENV['LEAN_PATH'].split(':')]
# Lean resolves a package root before an individual module. An overlay therefore
# must expose the already-built files of that package as well as its new files.
# Symlinks only expose existing objects; reference source/object files are never
# opened for writing by this experiment.
for base in OLD_ROOTS:
    for package in ('DifferentialGeometry', 'Mathlib'):
        directory = base / package
        if not directory.is_dir():
            continue
        for existing in directory.rglob('*'):
            if existing.is_file():
                link = OBJECTS / existing.relative_to(base)
                if not link.exists():
                    link.parent.mkdir(parents=True, exist_ok=True)
                    link.symlink_to(existing)
ENV['LEAN_PATH'] = str(OBJECTS) + ':' + ENV['LEAN_PATH']
(WORK / 'environment.json').write_text(json.dumps({'LEAN_PATH': ENV['LEAN_PATH']}, indent=2))
TARGETS = [
    'DifferentialGeometry.Topology.Engulfing.Newman.Membrane.NewmanLocalAttachment',
    'DifferentialGeometry.Topology.Engulfing.ConnellFromNewman',
    'DifferentialGeometry.Topology.Engulfing.Simplex.Columns.ExceptionalIntersection',
]
nodes = {}

def path_of(module, suffix):
    return Path(*module.split('.')).with_suffix(suffix)

def discover(module):
    if module in nodes:
        return
    if any((base / path_of(module, '.olean')).exists() for base in OLD_ROOTS):
        return
    source_root = MATHLIB if module.startswith('Mathlib.') else REF
    source = source_root / path_of(module, '.lean')
    if not source.exists():
        raise RuntimeError('No source or compiled import: ' + module)
    content = source.read_text()
    imports = re.findall(r'^(?:public |private )?import\s+(\S+)', content, re.M)
    nodes[module] = {'source': str(source), 'source_root': str(source_root), 'imports': imports,
                     'sha256': hashlib.sha256(source.read_bytes()).hexdigest()}
    for dep in imports:
        discover(dep)

for module in TARGETS:
    discover(module)

def compile_one(module):
    node = nodes[module]
    dest = OBJECTS / path_of(module, '.olean')
    dest.parent.mkdir(parents=True, exist_ok=True)
    start = time.monotonic()
    proc = subprocess.run([str(BIN), '--root=' + node['source_root'], node['source'], '-o', str(dest)],
                          cwd=ROOT / 'stable435/formal', env=ENV, capture_output=True, text=True)
    log = LOGS / (module + '.log')
    log.write_text(proc.stdout + proc.stderr)
    return {'exit_code': proc.returncode, 'log': str(log),
            'seconds': round(time.monotonic() - start, 2),
            'source_unchanged': hashlib.sha256(Path(node['source']).read_bytes()).hexdigest() == node['sha256']}

done = {}
pending = set(nodes)
running = {}
print('Missing reference modules:', len(nodes), flush=True)
with concurrent.futures.ThreadPoolExecutor(max_workers=4) as pool:
    while pending or running:
        failed = [m for m in pending if any(d in done and done[d]['exit_code'] != 0
                                           for d in nodes[m]['imports'])]
        for m in failed:
            done[m] = {'exit_code': -1, 'blocked_by': [d for d in nodes[m]['imports']
                            if d in done and done[d]['exit_code'] != 0]}
            pending.remove(m)
        ready = sorted(m for m in pending if all(d not in nodes or d in done
                                                for d in nodes[m]['imports']))
        for m in ready[:4-len(running)]:
            pending.remove(m)
            running[pool.submit(compile_one, m)] = m
        if not running:
            if pending:
                continue
            break
        completed, _ = concurrent.futures.wait(running, return_when=concurrent.futures.FIRST_COMPLETED)
        for future in completed:
            m = running.pop(future)
            done[m] = future.result()
            print(done[m]['exit_code'], m, flush=True)
        (WORK / 'reference-build.json').write_text(json.dumps({'targets': TARGETS, 'sources': nodes, 'results': done}, indent=2))
(WORK / 'reference-build.json').write_text(json.dumps({'targets': TARGETS, 'sources': nodes, 'results': done}, indent=2))
print('Successful:', sum(v['exit_code'] == 0 for v in done.values()),
      'failed:', sum(v['exit_code'] > 0 for v in done.values()),
      'blocked:', sum(v['exit_code'] < 0 for v in done.values()), flush=True)
