"""Compile only the new adapter; all inherited sources/objects stay read-only."""
from datetime import datetime, timezone
import hashlib
import json
import os
from pathlib import Path
import subprocess
import sys
import time

W = Path(__file__).resolve().parent
ROOT = W.parents[2]
GEN = Path('/Users/zeng/Lean4D-worktrees/auto-codex-3')
A = GEN / 'research/git_codex/generic_regular_factorization'
PEER = ROOT / 'research/git_codex/two_handle_geometry_peer'
read = lambda p: json.loads(Path(p).read_text())
sha = lambda p: hashlib.sha256(Path(p).read_bytes()).hexdigest()
frozen_path = GEN / 'coord/milestones/CX102-TARGET-FACTORIZATION/FROZEN_RECEIPT.json'
assert sha(frozen_path) == 'db3100691eb8bed21b215488a75bc7391e1ed2d18f534bd64f559984fd66a1b5'
frozen = read(frozen_path)
for p, expected in frozen['files'].items():
    assert sha(GEN / p) == expected, p
gate = read(GEN / (frozen['final_gate'] + '/verification.json'))
for p, expected in gate['target_object_hashes'].items():
    assert sha(GEN / p) == expected, p
geo = read(PEER / 'FINAL_FREEZE.json')
for p, entry in geo['files'].items():
    assert sha(PEER / p) == entry['sha256'], p
geov = read(PEER / 'evidence/verification.json')
for p, expected in geov['sources'].items():
    assert sha(p) == expected, p
out = W / 'development'
obj = out / 'objects'
obj.mkdir(parents=True, exist_ok=True)
base = read(A / 'environment.json')
genobj = Path(gate['objects'])
paths = list(dict.fromkeys([genobj, PEER / 'evidence/objects', *map(Path, base['LEAN_PATH'].split(':'))]))
assert all(not (p / 'TwoHandleFiniteCharts.olean').exists() for p in paths)
config = dict(base, cwd=str(W), LEAN_PATH=':'.join(map(str, [obj, *paths])),
    scope='AUTHOR development new p2 finite charts; generic AUTHOR37 pending opposite review; p2 root nonauthor peer82')
(out / 'environment.json').write_text(json.dumps(config, indent=2) + '\n')
env = {k: v for k, v in os.environ.items() if k in {
    'PATH', 'HOME', 'USER', 'LOGNAME', 'TMPDIR', 'TMP', 'TEMP', 'LANG', 'LC_ALL', 'LC_CTYPE', 'TZ'}}
env['LEAN_PATH'] = config['LEAN_PATH']
env['PYTHONDONTWRITEBYTECODE'] = '1'
source = W / 'TwoHandleFiniteCharts.lean'
attempt = len(list(out.glob('compile-*.json'))) + 1
command = [config['tool'], '-DautoImplicit=false', '-DmaxHeartbeats=4000000',
    '--root=' + str(W), str(source), '-o', str(obj / 'TwoHandleFiniteCharts.olean')]
start = time.monotonic()
run = subprocess.run(command, cwd=W, env=env, capture_output=True, text=True, timeout=300)
log = run.stdout + run.stderr
(out / ('compile-%03d.log' % attempt)).write_text(log)
(out / ('compile-%03d.json' % attempt)).write_text(json.dumps({
    'recorded_utc': datetime.now(timezone.utc).isoformat(), 'command': command,
    'exit_code': run.returncode, 'seconds': time.monotonic() - start,
    'source_sha256': sha(source), 'diagnostics': log}, indent=2) + '\n')
print(log or 'Complete source: zero diagnostics', flush=True)
sys.exit(run.returncode)
