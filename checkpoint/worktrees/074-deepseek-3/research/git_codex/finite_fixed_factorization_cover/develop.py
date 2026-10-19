"""Compile the actual new source with the accepted flat local-factorization cache."""
from pathlib import Path
import json
import os
import subprocess
import sys
import time

w = Path(__file__).resolve().parent
root = w.parents[2]
local = json.loads((root / 'coord/LOCAL_ENVIRONMENT.json').read_text())
prior = Path(local['legacy_root']) / 'research/parallel_codex/local_regular_ambient_factorization_review'
config = json.loads((prior / 'evidence/environment.json').read_text())
obj = w / 'development/objects'
obj.mkdir(parents=True, exist_ok=True)
attempt = len(list((w / 'development').glob('compile-*.json'))) + 1
env = {k: v for k, v in os.environ.items() if k in {
    'PATH', 'HOME', 'USER', 'LOGNAME', 'TMPDIR', 'TMP', 'TEMP', 'LANG', 'LC_ALL', 'LC_CTYPE', 'TZ'}}
env['LEAN_PATH'] = str(obj) + os.pathsep + config['LEAN_PATH']
source = w / 'FiniteFixedFactorizationCover.lean'
command = [local['lean'], '-DautoImplicit=false', '-DmaxHeartbeats=8000000',
           '--root=' + str(w), str(source), '-o', str(obj / 'FiniteFixedFactorizationCover.olean')]
start = time.monotonic()
run = subprocess.run(command, cwd=w, env=env, capture_output=True, text=True, timeout=300)
log = run.stdout + run.stderr
(w / ('development/compile-%03d.log' % attempt)).write_text(log)
(w / ('development/compile-%03d.json' % attempt)).write_text(json.dumps({
    'command': command, 'exit_code': run.returncode, 'seconds': time.monotonic() - start,
    'source': str(source), 'log': log}, indent=2) + '\n')
print(log or 'whole source 0 diagnostics')
sys.exit(run.returncode)
