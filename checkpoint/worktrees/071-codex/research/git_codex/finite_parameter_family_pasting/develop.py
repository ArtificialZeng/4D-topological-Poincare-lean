"""Compile only the new local source; inherited caches remain read-only."""
from pathlib import Path
import json
import os
import subprocess
import sys
import time

w = Path(__file__).resolve().parent
root = w.parents[2]
prior = root / 'research/git_codex/time_pasting_prerequisite_review/evidence/environment.json'
config = json.loads(prior.read_text())
obj = w / 'development/objects'
obj.mkdir(parents=True, exist_ok=True)
logs = w / 'development'
attempt = len(list(logs.glob('compile-*.json'))) + 1
env = {k: v for k, v in os.environ.items() if k in {
    'PATH', 'HOME', 'USER', 'LOGNAME', 'TMPDIR', 'TMP', 'TEMP', 'LANG', 'LC_ALL', 'LC_CTYPE', 'TZ'}}
env['LEAN_PATH'] = str(obj) + os.pathsep + config['LEAN_PATH']
source = w / 'FiniteParameterFamilyPasting.lean'
command = [config['tool'], '-DautoImplicit=false', '-DmaxHeartbeats=8000000',
           '--root=' + str(w), str(source), '-o', str(obj / 'FiniteParameterFamilyPasting.olean')]
started = time.monotonic()
result = subprocess.run(command, cwd=w, env=env, capture_output=True, text=True, timeout=300)
log = result.stdout + result.stderr
(logs / ('compile-%03d.log' % attempt)).write_text(log)
(logs / ('compile-%03d.json' % attempt)).write_text(json.dumps({
    'command': command, 'exit_code': result.returncode, 'seconds': time.monotonic() - started,
    'source': str(source), 'log': log}, indent=2) + '\n')
print(log or 'whole-source 0 diagnostics')
sys.exit(result.returncode)
