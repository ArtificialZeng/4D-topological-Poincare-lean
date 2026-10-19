"""Compile real owning-worktree source, with canonical-only inherited caches."""
from pathlib import Path
import hashlib
import json
import os
import subprocess
import sys
import time

W = Path(__file__).resolve().parent
ROOT = W.parents[2]
cfg = json.loads((ROOT / 'coord/LOCAL_ENVIRONMENT.json').read_text())
old = Path(cfg['legacy_root'])
tool = Path(cfg['lean'])
source = W / 'UniformParameterTimeFactorization.lean'
development = W / 'development'
development.mkdir(exist_ok=True)
attempt = development / ('attempt-%03d' % (len(list(development.glob('attempt-*'))) + 1))
attempt.mkdir()
objects = attempt / 'objects'
objects.mkdir()
paths = [tool.parent.parent / 'lib/lean', old / 'stable435/formal/.lake/build/lib/lean',
         old / 'stable435/differential-geometry/.lake/build/lib/lean']
paths += [p / '.lake/build/lib/lean' for p in sorted((old / 'stable435/formal/.lake/packages').iterdir()) if p.is_dir()]
assert all(not (p / (source.stem + '.olean')).exists() for p in paths)
safe = {'PATH', 'HOME', 'USER', 'LOGNAME', 'TMPDIR', 'TMP', 'TEMP', 'LANG', 'LC_ALL', 'LC_CTYPE', 'TZ'}
env = {k: v for k, v in os.environ.items() if k in safe}
env['LEAN_PATH'] = os.pathsep.join(map(str, [objects, *paths]))
version = subprocess.check_output([str(tool), '--version'], env=env, text=True).strip()
assert 'version 4.35.0,' in version
payload = source.read_bytes()
(attempt / 'source.snapshot').write_bytes(payload)
command = [str(tool), '-DautoImplicit=false', '-DmaxHeartbeats=8000000',
           '--root=' + str(W), str(source), '-o', str(objects / (source.stem + '.olean'))]
started = time.monotonic()
result = subprocess.run(command, cwd=W, env=env, capture_output=True, text=True, timeout=600)
log = result.stdout + result.stderr
(attempt / 'compiler.log').write_text(log)
(attempt / 'run.json').write_text(json.dumps(dict(command=command, exit_code=result.returncode,
    source_sha256=hashlib.sha256(payload).hexdigest(), source_unchanged=payload == source.read_bytes(),
    LEAN_PATH=env['LEAN_PATH'], tool_version=version, seconds=time.monotonic() - started), indent=2) + '\n')
print(log, end='')
print('ATTEMPT', attempt.name, 'EXIT', result.returncode, flush=True)
sys.exit(result.returncode)
