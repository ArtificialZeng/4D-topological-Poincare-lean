"""Whole-source development compile against the exact frozen p3 geometry body."""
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
G = W.parent / 'three_handle_geometry'
read = lambda p: json.loads(Path(p).read_text())
sha = lambda p: hashlib.sha256(Path(p).read_bytes()).hexdigest()
frozen = read(G / 'SOURCE_FREEZE.json')['sources']['ThreeHandleGeometry']
assert sha(frozen['source']) == frozen['sha256'] == '807ee67f468a6c7e2ad9bd748b681d6b52d3f544c35b13d992011091fab37651'
base = read(G / 'development/environment.json')
paths = list(dict.fromkeys(map(Path, base['LEAN_PATH'].split(':'))))
assert all(not (p / 'ThreeHandleCollarCompression.olean').exists() for p in paths)
out = W / 'development'
obj = out / 'objects'
obj.mkdir(parents=True, exist_ok=True)
config = dict(base, cwd=str(W), LEAN_PATH=':'.join(map(str, [obj, *paths])),
    scope='Development actual p3 collar compression, exact Side3/Free1 geometry; author geometry fresh gate pending')
(out / 'environment.json').write_text(json.dumps(config, indent=2) + '\n')
source = W / 'ThreeHandleCollarCompression.lean'
env = {k: v for k, v in os.environ.items() if k in {
    'PATH', 'HOME', 'USER', 'LOGNAME', 'TMPDIR', 'TMP', 'TEMP', 'LANG', 'LC_ALL', 'LC_CTYPE', 'TZ'}}
env.update(LEAN_PATH=config['LEAN_PATH'], PYTHONDONTWRITEBYTECODE='1')
attempt = len(list(out.glob('compile-*.json'))) + 1
command = [config['tool'], '-DautoImplicit=false', '-DmaxHeartbeats=4000000',
    '--root=' + str(W), str(source), '-o', str(obj / 'ThreeHandleCollarCompression.olean')]
started = time.monotonic()
p = subprocess.run(command, cwd=W, env=env, capture_output=True, text=True, timeout=300)
log = p.stdout + p.stderr
(out / ('compile-%03d.log' % attempt)).write_text(log)
(out / ('compile-%03d.json' % attempt)).write_text(json.dumps({
    'at': datetime.now(timezone.utc).isoformat(), 'command': command, 'exit_code': p.returncode,
    'seconds': time.monotonic() - started, 'source_sha256': sha(source),
    'p3_geometry_source_sha256': frozen['sha256'],
    'p3_geometry_development_object_sha256': sha(G / 'development/objects/ThreeHandleGeometry.olean'),
    'diagnostics': log}, indent=2) + '\n')
print(log or 'Complete p3 compression source: zero diagnostics', flush=True)
sys.exit(p.returncode)
