import hashlib
import json
import os
from pathlib import Path
import subprocess
import sys
import time

p = Path(__file__).resolve().parent
e = json.loads((p / 'environment.json').read_text())
module = sys.argv[1]
source = p / (module + '.lean')
attempt = 1
while (p / 'build' / f'{module}-{attempt:03}.json').exists():
    attempt += 1
tag = f'{module}-{attempt:03}'
log = p / 'build' / (tag + '.log')
env = dict(os.environ)
env['LEAN_PATH'] = e['LEAN_PATH']
env.pop('LEAN_SYSROOT', None)
env.pop('LEAN_SRC_PATH', None)
cmd = [e['lean'], '-DautoImplicit=false', '-DmaxHeartbeats=8000000',
       '--root=' + str(p), str(source), '-o', str(p / 'objects' / (module + '.olean'))]
before = hashlib.sha256(source.read_bytes()).hexdigest()
start = time.monotonic()
r = subprocess.run(cmd, cwd=p, env=env, stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
log.write_bytes(r.stdout)
receipt = {'module': module, 'command': cmd, 'cwd': str(p), 'exit_code': r.returncode,
           'seconds': time.monotonic() - start, 'source_sha256': before,
           'source_sha256_after': hashlib.sha256(source.read_bytes()).hexdigest(),
           'log': str(log), 'dependency_rebuild': False}
(p / 'build' / (tag + '.json')).write_text(json.dumps(receipt, indent=2) + '\n')
if r.returncode:
    (p / 'build' / (tag + '.lean.txt')).write_bytes(source.read_bytes())
print(json.dumps({'attempt': tag, 'exit_code': r.returncode, 'seconds': receipt['seconds']}))
print(r.stdout.decode())
sys.exit(r.returncode)
