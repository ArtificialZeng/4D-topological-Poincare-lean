#!/usr/bin/env python3
import datetime
import hashlib
import json
import os
import pathlib
import subprocess
import sys
import time

root = pathlib.Path(__file__).resolve().parent.parent
config = json.loads((root / 'environment/environment.json').read_text())
module = sys.argv[1]
source = root / 'source' / (module + '.lean')
number = len(list((root / 'build').glob(module + '-*.json'))) + 1
stem = root / 'build' / (module + '-' + str(number).zfill(3))
command = [config['lean'], '-DautoImplicit=false', '-DmaxHeartbeats=8000000',
           '--root=' + str(root / 'source'), str(source), '-o', str(root / 'objects' / (module + '.olean'))]
environment = dict(os.environ)
environment['LEAN_PATH'] = config['LEAN_PATH']
for key in ['LEAN_SYSROOT', 'LEAN_SRC_PATH']:
    environment.pop(key, None)
digest = lambda path: hashlib.sha256(path.read_bytes()).hexdigest()
before = digest(source)
environment_digest = digest(root / 'environment/environment.json')
start = time.time()
process = subprocess.run(command, cwd=root, env=environment, text=True, stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
stem.with_suffix('.log').write_text(process.stdout)
receipt = {'module': module, 'command': command, 'cwd': str(root),
           'started_at': datetime.datetime.fromtimestamp(start, datetime.timezone.utc).isoformat(),
           'finished_at': datetime.datetime.now(datetime.timezone.utc).isoformat(),
           'exit_code': process.returncode, 'source_sha256': before, 'source_sha256_after': digest(source),
           'log_path': str(stem.with_suffix('.log')), 'log_sha256': digest(stem.with_suffix('.log')),
           'environment': str(root / 'environment/environment.json'),
           'environment_sha256': environment_digest}
if process.returncode == 0:
    receipt['olean_path'] = command[-1]
    receipt['olean_sha256'] = digest(pathlib.Path(command[-1]))
stem.with_suffix('.json').write_text(json.dumps(receipt, indent=2) + '\n')
print(process.stdout, end='')
print('exit_code=' + str(process.returncode) + ' receipt=' + str(stem.with_suffix('.json')))
sys.exit(process.returncode)
