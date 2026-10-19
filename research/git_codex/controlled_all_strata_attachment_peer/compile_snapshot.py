"""Compile only the exact seven owned commit snapshots, never author objects."""
from pathlib import Path
import hashlib
import json
import os
import subprocess
import time

p = Path(__file__).resolve().parent
e = json.loads((p / 'environment.json').read_text())
m = json.loads((p / 'snapshot-manifest.json').read_text())
names = m['mathematical_modules'] + ['Audit']
for name in names:
    source = p / 'snapshot' / (name + '.lean')
    assert hashlib.sha256(source.read_bytes()).hexdigest() == m['source_sha256'][name]
    command = [e['lean'], '--root=' + str(p / 'snapshot'), str(source),
               '-o', str(p / 'objects' / (name + '.olean'))]
    before = time.monotonic()
    result = subprocess.run(command, cwd=p / 'snapshot',
        env=dict(os.environ, LEAN_PATH=e['LEAN_PATH']), capture_output=True, text=True)
    log = result.stdout + result.stderr
    (p / 'build' / (name + '.log')).write_text(log)
    (p / 'build' / (name + '.json')).write_text(json.dumps({
        'source_commit': m['proof_commit'], 'source_sha256': m['source_sha256'][name],
        'command': command, 'exit_code': result.returncode,
        'warnings': log.count('warning:'), 'seconds': time.monotonic() - before,
        'environment': 'environment.json'}, indent=2) + '\n')
    print(name, 'exit', result.returncode, 'warnings', log.count('warning:'), flush=True)
    if result.returncode:
        print(log, flush=True)
        raise SystemExit(result.returncode)
