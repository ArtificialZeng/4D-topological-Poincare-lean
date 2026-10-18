"""Rebuild the exact consumer's research dependencies in this directory only."""
from pathlib import Path
import hashlib
import json
import os
import subprocess
import sys

w = Path(__file__).resolve().parent
cfg = json.loads((w / 'environment.json').read_text())
plan = json.loads((w / 'evidence/dependency-plan.json').read_text())
env = os.environ.copy()
env['LEAN_PATH'] = cfg['LEAN_PATH']
stage = w / 'dependencies'
stage.mkdir(exist_ok=True)
logs = w / 'evidence/dependencies'
logs.mkdir(exist_ok=True)
records = []
for item in plan:
    original = Path(item['source'])
    snapshot = stage / (item['module'].replace('.', '/') + '.lean')
    snapshot.parent.mkdir(parents=True, exist_ok=True)
    data = original.read_bytes()
    snapshot.write_bytes(data)
    obj = w / 'objects' / (item['module'].replace('.', '/') + '.olean')
    obj.parent.mkdir(parents=True, exist_ok=True)
    cmd = [cfg['tool'], '--root=' + str(stage), str(snapshot), '-o', str(obj)]
    r = subprocess.run(cmd, cwd=w, env=env, capture_output=True, text=True)
    (logs / (item['module'] + '.log')).write_text(r.stdout + r.stderr)
    record = {**item, 'snapshot': str(snapshot), 'source_sha256': hashlib.sha256(data).hexdigest(),
              'command': cmd, 'exit_code': r.returncode}
    if r.returncode == 0:
        record['object_sha256'] = hashlib.sha256(obj.read_bytes()).hexdigest()
    records.append(record)
    (w / 'evidence/dependency-build.json').write_text(json.dumps(records, indent=2) + '\n')
    print(item['module'], 'exit_code:', r.returncode, flush=True)
    if r.returncode:
        print(r.stdout + r.stderr)
        sys.exit(r.returncode)
