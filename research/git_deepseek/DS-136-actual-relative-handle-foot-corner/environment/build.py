from pathlib import Path
import hashlib
import json
import os
import subprocess
import sys
import time
from datetime import datetime, timezone

p = Path(__file__).resolve().parent.parent
env_path = p / 'environment' / 'environment.json'
e = json.loads(env_path.read_text())
(p / 'build').mkdir(exist_ok=True)
(p / 'objects').mkdir(exist_ok=True)
(p / 'logs').mkdir(exist_ok=True)
source_dir = p / 'source'

for n in sys.argv[1:]:
    source = source_dir / (n + '.lean')
    source_hash = hashlib.sha256(source.read_bytes()).hexdigest()
    olean = p / 'objects' / (n + '.olean')
    cmd = [e['lean'], '--root=' + str(source_dir), str(source), '-o', str(olean)]
    started_at = datetime.now(timezone.utc).isoformat()
    t = time.monotonic()
    r = subprocess.run(cmd, cwd=p, env=dict(os.environ, LEAN_PATH=e['LEAN_PATH']),
                       capture_output=True, text=True)
    seconds = time.monotonic() - t
    finished_at = datetime.now(timezone.utc).isoformat()
    source_hash_after = hashlib.sha256(source.read_bytes()).hexdigest()
    idx = 1
    while (p / 'build' / f'{n}-{idx:03d}.json').exists() or \
          (p / 'build' / f'{n}-{idx:03d}.log').exists():
        idx += 1
    stem = p / 'build' / f'{n}-{idx:03d}'
    log_text = r.stdout + r.stderr
    stem.with_suffix('.log').write_text(log_text)
    log_hash = hashlib.sha256(log_text.encode()).hexdigest()
    receipt = {
        'module': n,
        'command': cmd,
        'cwd': str(p),
        'started_at': started_at,
        'finished_at': finished_at,
        'exit_code': r.returncode,
        'source_sha256': source_hash,
        'source_sha256_after': source_hash_after,
        'source_stable': source_hash == source_hash_after,
        'seconds': seconds,
        'log_path': str(stem.with_suffix('.log')),
        'log_sha256': log_hash,
        'environment': 'environment/environment.json',
        'environment_sha256': hashlib.sha256(env_path.read_bytes()).hexdigest(),
        'olean_path': str(olean),
        'olean_sha256': hashlib.sha256(olean.read_bytes()).hexdigest()
        if olean.exists() else None,
    }
    stem.with_suffix('.json').write_text(json.dumps(receipt, indent=2) + '\n')
    print(log_text, end='', flush=True)
    print(f'{n} EXIT {r.returncode} RECEIPT {stem.with_suffix(".json")}',
          flush=True)
    if r.returncode:
        sys.exit(r.returncode)
