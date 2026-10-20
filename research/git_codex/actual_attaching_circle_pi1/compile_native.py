from pathlib import Path
import hashlib
import json
import os
import subprocess
import sys
import time
from datetime import datetime, timezone

p = Path(__file__).resolve().parent
e = json.loads((p / 'native_environment.json').read_text())
(p / 'build').mkdir(exist_ok=True)
(p / 'objects').mkdir(exist_ok=True)

for n in sys.argv[1:]:
    source = p / (n + '.lean')
    source_hash = hashlib.sha256(source.read_bytes()).hexdigest()
    cmd = [e['lean'], '--root=' + str(p), str(source), '-o',
           str(p / 'objects' / (n + '.olean'))]
    t = time.monotonic()
    r = subprocess.Popen(cmd, cwd=p, env=dict(os.environ, LEAN_PATH=e['LEAN_PATH']),
                         stdout=subprocess.PIPE, stderr=subprocess.STDOUT, text=True)
    chunks = []
    for line in r.stdout:
        chunks.append(line)
        print(line, end='', flush=True)
    returncode = r.wait()
    seconds = time.monotonic() - t
    source_hash_after = hashlib.sha256(source.read_bytes()).hexdigest()
    existing = list((p / 'build').glob(n + '-*.json')) + \
               list((p / 'build').glob(n + '-*.log'))
    idx = 1
    while (p / 'build' / f'{n}-{idx:03d}.json').exists() or \
          (p / 'build' / f'{n}-{idx:03d}.log').exists():
        idx += 1
    stem = p / 'build' / f'{n}-{idx:03d}'
    log_text = ''.join(chunks)
    stem.with_suffix('.log').write_text(log_text)
    log_hash = hashlib.sha256(log_text.encode()).hexdigest()
    receipt = {
        'module': n,
        'finished_at': datetime.now(timezone.utc).isoformat(),
        'command': cmd,
        'cwd': str(p),
        'exit_code': returncode,
        'source_sha256': source_hash,
        'source_sha256_after': source_hash_after,
        'source_stable': source_hash == source_hash_after,
        'seconds': seconds,
        'log_path': str(stem.with_suffix('.log')),
        'log_sha256': log_hash,
        'environment': 'native_environment.json',
        'environment_sha256': hashlib.sha256(
            (p / 'native_environment.json').read_bytes()).hexdigest(),
    }
    stem.with_suffix('.json').write_text(json.dumps(receipt, indent=2) + '\n')
    print(f'{n} EXIT {returncode} RECEIPT {stem.with_suffix(".json")}',
          flush=True)
    if returncode:
        sys.exit(returncode)
