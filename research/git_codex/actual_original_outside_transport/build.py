from pathlib import Path
import hashlib
import json
import os
import subprocess
import sys
import time
from datetime import datetime, timezone

p = Path(__file__).resolve().parent
e = json.loads((p / 'environment.json').read_text())
(p / 'build').mkdir(exist_ok=True)
(p / 'objects').mkdir(exist_ok=True)


def sha256(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


for n in sys.argv[1:]:
    source = p / (n + '.lean')
    source_hash = sha256(source)
    cmd = [e['lean'], '--root=' + str(p), str(source), '-o',
           str(p / 'objects' / (n + '.olean'))]
    idx = 1
    while (p / 'build' / f'{n}-{idx:03d}.json').exists() or \
          (p / 'build' / f'{n}-{idx:03d}.log').exists():
        idx += 1
    stem = p / 'build' / f'{n}-{idx:03d}'
    # Preserve the exact source at the moment the compiler is invoked.
    snapshot = Path(str(stem) + '.source.lean.txt')
    snapshot.write_bytes(source.read_bytes())
    t = time.monotonic()
    r = subprocess.run(cmd, cwd=p, env=dict(os.environ, LEAN_PATH=e['LEAN_PATH']),
                       capture_output=True, text=True, timeout=180)
    seconds = time.monotonic() - t
    source_hash_after = sha256(source)
    log_text = r.stdout + r.stderr
    stem.with_suffix('.log').write_text(log_text)
    olean = p / 'objects' / (n + '.olean')
    receipt = {
        'module': n,
        'command': cmd,
        'cwd': str(p),
        'exit_code': r.returncode,
        'finished_at': datetime.now(timezone.utc).isoformat(),
        'source_sha256': source_hash,
        'source_sha256_after': source_hash_after,
        'source_stable': source_hash == source_hash_after,
        'source_snapshot': str(snapshot),
        'source_snapshot_sha256': sha256(snapshot),
        'seconds': seconds,
        'log_path': str(stem.with_suffix('.log')),
        'log_sha256': sha256(stem.with_suffix('.log')),
        'olean_path': str(olean),
        'olean_sha256': sha256(olean) if olean.exists() else None,
        'environment': 'environment.json',
        'environment_sha256': sha256(p / 'environment.json'),
    }
    stem.with_suffix('.json').write_text(json.dumps(receipt, indent=2) + '\n')
    print(log_text, end='', flush=True)
    print(f'{n} EXIT {r.returncode} RECEIPT {stem.with_suffix(".json")}',
          flush=True)
    if r.returncode:
        sys.exit(r.returncode)
