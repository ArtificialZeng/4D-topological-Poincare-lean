from pathlib import Path
from datetime import datetime, timezone
import hashlib
import json
import os
import subprocess
import sys
import time

p = Path(__file__).resolve().parent
arguments = sys.argv[1:]
environment_file = 'environment.json'
if arguments[:1] == ['--environment']:
    environment_file = arguments[1]
    arguments = arguments[2:]
e = json.loads((p / environment_file).read_text())
(p / 'build').mkdir(exist_ok=True)
(p / 'objects').mkdir(exist_ok=True)
for module in arguments:
    source = Path('/Users/zeng/.codex/.chatgpt-projects/g-p-6ad1415d97d4819196422fe58fd19182/stable435/differential-geometry') / Path(*module.split('.')).with_suffix('.lean')
    reference_root = source.parents[len(module.split('.')) - 1]
    own_source = p / 'reference_sources' / Path(*module.split('.')).with_suffix('.lean')
    if own_source.exists():
        source = own_source
        reference_root = p / 'reference_sources'
    digest = hashlib.sha256(source.read_bytes()).hexdigest()
    obj = p / 'dependency_objects' / Path(*module.split('.')).with_suffix('.olean')
    obj.parent.mkdir(parents=True, exist_ok=True)
    argv = [e['lean'], '-DsynthInstance.maxHeartbeats=400000', '-DmaxHeartbeats=4000000', '--root=' + str(reference_root), str(source), '-o', str(obj)]
    start = datetime.now(timezone.utc).isoformat()
    timer = time.monotonic()
    result = subprocess.run(argv, cwd=p, env=dict(os.environ, LEAN_PATH=e['LEAN_PATH']),
                            capture_output=True, text=True)
    end = datetime.now(timezone.utc).isoformat()
    seconds = time.monotonic() - timer
    index = 1
    while (p / 'build' / f'{module.replace(chr(46), chr(95))}-{index:03d}.json').exists():
        index += 1
    stem = p / 'build' / f'{module.replace(chr(46), chr(95))}-{index:03d}'
    log = result.stdout + result.stderr
    stem.with_suffix('.log').write_text(log)
    after = hashlib.sha256(source.read_bytes()).hexdigest()
    receipt = dict(module=module, command=argv, cwd=str(p), exit_code=result.returncode,
                   started_at=start, finished_at=end, seconds=seconds,
                   source_sha256=digest, source_sha256_after=after, source_stable=digest == after,
                   log_path=str(stem.with_suffix('.log')),
                   log_sha256=hashlib.sha256(log.encode()).hexdigest(),
                   environment=environment_file,
                   environment_sha256=hashlib.sha256((p / environment_file).read_bytes()).hexdigest(),
                   olean_path=str(obj),
                   olean_sha256=hashlib.sha256(obj.read_bytes()).hexdigest() if obj.exists() else None)
    stem.with_suffix('.json').write_text(json.dumps(receipt, indent=2) + '\n')
    print(log, end='', flush=True)
    print(f'{module} EXIT {result.returncode} RECEIPT {stem.with_suffix(".json")}', flush=True)
    if result.returncode:
        sys.exit(result.returncode)
