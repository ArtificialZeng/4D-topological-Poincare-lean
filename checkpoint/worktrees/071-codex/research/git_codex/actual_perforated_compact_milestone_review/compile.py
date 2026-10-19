"""Bounded single terminal audit compiler; preserve inherited banks and all prior evidence."""
import hashlib
import json
import os
from pathlib import Path
import subprocess
import sys
import time

packet = Path(__file__).resolve().parent
config = json.loads((packet / 'environment.json').read_text())
scope = Path(config['cwd']).resolve()
if len(sys.argv) != 3:
    raise SystemExit('usage: compile.py SOURCE.lean MODULE')
source = Path(sys.argv[1]).resolve()
module = sys.argv[2]
if not source.is_relative_to(scope) or source.suffix != '.lean':
    raise SystemExit('source must be inside the assigned review scope')
if not all(p.isidentifier() for p in module.split('.')):
    raise SystemExit('invalid module name')
out = Path(config['objects']) / (module.replace('.', '/') + '.olean')
out.parent.mkdir(parents=True, exist_ok=True)
evidence = scope / 'evidence'
evidence.mkdir(exist_ok=True)
stem = evidence / f'{time.time_ns()}-{module.replace(".", "-")}'
source_bytes = source.read_bytes()
stem.with_suffix('.lean').write_bytes(source_bytes)
cmd = [config['tool'], '-DautoImplicit=false', '--root=' + str(scope), str(source), '-o', str(out)]
start = time.monotonic()
res = subprocess.run(cmd, cwd=scope, env=dict(os.environ, LEAN_PATH=config['LEAN_PATH']),
                     capture_output=True, text=True)
stem.with_suffix('.log').write_text(res.stdout + res.stderr)
record = dict(command=cmd, source_sha256=hashlib.sha256(source_bytes).hexdigest(),
              exit_code=res.returncode, seconds=time.monotonic()-start,
              environment=str(packet/'environment.json'), source_unchanged=(source.read_bytes()==source_bytes))
stem.with_suffix('.json').write_text(json.dumps(record, indent=2)+'\n')
print(json.dumps(record, indent=2))
print(res.stdout + res.stderr)
raise SystemExit(res.returncode)
