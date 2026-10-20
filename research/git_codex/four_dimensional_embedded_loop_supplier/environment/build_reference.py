from pathlib import Path
import hashlib, json, os, subprocess, sys, time
from datetime import datetime, timezone

scope = Path(__file__).resolve().parent.parent
epath = scope / 'environment/environment.json'
e = json.loads(epath.read_text())
root = Path(e['reference_root'])
module = sys.argv[1]
source = root / (module.replace('.', '/') + '.lean')
output = scope / 'dependency_objects' / (module.replace('.', '/') + '.olean')
output.parent.mkdir(parents=True, exist_ok=True)
h = lambda p: hashlib.sha256(Path(p).read_bytes()).hexdigest()
before = h(source)
cmd = [e['lean'], '--root=' + str(root), str(source), '-o', str(output)]
started = datetime.now(timezone.utc).isoformat()
t = time.monotonic()
r = subprocess.run(cmd, cwd=scope, env=dict(os.environ, LEAN_PATH=e['LEAN_PATH']),
                   capture_output=True, text=True)
finished = datetime.now(timezone.utc).isoformat()
log = r.stdout + r.stderr
stemname = 'Reference-' + module.replace('.', '_')
idx = 1
while (scope / 'build' / f'{stemname}-{idx:03d}.json').exists(): idx += 1
stem = scope / 'build' / f'{stemname}-{idx:03d}'
stem.with_suffix('.log').write_text(log)
receipt = dict(module=module, source=str(source), command=cmd, cwd=str(scope),
               started_at=started, finished_at=finished, seconds=time.monotonic()-t,
               exit_code=r.returncode, source_sha256=before,
               source_sha256_after=h(source), source_stable=before == h(source),
               log_path=str(stem.with_suffix('.log')), log_sha256=h(stem.with_suffix('.log')),
               environment=str(epath), environment_sha256=h(epath),
               olean_path=str(output), olean_sha256=h(output) if output.exists() else None)
stem.with_suffix('.json').write_text(json.dumps(receipt,indent=2)+'\n')
print(log, end='')
print(f'{module} EXIT {r.returncode} RECEIPT {stem.with_suffix(".json")}')
sys.exit(r.returncode)
