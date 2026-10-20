from pathlib import Path
import json, os, subprocess, time, hashlib, sys
p = Path(__file__).resolve().parent
e = json.loads((p / 'environment.json').read_text())
(p / 'gluing-build').mkdir(exist_ok=True)
n = 'PrescribedLocalFieldGluing'
source = p / (n + '.lean')
source_hash = hashlib.sha256(source.read_bytes()).hexdigest()
cmd = [e['lean'], '--root=' + str(p), str(source), '-o', str(p / 'objects' / (n + '.olean'))]
t = time.monotonic()
r = subprocess.run(cmd, cwd=p, env=dict(os.environ, LEAN_PATH=e['LEAN_PATH']), capture_output=True, text=True)
stem = p / 'gluing-build' / (n + '-' + str(len(list((p / 'gluing-build').glob(n + '-*.json'))) + 1).zfill(3))
stem.with_suffix('.log').write_text(r.stdout + r.stderr)
after_hash = hashlib.sha256(source.read_bytes()).hexdigest()
stem.with_suffix('.json').write_text(json.dumps({'command': cmd, 'source_sha256': source_hash,
    'source_sha256_after': after_hash, 'source_stable': source_hash == after_hash,
    'exit_code': r.returncode, 'seconds': time.monotonic() - t,
    'environment': 'environment.json'}, indent=2) + '\n')
print(r.stdout + r.stderr, flush=True)
print(n, 'EXIT', r.returncode, flush=True)
sys.exit(r.returncode)
