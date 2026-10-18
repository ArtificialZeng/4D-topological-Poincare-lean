from pathlib import Path
import json, os, subprocess, sys
work = Path(__file__).resolve().parent
root = work.parents[2]
env = os.environ.copy()
env['LEAN_PATH'] = json.loads((work / 'environment.json').read_text())['LEAN_PATH']
tool = root / 'toolchains/lean-4.35.0-darwin_aarch64/bin/lean'
for name in sys.argv[1:]:
    p = work / name
    r = subprocess.run([str(tool), '--root=' + str(work), str(p), '-o', str(work / 'objects' / (p.stem + '.olean'))], cwd=root / 'stable435/formal', env=env, capture_output=True, text=True)
    log = r.stdout + r.stderr
    (work / 'evidence' / (p.stem + '.log')).write_text(log)
    print(p.name, r.returncode, flush=True)
    print(log, end='', flush=True)
    if r.returncode: raise SystemExit(r.returncode)
