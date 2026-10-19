"""Bounded official Lean build; immutable inherited banks, numbered receipts."""
import hashlib, json, os, pathlib, subprocess, sys, time
here = pathlib.Path(__file__).resolve().parent
env = json.loads((here / 'environment.json').read_text())
src = pathlib.Path(sys.argv[1]).resolve()
module = sys.argv[2]
root = pathlib.Path(sys.argv[3]).resolve() if len(sys.argv) > 3 else here
out = pathlib.Path(env['objects']) / (module.replace('.', '/') + '.olean')
out.parent.mkdir(parents=True, exist_ok=True)
logs = here / 'build'
logs.mkdir(exist_ok=True)
label = module.replace('.', '-')
run = 1 + len(list(logs.glob(label + '-*.json')))
stem = logs / f'{label}-{run:03d}'
stem.with_suffix('.lean').write_bytes(src.read_bytes())
cmd = [env['tool'], '-DautoImplicit=false', '--root=' + str(root), str(src), '-o', str(out)]
start = time.monotonic()
res = subprocess.run(cmd, cwd=env['cwd'], env=dict(os.environ, LEAN_PATH=env['LEAN_PATH']), text=True, capture_output=True)
stem.with_suffix('.log').write_text(res.stdout + res.stderr)
record = dict(command=cmd, LEAN_PATH=env['LEAN_PATH'], source_sha256=hashlib.sha256(src.read_bytes()).hexdigest(), exit_code=res.returncode, seconds=time.monotonic()-start)
stem.with_suffix('.json').write_text(json.dumps(record, indent=2)+'\n')
print(json.dumps(record))
print(res.stdout + res.stderr)
sys.exit(res.returncode)
