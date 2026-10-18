"""Read-only native Lean elaboration during local contract development; no object output."""
from pathlib import Path
import json, os, subprocess, sys, time

R = Path(__file__).resolve().parent
ROOT = R.parents[3]
cfg = json.loads((R.parent / 'resume-002/evidence/environment.json').read_text())
native = [p for p in cfg['LEAN_PATH'].split(':')
          if Path(p).is_relative_to(ROOT / 'stable435') or
          Path(p).is_relative_to(ROOT / 'toolchains')]
env = os.environ.copy()
for key in ('LEAN_SYSROOT', 'LEAN_SRC_PATH'):
    env.pop(key, None)
env['LEAN_PATH'] = ':'.join(native)
out = R / 'evidence/development'
out.mkdir(exist_ok=True)
n = len(list(out.glob('attempt-*.log'))) + 1
cmd = [cfg['tool'], '-DautoImplicit=false', '-DmaxHeartbeats=2000000',
       '--root=' + str(R), str(R / 'LashofHandleContract.lean')]
t = time.monotonic()
p = subprocess.run(cmd, cwd=cfg['cwd'], env=env, capture_output=True, text=True)
log = p.stdout + p.stderr
(out / f'attempt-{n:02}.log').write_text(log)
(out / f'attempt-{n:02}.json').write_text(json.dumps(dict(command=cmd,
    exit_code=p.returncode, seconds=time.monotonic()-t, LEAN_PATH=env['LEAN_PATH']), indent=2)+'\n')
print(log or 'Whole-source development elaboration passed; no object emitted.')
sys.exit(p.returncode)
