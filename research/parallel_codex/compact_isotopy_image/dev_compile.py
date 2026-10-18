"""Author development compile; never a final fresh or independent gate."""
from pathlib import Path
import json, os, subprocess, sys, time

W = Path(__file__).resolve().parent
cfg = json.loads((W/'development-environment.json').read_text())
env = os.environ.copy()
env['LEAN_PATH'] = cfg['LEAN_PATH']
env.pop('LEAN_SYSROOT', None)
env.pop('LEAN_SRC_PATH', None)
index = max([int(p.stem.split('-')[-1]) for p in (W/'development-logs').glob('run-*.json')], default=0)+1
cmd = [cfg['tool'], '-DautoImplicit=false', '--root='+str(W),
       str(W/'CompactIsotopyImage.lean'), '-o', str(W/'development-objects/CompactIsotopyImage.olean')]
start = time.monotonic()
p = subprocess.run(cmd, cwd=cfg['cwd'], env=env, capture_output=True, text=True)
log = p.stdout+p.stderr
(W/f'development-logs/compile-{index:03d}.log').write_text(log)
(W/f'development-logs/run-{index:03d}.json').write_text(json.dumps(dict(
    command=cmd, exit_code=p.returncode, seconds=time.monotonic()-start,
    output_bytes=len(log.encode())), indent=2)+'\n')
print(log)
print('EXIT',p.returncode)
sys.exit(p.returncode)
