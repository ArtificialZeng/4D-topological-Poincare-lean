#!/usr/bin/env python3
"""Run a pinned, source-bound Lean build or a measured development probe."""
import argparse
from datetime import datetime, timezone
import hashlib
import json
import os
from pathlib import Path
import re
import subprocess
import sys
import time

root = Path(__file__).resolve().parents[1]
config_path = root / 'environment/environment.json'
binding_path = root / 'environment/ORIGINAL-BINDINGS.json'
sha = lambda path: hashlib.sha256(path.read_bytes()).hexdigest()

parser = argparse.ArgumentParser(description=__doc__)
parser.add_argument('module')
mode = parser.add_mutually_exclusive_group()
mode.add_argument('--probe', action='store_true')
mode.add_argument('--inventory', action='store_true')
args = parser.parse_args()
module = args.module
assert module == 'DifferentialGeometry.Topology.Manifold.ImmersionCriterionInteriorTarget'
assert not args.inventory
relative = Path(*module.split('.'))
config = json.loads(config_path.read_bytes())
assert sha(Path(config['lean'])) == config['lean_binary']['sha256']
assert (config['max_seconds'], config['max_rss_gb'], config['max_heartbeats']) == (240, 8, 8000000)
official = not (args.probe or args.inventory)
source_root = root / ('dev/probe' if args.inventory else 'source')
source = source_root / relative.with_suffix('.lean')
reference = Path('/Users/zeng/.codex/.chatgpt-projects/g-p-6ad1415d97d4819196422fe58fd19182/stable435/differential-geometry') / relative.with_suffix('.lean')
upstream = 'fd2f07fba4c6c102ba626c59153ad98da8f0d442'
assert source.read_bytes() == reference.read_bytes() == subprocess.check_output(
    ['git', '-C', str(reference.parents[3]), 'show', f'{upstream}:{relative.with_suffix(".lean")}'])
out = root / 'objects/imports' / relative.with_suffix('.olean')
out.parent.mkdir(parents=True, exist_ok=True)
archive = root / ('build' if official else 'dev/probe/runs')
number = max((int(p.name.removesuffix('.json').rsplit('-', 1)[1]) for p in archive.glob(f'{module}-*.json')), default=0) + 1
if official and number > config['max_official_attempts_per_module']:
    raise SystemExit('Official attempt limit reached')
stem = archive / f'{module}-{number:03d}'
snapshot = Path(f'{stem}.source.lean.txt')
log = Path(f'{stem}.log')
binding_hash = None if args.inventory else sha(binding_path)
if not args.inventory:
    subprocess.run([sys.executable, str(root/'environment/pin.py'), '--verify'], check=True)
    assert not out.is_symlink() and not (root/'objects'/relative.with_suffix('.olean')).exists(), module
source_hash = sha(source)
identity = {'source_sha256': source_hash, 'environment_sha256': sha(config_path),
            'bindings_sha256': binding_hash, 'builder_sha256': sha(Path(__file__))}
if official:
    probes = (root/'dev/probe/runs').glob(f'{module}-*.json')
    assert any(r.get('exit_code') == 0 and all(r[k] == v for k, v in identity.items())
               for r in (json.loads(p.read_bytes()) for p in probes)), 'Successful exact-source probe required'
snapshot.write_bytes(source.read_bytes())
cmd = [config['lean'], '-DautoImplicit=false', '-DmaxHeartbeats=8000000',
       '-M', '8192', f'--root={source_root}', str(source)]
if official:
    cmd += ['-o', str(out)]
env = dict(os.environ, LEAN_PATH=config['LEAN_PATH'])
if args.inventory:
    env['LEAN_PATH'] = config['bootstrap'][module.removesuffix('Imports')]['LEAN_PATH']
for key in ('LEAN_SYSROOT', 'LEAN_SRC_PATH'):
    env.pop(key, None)
start = datetime.now(timezone.utc)
timer = time.monotonic()
peak, kill = 0, None
with log.open('w') as output:
    proc = subprocess.Popen(cmd, cwd=root, env=env, stdout=output, stderr=subprocess.STDOUT)
    while proc.poll() is None:
        rss_probe = subprocess.run([str(root/'dev/watchdog/ps'), '-o', 'rss=', '-p', str(proc.pid)],
                                   capture_output=True, text=True, check=False)
        rss = int(rss_probe.stdout.strip() or 0)
        peak = max(peak, rss)
        if rss > config['max_rss_gb'] * 1048576:
            kill = 'RSS'
        elif time.monotonic() - timer > config['max_seconds']:
            kill = 'TIME'
        elif peak == 0 and time.monotonic() - timer > 2:
            kill = 'RSS_UNAVAILABLE'
        if kill:
            proc.kill()
            break
        time.sleep(0.25)
    exit_code = proc.wait()
elapsed = time.monotonic() - timer
kill = kill or ('RSS_UNAVAILABLE' if peak == 0 else None)
if kill:
    exit_code = 124
    with log.open('a') as output:
        output.write(f'\nWATCHDOG_{kill}\n')
receipt = dict(identity, module=module, command=cmd, cwd=str(root), lean_path=env['LEAN_PATH'],
               started_at=start.isoformat(), finished_at=datetime.now(timezone.utc).isoformat(),
               elapsed_seconds=elapsed, exit_code=exit_code, watchdog_kill=kill, peak_rss_kb=peak,
               source_sha256_after=sha(source), source_snapshot=str(snapshot),
               source_snapshot_sha256=sha(snapshot), log_path=str(log), log_sha256=sha(log))
if official and exit_code == 0:
    receipt.update(olean_path=str(out), olean_sha256=sha(out))
Path(f'{stem}.json').write_text(json.dumps(receipt, indent=2)+'\n')
assert receipt['source_sha256_after'] == receipt['source_snapshot_sha256'] == source_hash
print(log.read_text(), end='')
print(f'{module}: exit={exit_code} elapsed={elapsed:.3f}s peak_rss_kb={peak} receipt={stem.name}.json')
sys.exit(exit_code)
