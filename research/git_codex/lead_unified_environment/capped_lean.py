#!/usr/bin/env python3
"""Run the pinned Lean with a 240 second / 8 GiB RSS watchdog; retain receipts."""
import argparse
import datetime
import hashlib
import json
import os
from pathlib import Path
import signal
import subprocess
import time

ROOT = Path(__file__).resolve().parent


def run(config_path, tag, arguments):
    config_path = Path(config_path).resolve()
    config = json.loads(config_path.read_text())
    directory = ROOT / 'dev/probe/runs'
    directory.mkdir(exist_ok=True, parents=True)
    number = 1
    while (directory / f'{tag}-{number:03d}.json').exists():
        number += 1
    stem = directory / f'{tag}-{number:03d}'
    snapshot = stem.with_suffix('.environment.json')
    snapshot.write_bytes(config_path.read_bytes())
    command = [config['lean'], '-DautoImplicit=false', '-DmaxHeartbeats=8000000', *arguments]
    for i, arg in enumerate(arguments):
        if arg == '-o':
            Path(arguments[i + 1]).resolve().relative_to(ROOT)
    env = dict(os.environ, LEAN_PATH=config['LEAN_PATH'])
    for key in ['LEAN_SYSROOT', 'LEAN_SRC_PATH']:
        env.pop(key, None)
    start = time.monotonic()
    peak = 0
    killed = None
    log = stem.with_suffix('.log')
    with log.open('w') as output:
        proc = subprocess.Popen(command, cwd=ROOT, env=env, stdout=output,
                                stderr=subprocess.STDOUT, start_new_session=True)
        while proc.poll() is None:
            rss_text = subprocess.run(['ps', '-o', 'rss=', '-p', str(proc.pid)],
                                      capture_output=True, text=True).stdout.strip()
            rss = int(rss_text or 0)
            peak = max(peak, rss)
            if rss > 8 * 1048576:
                killed = 'RSS'
            elif time.monotonic() - start > 240:
                killed = 'TIME'
            if killed:
                os.killpg(proc.pid, signal.SIGTERM)
                try:
                    proc.wait(timeout=3)
                except subprocess.TimeoutExpired:
                    os.killpg(proc.pid, signal.SIGKILL)
                break
            time.sleep(0.25)
        code = proc.wait()
    receipt = {'command': command, 'cwd': str(ROOT), 'environment': str(config_path),
               'environment_snapshot': str(snapshot),
               'environment_sha256': hashlib.sha256(config_path.read_bytes()).hexdigest(),
               'exit_code': code if not killed else 124, 'watchdog_kill': killed,
               'peak_rss_kb': peak, 'elapsed_seconds': time.monotonic() - start,
               'finished_at': datetime.datetime.now(datetime.timezone.utc).isoformat(),
               'log': str(log), 'log_sha256': hashlib.sha256(log.read_bytes()).hexdigest(),
               'sources': {str(Path(a).resolve()): hashlib.sha256(Path(a).read_bytes()).hexdigest()
                           for a in arguments if a.endswith('.lean') and Path(a).is_file()}}
    stem.with_suffix('.json').write_text(json.dumps(receipt, indent=2) + '\n')
    print('exit_code=' + str(receipt['exit_code']) + ' peak_rss_kb=' + str(peak) +
          ' receipt=' + str(stem.with_suffix('.json')), flush=True)
    return receipt


if __name__ == '__main__':
    parser = argparse.ArgumentParser()
    parser.add_argument('config')
    parser.add_argument('tag')
    parser.add_argument('lean_args', nargs=argparse.REMAINDER)
    args = parser.parse_args()
    raise SystemExit(0 if run(args.config, args.tag, args.lean_args)['exit_code'] == 0 else 1)
