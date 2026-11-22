#!/usr/bin/env python3
"""Run the pinned Lean with the B2S limits and record source-bound evidence."""
import hashlib
import json
import os
from datetime import datetime, timezone
from pathlib import Path
import re
import signal
import subprocess
import sys
import time

root = Path(__file__).resolve().parent.parent
config_path = root / 'environment/environment.json'
config = json.loads(config_path.read_text())


def digest(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


def verify_bindings():
    manifest = json.loads((root / 'environment/ORIGINAL-BINDINGS.json').read_text())
    search = [Path(p) for p in config['LEAN_PATH'].split(':')]
    if search[0] != root / 'objects' or (config['max_seconds'], config['max_rss_gb']) != (240, 8):
        raise SystemExit('Invalid local path or B2S limits')
    for env in manifest['author_environments']:
        if digest(Path(env['path'])) != env['sha256']:
            raise SystemExit('Changed author environment: ' + env['path'])
    def check_owner(binding):
        for item in ('source', 'olean', 'receipt', 'source_snapshot', 'log'):
            if item + '_sha256' in binding and digest(Path(binding[item])) != binding[item + '_sha256']:
                raise SystemExit(f'Changed author {item}: {binding["module"]}')
    check_owner(manifest['original_interior_audit'])
    for mapping in manifest['interior_rebinding']:
        check_owner(mapping['original'])
        if digest(Path(mapping['new_source'])) != mapping['new_source_sha256']:
            raise SystemExit('Changed rebound source: ' + mapping['new_module'])
    for directory in search:
        for mapping in manifest['interior_rebinding']:
            forbidden = mapping['original']['module']
            if forbidden != 'B2SManifoldRankTarget' and (directory / f'{forbidden}.olean').is_file():
                raise SystemExit('Original interior object is on the assembly path: ' + forbidden)
        if (directory / 'B2SManifoldRankAudit.olean').is_file():
            if (directory / 'B2SManifoldRankAudit.olean').resolve() == Path(
                    manifest['original_interior_audit']['olean']).resolve():
                raise SystemExit('Original interior audit is on the assembly path')
    for binding in manifest['bindings']:
        name = binding['module']
        candidates = [p / f'{name}.olean' for p in search if (p / f'{name}.olean').is_file()]
        if candidates != [Path(binding['olean'])]:
            raise SystemExit('Missing or duplicate pinned import: ' + name)
        if candidates[0].resolve() != Path(binding['resolved_olean']):
            raise SystemExit('Changed supplier destination: ' + name)
        check_owner(binding)
    for binding in manifest['shared_bindings']:
        name = binding['module']
        relative = name.replace('.', '/') + '.olean'
        candidates = [p / relative for p in search if (p / relative).is_file()]
        if candidates != [Path(binding['olean'])]:
            raise SystemExit('Missing or duplicate shared import: ' + name)
        if candidates[0].resolve() != Path(binding['resolved_olean']):
            raise SystemExit('Changed shared destination: ' + name)
        check_owner(binding)


def run_lean(command, log):
    env = dict(os.environ, LEAN_PATH=config['LEAN_PATH'])
    for key in ('LEAN_SYSROOT', 'LEAN_SRC_PATH'):
        env.pop(key, None)
    start = time.monotonic()
    killed = None
    with log.open('w') as out:
        proc = subprocess.Popen(command, cwd=root, env=env, stdout=out,
                                stderr=subprocess.STDOUT)
        while True:
            pid, status, usage = os.wait4(proc.pid, os.WNOHANG)
            if pid:
                break
            if time.monotonic() - start >= config['max_seconds']:
                killed = 'TIME'
                try:
                    os.kill(proc.pid, signal.SIGKILL)
                except ProcessLookupError:
                    pass
                _, status, usage = os.wait4(proc.pid, 0)
                break
            time.sleep(0.1)
        proc.returncode = os.waitstatus_to_exitcode(status)
    peak = usage.ru_maxrss // 1024 if sys.platform == 'darwin' else usage.ru_maxrss
    if peak <= 0 or peak > config['max_rss_gb'] * 1048576:
        killed = 'RSS'
    elapsed = time.monotonic() - start
    if elapsed > config['max_seconds']:
        killed = killed or 'TIME'
    if killed:
        with log.open('a') as out:
            out.write(f'\nLIMIT_{killed} (non-evidence attempt)\n')
    return (124 if killed else proc.returncode), peak, killed, elapsed


def main():
    if len(sys.argv) not in (2, 3) or not re.fullmatch(r'[A-Za-z][A-Za-z0-9_]*', sys.argv[-1]):
        raise SystemExit('Usage: build.py [--probe] MODULE')
    probe = len(sys.argv) == 3 and sys.argv[1] == '--probe'
    if len(sys.argv) == 3 and not probe:
        raise SystemExit('Unknown flag')
    module = sys.argv[-1]
    verify_bindings()
    source_dir = root / 'source'
    source = source_dir / f'{module}.lean'
    if probe and not source.is_file():
        source_dir = root / 'dev'
        source = source_dir / f'{module}.lean'
    if not source.is_file():
        raise SystemExit('Missing actual source: ' + str(source))
    cmd = [config['lean'], '-DautoImplicit=false', '-DmaxHeartbeats=8000000',
           '-M', str(config['max_rss_gb'] * 1024), '--root=' + str(source_dir), str(source)]
    folder = root / ('dev/runs' if probe else 'build')
    folder.mkdir(parents=True, exist_ok=True)
    ids = [int(path.stem.rsplit('-', 1)[1]) for path in folder.glob(f'{module}-*.json')]
    number = max(ids, default=0) + 1
    if not probe and number > 3:
        raise SystemExit('Official attempt cap reached')
    stem = folder / f'{module}-{number:03d}'
    obj = root / 'objects' / f'{module}.olean'
    if any((Path(p) / obj.name).is_file() for p in config['LEAN_PATH'].split(':')[1:]):
        raise SystemExit('Owned module collides with supplier: ' + module)
    if not probe:
        obj.parent.mkdir(exist_ok=True)
        cmd += ['-o', str(obj)]
    snapshot = stem.with_suffix('.source.lean.txt')
    snapshot.write_bytes(source.read_bytes())
    before = digest(snapshot)
    if not probe:
        probes = (root / 'dev/runs').glob(f'{module}-*.json')
        if not any(r['exit_code'] == 0 and r['source_sha256'] == before
                   and r['environment_sha256'] == digest(config_path)
                   and r['original_bindings_sha256'] == digest(root / 'environment/ORIGINAL-BINDINGS.json')
                   and r['build_script_sha256'] == digest(Path(__file__))
                   for r in (json.loads(path.read_text()) for path in probes)):
            raise SystemExit('Official build requires a successful source-identical probe')
    log = stem.with_suffix('.log')
    start = datetime.now(timezone.utc)
    code, peak, killed, elapsed = run_lean(cmd, log)
    after = digest(source)
    if before != after:
        code = 125
    receipt = {
        'module': module, 'command': cmd, 'cwd': str(root), 'probe': probe,
        'started_at': start.isoformat(), 'finished_at': datetime.now(timezone.utc).isoformat(),
        'elapsed_seconds': elapsed, 'exit_code': code, 'watchdog_kill': killed,
        'peak_rss_kb': peak, 'rss_method': 'wait4 native child ru_maxrss',
        'source_sha256': before, 'source_sha256_after': after,
        'source_snapshot': str(snapshot), 'source_snapshot_sha256': digest(snapshot),
        'log_path': str(log), 'log_sha256': digest(log),
        'environment': str(config_path), 'environment_sha256': digest(config_path),
        'build_script_sha256': digest(Path(__file__)),
        'original_bindings_sha256': digest(root / 'environment/ORIGINAL-BINDINGS.json'),
    }
    if code == 0 and not probe:
        receipt.update(olean_path=str(obj), olean_sha256=digest(obj))
    receipt_path = stem.with_suffix('.json')
    receipt_path.write_text(json.dumps(receipt, indent=2) + '\n')
    print(log.read_text(), end='')
    print(f'exit_code={code} peak_rss_kb={peak} receipt={receipt_path}')
    return code


if __name__ == '__main__':
    sys.exit(main())
