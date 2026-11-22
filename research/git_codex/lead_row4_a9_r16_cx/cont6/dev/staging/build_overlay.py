#!/usr/bin/env python3
"""Build only the audited missing library modules, into this scope's union."""
import argparse
from concurrent.futures import FIRST_COMPLETED, ThreadPoolExecutor, wait
from datetime import datetime, timezone
from hashlib import sha256
import json
import os
from pathlib import Path
import re
import shutil
import signal
import subprocess
import time

HERE = Path(__file__).resolve().parent
SCOPE = HERE.parents[1]
UNION = HERE / 'union'
COPIES = HERE / 'copies'
RUNS = HERE / 'runs'
TEMP = HERE / 'tmp'
MANIFEST = HERE / 'manifest.json'
TIME_CAP = 600
RSS_CAP_KIB = 8 * 1024 * 1024
MAX_ATTEMPTS = 3
FORBIDDEN = re.compile(r'\b(?:sorryAx|sorry|admit|axiom|unsafe|partial|implemented_by|native_decide|termination_by)\b')


def digest(path):
    return sha256(path.read_bytes()).hexdigest()


def timestamp():
    return datetime.now(timezone.utc).isoformat()


def relative(module, ext):
    return Path(*module.split('.')).with_suffix(ext)


def link_existing(manifest):
    count = 0
    for entry in manifest['base_path'].split(':'):
        base = Path(entry)
        source = base / 'DifferentialGeometry'
        if not source.is_dir():
            continue
        for prefix, _, names in os.walk(source, followlinks=True):
            directory = Path(prefix)
            for name in names:
                if not ('.olean' in name or name.endswith(('.ilean', '.ir'))):
                    continue
                file = directory / name
                target = UNION / file.relative_to(base)
                if target.exists() or target.is_symlink() or not file.is_file():
                    continue
                target.parent.mkdir(parents=True, exist_ok=True)
                target.symlink_to(file)
                count += 1
    for module in manifest['already_present']:
        if module.startswith('DifferentialGeometry.') and not (UNION / relative(module, '.olean')).is_file():
            raise ValueError(f'accepted object missing from union: {module}')
    return count


def load_receipts(module):
    subdir = RUNS / module
    return [json.loads(path.read_text()) for path in sorted(subdir.glob('*/receipt.json'))]


def prepare(manifest):
    if (manifest['unresolved'] or not manifest['order']
            or any(v['matches_in_code'] or v['matches_in_prose'] for v in manifest['modules'].values())):
        raise ValueError('the source audit did not pass')
    for directory in (RUNS, COPIES, UNION, TEMP):
        directory.mkdir(parents=True, exist_ok=True)
    count = link_existing(manifest)
    for module in manifest['order']:
        original = Path(manifest['modules'][module]['path'])
        if digest(original) != manifest['modules'][module]['sha256']:
            raise ValueError(f'audited source changed: {module}')
        copy = COPIES / relative(module, '.lean')
        if not copy.exists():
            copy.parent.mkdir(parents=True, exist_ok=True)
            shutil.copyfile(original, copy)
        if FORBIDDEN.search(copy.read_text()):
            raise ValueError(f'forbidden token in copy: {module}')
    print(f'Prepared read-only union with {count} new links', flush=True)


def build(manifest, module):
    history = load_receipts(module)
    source = COPIES / relative(module, '.lean')
    before = digest(source)
    if len(history) >= MAX_ATTEMPTS:
        raise ValueError(f'strike limit reached for {module}')
    command = [
        manifest['lean'], '-DautoImplicit=false', '-DmaxSynthPendingDepth=3',
        '-DmaxHeartbeats=8000000', '--root=' + str(COPIES), str(source),
    ]
    recipe = sha256(json.dumps(command).encode()).hexdigest()
    if any(item['watchdog_kill'] and item['source_sha256'] == before
           and item['recipe_sha256'] == recipe for item in history):
        raise ValueError(f'watchdog-killed build requires a changed source or recipe: {module}')
    out_dir = RUNS / module / f'{len(history)+1:03}'
    out_dir.mkdir(parents=True, exist_ok=False)
    shutil.copyfile(source, out_dir / 'source.lean.txt')
    log = out_dir / 'lean.log'
    out = out_dir / relative(module, '.olean').name
    command.extend(['-o', str(out)])
    env = dict(os.environ)
    env['LEAN_PATH'] = str(UNION) + ':' + manifest['base_path']
    env['TMPDIR'] = str(TEMP)
    for key in ('LEAN_SYSROOT', 'LEAN_SRC_PATH'):
        env.pop(key, None)

    utc = timestamp()
    start = time.monotonic()
    peak, kill = 0, None
    with log.open('w') as logfile:
        process = subprocess.Popen(command, env=env, cwd=SCOPE, stdout=logfile,
                                   stderr=subprocess.STDOUT, start_new_session=True)
        while process.poll() is None:
            rss = subprocess.run(['ps', '-o', 'rss=', '-p', str(process.pid)],
                                 capture_output=True, text=True).stdout.strip()
            peak = max(peak, int(rss) if rss.isdecimal() else 0)
            if peak > RSS_CAP_KIB or time.monotonic() - start > TIME_CAP:
                kill = 'RSS' if peak > RSS_CAP_KIB else 'TIME'
                try:
                    os.killpg(process.pid, signal.SIGTERM)
                    try:
                        process.wait(timeout=3)
                    except subprocess.TimeoutExpired:
                        os.killpg(process.pid, signal.SIGKILL)
                except ProcessLookupError:
                    pass
                break
            time.sleep(0.25)
        code = process.wait()
    seconds = round(time.monotonic() - start, 3)
    if kill:
        code = 124
    after = digest(source)
    if before != after:
        raise ValueError(f'source changed during build: {module}')
    output_hash = None
    if code == 0:
        output_hash = digest(out)
        dest = UNION / relative(module, '.olean')
        dest.parent.mkdir(parents=True, exist_ok=True)
        if dest.exists() or dest.is_symlink():
            raise ValueError(f'object would overwrite existing file: {dest}')
        for artifact in sorted(out_dir.glob(out.name + '*'), reverse=True):
            shutil.copyfile(artifact, dest.parent / artifact.name)
    receipt = {
        'module': module, 'attempt': len(history) + 1, 'started_at': utc,
        'finished_at': timestamp(), 'seconds': seconds, 'peak_rss_kib': peak,
        'exit_code': code, 'watchdog_kill': kill, 'command': command,
        'source_sha256': before, 'original_sha256': manifest['modules'][module]['sha256'],
        'recipe_sha256': recipe, 'object_sha256': output_hash, 'log_sha256': digest(log),
        'log': str(log.relative_to(SCOPE)),
    }
    (out_dir / 'receipt.json').write_text(json.dumps(receipt, indent=2) + '\n')
    return receipt


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument('--jobs', type=int, choices=(1, 2), default=2)
    parser.add_argument('--retry', action='append', default=[])
    args = parser.parse_args()
    manifest = json.loads(MANIFEST.read_text())
    prepare(manifest)
    modules = manifest['modules']
    compiled, failed = set(), set()
    for module in manifest['order']:
        obj = UNION / relative(module, '.olean')
        history = load_receipts(module)
        if obj.is_file():
            if not history or history[-1]['object_sha256'] != digest(obj):
                raise ValueError(f'missing matching receipt: {module}')
            compiled.add(module)
        elif history and module not in args.retry:
            failed.add(module)

    launched, running = set(compiled | failed), {}
    with ThreadPoolExecutor(max_workers=args.jobs) as work:
        while True:
            for module in manifest['order']:
                if len(running) >= args.jobs:
                    break
                dependencies = set(modules[module]['imports']) & modules.keys()
                if module in launched or not dependencies <= compiled:
                    continue
                future = work.submit(build, manifest, module)
                running[future] = module
                launched.add(module)
            if not running:
                break
            completed, _ = wait(running, return_when=FIRST_COMPLETED)
            for future in completed:
                module = running.pop(future)
                receipt = future.result()
                code = receipt['exit_code']
                (compiled if code == 0 else failed).add(module)
                summary = (f'{module} exit {code}, {receipt["seconds"]:.1f} s, '
                           f'{receipt["peak_rss_kib"] / 1024:.0f} MiB')
                print(f'{len(compiled)}/{len(modules)} {summary}', flush=True)
                with (SCOPE / 'PROGRESS.md').open('a') as f:
                    f.write(f'\n- {timestamp()[11:19]} UTC — T2 {summary}.\n')

    print(f'{len(compiled)} staged, {len(failed)} failed, '
          f'{len(modules) - len(compiled) - len(failed)} blocked.', flush=True)
    return int(len(compiled) != len(modules))


if __name__ == '__main__':
    raise SystemExit(main())
