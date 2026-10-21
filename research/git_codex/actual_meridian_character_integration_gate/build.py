"""One fresh assembly of exactly eight frozen sources and one mechanical gate.

Inherited dependency objects are read-only. No Lake, ancestor build, Git, or
state/UI operation is performed. Receipts and logs are append-only.
"""
import hashlib
import json
import os
from pathlib import Path
import subprocess
import sys
import time

SCOPE = Path(__file__).resolve().parent


def sha(path):
    return hashlib.sha256(Path(path).read_bytes()).hexdigest()


def main():
    plan = json.loads((SCOPE / 'source-manifest.json').read_text())
    settings = json.loads((SCOPE / 'environment.json').read_text())
    env = dict(os.environ)
    env['LEAN_PATH'] = settings['LEAN_PATH']
    env.pop('LEAN_SYSROOT', None)
    env.pop('LEAN_SRC_PATH', None)
    lean = settings['lean']
    modules = plan['actual_import_order'] + ['IntegrationGate']
    if len(sys.argv) == 2:
        assert sys.argv[1] == 'gate-only'
        modules = ['IntegrationGate']
    else:
        assert not any((SCOPE / 'objects').iterdir()), 'fresh assembly requires initially empty objects'
    version = subprocess.run([lean, '--version'], env=env, stdout=subprocess.PIPE,
                             stderr=subprocess.STDOUT, check=True)
    (SCOPE / 'logs/compiler-version.log').write_bytes(version.stdout)
    expected = {r['module']: r for r in plan['sources']}
    for module in modules:
        source = SCOPE / 'source' / (module + '.lean')
        if module in expected:
            assert sha(source) == expected[module]['sha256']
            assert sha(expected[module]['original_source']) == expected[module]['sha256']
        attempt = 1
        while (SCOPE / 'receipts' / f'{module}-{attempt:03}.json').exists():
            attempt += 1
        tag = f'{module}-{attempt:03}'
        obj = SCOPE / 'objects' / (module + '.olean')
        if module != 'IntegrationGate':
            assert not obj.exists(), f'owned object already present: {obj}'
        cmd = [lean, '-DautoImplicit=false', '-DmaxHeartbeats=8000000',
               '--root=' + str(SCOPE / 'source'), str(source), '-o', str(obj)]
        before = sha(source)
        started = time.monotonic()
        result = subprocess.run(cmd, cwd=SCOPE / 'source', env=env,
                                stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
        log = SCOPE / 'logs' / (tag + '.log')
        log.write_bytes(result.stdout)
        receipt = {
            'module': module, 'attempt': tag, 'source': str(source),
            'source_sha256_before': before, 'source_sha256_after': sha(source),
            'command': cmd, 'cwd': str(SCOPE / 'source'),
            'LEAN_PATH': env['LEAN_PATH'], 'exit_code': result.returncode,
            'seconds': time.monotonic() - started, 'log': str(log),
            'log_sha256': sha(log), 'compiler': lean,
            'compiler_version': version.stdout.decode().strip(),
            'output_object': str(obj), 'output_sha256': sha(obj) if obj.exists() else None,
            'ancestor_rebuild': False, 'old_author_object_reuse': False,
            'fresh_math_module': module != 'IntegrationGate',
        }
        assert before == receipt['source_sha256_after']
        (SCOPE / 'receipts' / (tag + '.json')).write_text(json.dumps(receipt, indent=2) + '\n')
        print(json.dumps({'attempt': tag, 'exit_code': result.returncode,
                          'seconds': receipt['seconds'], 'log_bytes': len(result.stdout)}), flush=True)
        if result.returncode:
            (SCOPE / 'receipts' / (tag + '.lean.txt')).write_bytes(source.read_bytes())
            diagnostic_lines = [line for line in result.stdout.decode().splitlines()
                                if 'error' in line.lower() or 'warning' in line.lower()]
            print('\n'.join(diagnostic_lines[:30]), flush=True)
            return result.returncode
    return 0


if __name__ == '__main__':
    sys.exit(main())
