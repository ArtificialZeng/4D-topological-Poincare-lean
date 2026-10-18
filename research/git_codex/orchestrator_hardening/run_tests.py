"""Reproduce the bounded local software checks; never operate live scheduler state."""
import ast
import hashlib
import json
from pathlib import Path
import re
import subprocess
import sys

REPO = Path(__file__).resolve().parents[3]
OUT = Path(__file__).resolve().parent
FILES = [
    'tools/proof_orchestrator/core.py', 'tools/proof_orchestrator/validation.py',
    'tools/proof_orchestrator/workers.py', 'tools/proof_orchestrator/intake.py',
    'tools/orchestrate.py', 'tests/test_orchestrator_hardening.py',
    'tests/test_validation.py', 'tests/test_workers.py', 'tests/test_intake.py',
    'tools/proof_orchestrator/tests/test_core.py',
    'tools/proof_orchestrator/tests/test_scheduler.py',
]


def hashes():
    return {name: hashlib.sha256((REPO / name).read_bytes()).hexdigest() for name in FILES}


def main():
    before = hashes()
    for name in FILES:
        ast.parse((REPO / name).read_text(), filename=name, feature_version=9)
    runs = []
    for suite, directory in [('application', 'tests'), ('scheduler', 'tools/proof_orchestrator/tests')]:
        argv = [sys.executable, '-B', '-m', 'unittest', 'discover', '-s', directory, '-v']
        proc = subprocess.run(argv, cwd=REPO, stdout=subprocess.PIPE, stderr=subprocess.STDOUT,
                              text=True, timeout=300)
        log = OUT / (suite + '-final.txt')
        log.write_text(proc.stdout)
        summary = re.search(r'Ran (\d+) tests? in ([0-9.]+)s', proc.stdout)
        runs.append({'suite': suite, 'argv': argv, 'exit_code': proc.returncode,
                     'log': log.name, 'count': int(summary[1]) if summary else None,
                     'seconds': float(summary[2]) if summary else None,
                     'skips': len(re.findall(r'\.\.\. skipped ', proc.stdout))})
        print(suite + ': exit ' + str(proc.returncode), flush=True)
        print('\n'.join(proc.stdout.splitlines()[-6:]), flush=True)
    after = hashes()
    result = {'schema': 'orchestrator-hardening-tests/v1', 'python': sys.version,
              'status': 'PASS' if before == after and all(x['exit_code'] == 0 for x in runs) else 'FAIL',
              'python39_syntax_checked': True, 'source_sha256_before': before,
              'source_sha256_after': after, 'source_unchanged': before == after, 'runs': runs}
    (OUT / 'test-results.json').write_text(json.dumps(result, indent=2) + '\n')
    return 0 if result['status'] == 'PASS' else 1


if __name__ == '__main__':
    sys.exit(main())
