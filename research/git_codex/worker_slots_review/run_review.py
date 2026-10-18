"""Record bounded independent slot-review tests without models or Git commands."""
import datetime
import hashlib
import json
from pathlib import Path
import subprocess
import sys
import time

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[2]
FILES = [
    'tools/proof_orchestrator/core.py',
    'tools/proof_orchestrator/workers.py',
    'tools/orchestrate.py',
    'tests/test_worker_slots.py',
    'tests/test_worker_recovery.py',
]


def snapshot():
    return {name: {'sha256': hashlib.sha256((ROOT / name).read_bytes()).hexdigest(),
                   'bytes': (ROOT / name).stat().st_size} for name in FILES}


before = snapshot()
(HERE / 'FINAL_SOURCE_SNAPSHOT.json').write_text(json.dumps(before, indent=2) + '\n')
commands = [
    ('slots', [sys.executable, '-B', '-m', 'unittest', 'discover', '-s', 'tests',
               '-p', 'test_worker_slots.py', '-v']),
    ('recovery', [sys.executable, '-B', '-m', 'unittest', 'discover', '-s', 'tests',
                  '-p', 'test_worker_recovery.py', '-v']),
    ('independent', [sys.executable, '-B', str(HERE / 'probe_slots.py')]),
]
results = []
for name, command in commands:
    started = time.monotonic()
    result = subprocess.run(command, cwd=ROOT, stdout=subprocess.PIPE,
                            stderr=subprocess.STDOUT, text=True, timeout=60)
    log = HERE / (name + '.log')
    log.write_text(result.stdout)
    results.append({'name': name, 'command': command, 'exit_code': result.returncode,
                    'seconds': time.monotonic() - started, 'log': str(log),
                    'log_sha256': hashlib.sha256(log.read_bytes()).hexdigest()})
after = snapshot()
status = 'PASS' if before == after and all(x['exit_code'] == 0 for x in results) else 'FAIL'
record = {'status': status, 'scope': 'independent code review of slot delta; no model or Git invocation',
          'created_at': datetime.datetime.now(datetime.timezone.utc).isoformat(),
          'files_before': before, 'files_after': after, 'source_hashes_unchanged': before == after,
          'tests': results, 'count': {'slots': 8, 'recovery': 4, 'independent': 8, 'total': 20},
          'prior_authorship': 'Reviewer previously contributed baseline hardening; new slot implementation is by root.',
          'resolved_finding': 'New leases now bind worker_branch; pre-slot legacy leases retain documented fallback.',
          'not_claimed': ['live parallel model execution', 'service deployment', 'mathematical theorem review',
                          'root or Claude acceptance', 'full integration suite rerun']}
(HERE / 'verification.json').write_text(json.dumps(record, indent=2) + '\n')
print(json.dumps({'status': status, 'tests': record['count'], 'source_hashes_unchanged': before == after}))
raise SystemExit(0 if status == 'PASS' else 1)
