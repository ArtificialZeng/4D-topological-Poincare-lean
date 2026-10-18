"""Capture read-only followup review tests; synthetic writes stay disposable."""
import ast
from datetime import datetime, timezone
import hashlib
import json
import os
from pathlib import Path
import re
import subprocess
import sys
import time

W = Path(__file__).resolve().parent
ROOT = W.parents[2]
FILES = ['tools/proof_orchestrator/core.py', 'tools/proof_orchestrator/validation.py',
         'tools/proof_orchestrator/workers.py', 'tests/test_worker_recovery.py',
         'tests/test_worker_slots.py', 'tests/test_workers.py', 'tests/test_validation.py']


def digest(p):
    return hashlib.sha256(p.read_bytes()).hexdigest()


def snapshot():
    return {name: {'sha256': digest(ROOT / name), 'bytes': (ROOT / name).stat().st_size}
            for name in FILES}


assert not (W / 'verification.json').exists(), 'Preserve earlier verification attempts.'
before = snapshot()
(W / 'FINAL_SOURCE_SNAPSHOT.json').write_text(json.dumps(before, indent=2) + '\n')
for name in FILES + [str((W / 'probes.py').relative_to(ROOT))]:
    ast.parse((ROOT / name).read_text(), feature_version=(3, 9))
scratch = W / 'scratch'
scratch.mkdir()
env = dict(os.environ, TMPDIR=str(scratch), PYTHONDONTWRITEBYTECODE='1')
commands = [('workers', [sys.executable, '-B', '-m', 'unittest', 'discover', '-s', 'tests',
                          '-p', 'test_worker*.py', '-v']),
            ('validation', [sys.executable, '-B', '-m', 'unittest', 'discover', '-s', 'tests',
                            '-p', 'test_validation.py', '-v']),
            ('independent', [sys.executable, '-B', str(W / 'probes.py')])]
results = []
for name, command in commands:
    start = time.monotonic()
    run = subprocess.run(command, cwd=ROOT, env=env, stdout=subprocess.PIPE,
                         stderr=subprocess.STDOUT, text=True, timeout=180)
    log = W / (name + '.log')
    log.write_text(run.stdout)
    count = re.search(r'Ran (\d+) tests? in ', run.stdout)
    results.append({'name': name, 'command': command, 'exit_code': run.returncode,
                    'seconds': time.monotonic() - start, 'log': str(log),
                    'log_sha256': digest(log), 'tests': int(count[1]) if count else None,
                    'skip_lines': [line for line in run.stdout.splitlines() if ' ... skipped ' in line]})
    print(name, run.returncode, results[-1]['tests'], flush=True)
after = snapshot()
status = 'PASS' if before == after and all(x['exit_code'] == 0 and x['tests'] for x in results) else 'FAIL'
record = {'status': status, 'recorded_utc': datetime.now(timezone.utc).isoformat(),
          'scope': 'independent delta review: PID publication and identical-added-contract assembly exception',
          'files_before': before, 'files_after': after, 'source_hashes_unchanged': before == after,
          'tests': results, 'total_tests': sum(x['tests'] or 0 for x in results),
          'independent_lease_mutation_subcases': 26, 'independent_pid_compatibility_subcases': 2,
          'independent_union_refusal_subcases': 2, 'python39_ast': True,
          'fixture_git_writes_only': True, 'production_git_or_process_operated': False,
          'real_model_invocations': 0, 'target_code_edits': 0,
          'reviewer_prior_authorship': 'Some baseline core/validation hardening authored earlier; these two deltas by root.',
          'resolved_additional_finding': 'First persisted lease comparison now also binds every non-PID field, including deadline.',
          'root_acceptance_claimed': False}
(W / 'verification.json').write_text(json.dumps(record, indent=2) + '\n')
print(json.dumps({'status': status, 'total_tests': record['total_tests'], 'unchanged': before == after}))
raise SystemExit(0 if status == 'PASS' else 1)
