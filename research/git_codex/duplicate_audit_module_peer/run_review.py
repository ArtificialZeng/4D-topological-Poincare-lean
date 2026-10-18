"""Run the immutable software review; writes only review evidence/temp fixtures."""
import ast
from datetime import datetime, timezone
import hashlib
import json
import os
from pathlib import Path
import re
import shutil
import subprocess
import sys
import time

W = Path(__file__).resolve().parent
ROOT = W.parents[2]
A = W.parent / 'duplicate_audit_module_design'
E = W / 'evidence'
sha = lambda p: hashlib.sha256(Path(p).read_bytes()).hexdigest()
read = lambda p: json.loads(Path(p).read_text())
assert not E.exists(), 'Do not overwrite a prior review attempt.'
frozen = read(A / 'FINAL_FREEZE.json')['files']
assert sha(A / 'FINAL_FREEZE.json') == 'b0c395b780ffdf2a74ab377944c2c4cb0846e29a856e02ee0c9a889cfb07b7f0'
for p, digest in frozen.items():
    assert sha(p) == digest, ('Author frozen input changed', p)
source_hashes = read(A / 'SOURCE_FREEZE.json')['sources']
assert source_hashes == {
    str(ROOT / 'tools/proof_orchestrator/validation.py'): '4650927fdc4a1bfb433e61b91acce7bec373750140a7621aa8f3a044b1c2b16b',
    str(ROOT / 'tests/test_validation.py'): 'a0cd9c6b9c2724401657ba8e837ede10522136a54447607dba7a23c4149a83ff'}
for p in [*map(Path, source_hashes), W / 'test_independent_aliases.py', Path(__file__)]:
    ast.parse(p.read_text(), feature_version=(3, 9))
E.mkdir()
temp = E / 'temporary-test-fixtures'
temp.mkdir()
save = lambda n, d: (E / n).write_text(json.dumps(d, indent=2, ensure_ascii=False) + '\n')
save('author-freeze-checks.json', frozen)
tracked = set(map(Path, frozen)) | {A / 'FINAL_FREEZE.json', Path(__file__),
    W / 'test_independent_aliases.py', ROOT / 'coord/LOCAL_ENVIRONMENT.json',
    W / 'validation-before.py.txt', W / 'test-validation-before.py.txt'}
local = read(ROOT / 'coord/LOCAL_ENVIRONMENT.json')
tracked.add(Path(local['lean']).resolve())
before = {str(p): sha(p) for p in sorted(tracked)}
save('hashes-before.json', before)
env = {k: v for k, v in os.environ.items() if k in {
    'PATH', 'HOME', 'USER', 'LOGNAME', 'LANG', 'LC_ALL', 'LC_CTYPE', 'TZ'}}
env.update(TMPDIR=str(temp), TMP=str(temp), TEMP=str(temp), PYTHONDONTWRITEBYTECODE='1')
runs = []
skip_pattern = r'(?m)^.*\.\.\. skipped\b|^OK\s*\([^)]*skipped='


def run(label, arguments, timeout):
    started = time.monotonic()
    command = [sys.executable, '-B', *arguments]
    result = subprocess.run(command, cwd=ROOT, env=env, capture_output=True, text=True, timeout=timeout)
    log = result.stdout + result.stderr
    (E / (label + '.log')).write_text(log)
    count = re.search(r'Ran (\d+) tests? in ([0-9.]+)s', log)
    row = {'label': label, 'command': command, 'cwd': str(ROOT), 'exit_code': result.returncode,
           'seconds': time.monotonic() - started, 'tests': int(count[1]) if count else None,
           'log_sha256': sha(E / (label + '.log')), 'skip_present': bool(re.search(skip_pattern, log))}
    runs.append(row)
    save('runs.json', runs)
    print(json.dumps(row), flush=True)
    assert result.returncode == 0 and count and not row['skip_present'], log[-9000:]
    return log


previous = W / 'attempts/01-summary-parser-false-positive/evidence'
if '--reuse-completed-suite' in sys.argv:
    # The first suite really exited zero; only its reviewer's skip detector
    # failed. Preserve that run rather than inventing a second invocation.
    prior_before = read(previous / 'hashes-before.json')
    for p, digest in prior_before.items():
        if p != str(Path(__file__)):
            assert sha(p) == digest, ('Passing suite input drift', p)
    row = read(previous / 'runs.json')[0]
    assert row['exit_code'] == 0 and row['tests'] == 36
    assert sha(previous / 'independent-validation-suite.log') == row['log_sha256']
    suite = (previous / 'independent-validation-suite.log').read_text()
    assert not re.search(skip_pattern, suite)
    assert re.search(r'(?m)^OK$', suite)
    shutil.copyfile(previous / 'independent-validation-suite.log', E / 'independent-validation-suite.log')
    row.update(skip_present=False, reused_actual_completed_run=True,
               original_run_record=str(previous / 'runs.json'))
    runs.append(row)
    save('runs.json', runs)
    print('Reconfirmed and retained actual passing36-test run; no suite rerun claimed.', flush=True)
else:
    suite = run('independent-validation-suite', ['-m', 'unittest', 'discover', '-s', 'tests',
                                              '-p', 'test_validation.py', '-v'], 180)
assert runs[-1]['tests'] == 36
native_line = next(line for line in suite.splitlines() if line.startswith('REAL_DUPLICATE_AUDIT_FIXTURE '))
real_fixture = json.loads(native_line.split(' ', 1)[1])
assert real_fixture['compile_exit_codes'] == [0, 0, 0]
assert real_fixture['zero_owned_exit_codes'] == [0, 0]
assert real_fixture['native_math_owned'] == 1
assert 'fixture-only' not in real_fixture['tool_version']
run('reviewer-added-negatives', [str(W / 'test_independent_aliases.py'), '-v'], 120)
assert runs[-1]['tests'] == 2
after = {str(p): sha(p) for p in sorted(tracked)}
save('hashes-after.json', after)
assert before == after, 'Frozen source, author evidence or compiler changed during review.'
assert not list(temp.iterdir()), 'A disposable test fixture was unexpectedly left behind.'
verification = {
    'status': 'CODEX_INTERNAL_NONAUTHOR_ALIAS_PATCH_SAFETY_PASS',
    'recorded_utc': datetime.now(timezone.utc).isoformat(),
    'source_hashes': source_hashes, 'reviewer_authored_alias_patch': False,
    'reviewer_authored_old_baseline_primitives': True,
    'independent_suite_tests': 36, 'reviewer_added_negative_tests': 2, 'skipped': 0,
    'all_tests_exit_zero': True, 'python39_ast_pass': True,
    'real_official_435_positive_duplicate_fixture': real_fixture,
    'real_private_owner_alias_rejected': True,
    'three_identical_copies_all_compiled_and_audited': True,
    'omitted_third_source_rejected_by_exact_changed_source_inventory': True,
    'alias_receipt_for_different_candidate_sha_rejected': True,
    'source_and_author_freeze_hashes_unchanged': True,
    'author_frozen_files_checked': len(frozen), 'tracked_hash_count': len(before),
    'project_git_operations': False, 'disposable_fixture_git_plumbing': True,
    'fixture_locations_under_this_review_directory': True,
    'claude_or_model_calls': False, 'integration_deployed': False,
    'actual_CX001_gate_run': False, 'mathematical_milestone_closed': False,
    'production_source_changes_by_reviewer': False,
    'archived_test_receipts_reusable_for_project_acceptance': False, 'runs': runs}
save('verification.json', verification)
(W / 'verification.json').write_text(json.dumps(verification, indent=2) + '\n')
print(json.dumps({k: verification[k] for k in ['status', 'independent_suite_tests',
      'reviewer_added_negative_tests', 'author_frozen_files_checked', 'tracked_hash_count']}, indent=2), flush=True)
