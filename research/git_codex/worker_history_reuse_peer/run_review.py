"""Independent final software suites, immutable inputs and disposable fixtures."""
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
E = W / "evidence/final-review-gate"
LOCK = W / "REVISED_INPUT_LOCK.json"
assert not E.exists(), "Keep previous evidence; do not overwrite attempts"
sha = lambda path: hashlib.sha256(Path(path).read_bytes()).hexdigest()
read = lambda path: json.loads(Path(path).read_text())
lock = read(LOCK)
author_final = Path(lock["author_final"])
assert sha(author_final) == lock["author_final_sha256"]
frozen = read(author_final)["artifacts"]


def absolute(path):
    p = Path(path)
    return p if p.is_absolute() else ROOT / p


for path, expected in frozen.items():
    assert sha(absolute(path)) == expected, ("Author final input changed", path)
expected_sources = {
    "tools/proof_orchestrator/core.py": "caedf782e201b711c62269cbac83aaec0eca615b098111900560b5fa328d790d",
    "tests/test_worker_reuse.py": "73c46b5572247fa5678414d5898875be842f6a011140543273e8af4d399222f4",
}
assert lock["sources"] == expected_sources
for path, expected in expected_sources.items():
    assert sha(ROOT / path) == expected
negative_dir = W / "evidence/independent-negatives-revision-2"
negative = read(negative_dir / "verification.json")
assert negative["status"] == "PASS" and negative["test_methods"] == 12
assert negative["source_sha256"] == expected_sources
assert negative["log_sha256"] == sha(negative_dir / "tests.log")
assert negative["input_hashes_fixed"] and negative["temporary_fixtures_cleaned"]
negative_inputs = read(negative_dir / "hashes-after.json")
for path, expected in negative_inputs.items():
    assert sha(path) == expected, ("Actual negative run inputs changed", path)
tracked = {absolute(p) for p in frozen} | {author_final, LOCK, Path(__file__),
    W / "test_independent_reuse.py", W / "run_independent_negatives.py",
    negative_dir / "verification.json", negative_dir / "tests.log"}
tracked |= set((ROOT / "tools/proof_orchestrator").rglob("*.py"))
tracked |= set((ROOT / "tests").glob("*.py"))
tracked |= {ROOT / "tools/orchestrate.py", ROOT / "tools/lean_check.py", ROOT / "coord/LOCAL_ENVIRONMENT.json"}
local = read(ROOT / "coord/LOCAL_ENVIRONMENT.json")
tracked.add(Path(local["lean"]).resolve())
for path in sorted(tracked):
    if path.suffix == ".py":
        ast.parse(path.read_text(), feature_version=(3, 9))
before = {str(path): sha(path) for path in sorted(tracked)}
E.mkdir(parents=True)
temp = E / "temporary-test-fixtures"
temp.mkdir()
save = lambda name, value: (E / name).write_text(json.dumps(value, indent=2) + "\n")
save("author-frozen-artifacts.json", frozen)
save("hashes-before.json", before)
env = {k: v for k, v in os.environ.items() if k in {
    "PATH", "HOME", "USER", "LOGNAME", "LANG", "LC_ALL", "LC_CTYPE", "TZ"}}
env.update(TMPDIR=str(temp), TMP=str(temp), TEMP=str(temp), PYTHONDONTWRITEBYTECODE="1",
           GIT_CONFIG_NOSYSTEM="1", GIT_CONFIG_GLOBAL=os.devnull, GIT_CONFIG_SYSTEM=os.devnull,
           GIT_TERMINAL_PROMPT="0", GIT_LITERAL_PATHSPECS="1")
runs = []
save("environment-policy.json", {"inherited_names_only": sorted(k for k in env if k in os.environ),
    "git_global_and_system_config_disabled": True, "temporary_root": str(temp),
    "credential_values_recorded": False, "python": sys.version, "executable": sys.executable})


def run(label, arguments, timeout):
    command = [sys.executable, "-B", *arguments]
    started = time.monotonic()
    result = subprocess.run(command, cwd=ROOT, env=env, capture_output=True, text=True, timeout=timeout)
    log = result.stdout + result.stderr
    path = E / (label + ".log")
    path.write_text(log)
    count = re.search(r"Ran (\d+) tests? in ([0-9.]+)s", log)
    skipped = bool(re.search(r"(?m)^.*\.\.\. skipped\b|^OK\s*\([^)]*skipped=", log))
    row = {"label": label, "command": command, "cwd": str(ROOT), "exit_code": result.returncode,
        "seconds": time.monotonic() - started, "tests": int(count[1]) if count else None,
        "skipped": skipped, "log_sha256": sha(path)}
    runs.append(row)
    save("runs.json", runs)
    print(json.dumps(row), flush=True)
    assert result.returncode == 0 and count and not skipped and re.search(r"(?m)^OK$", log), log[-12000:]
    return row


passed = False
try:
    root_tests = run("independent-complete-root-suite", ["-m", "unittest", "discover", "-s", "tests", "-v"], 300)
    internal_tests = run("independent-orchestrator-core-suite", ["-m", "unittest", "discover", "-s", "tools/proof_orchestrator/tests", "-v"], 120)
    passed = True
finally:
    after = {str(path): sha(path) for path in sorted(tracked)}
    save("hashes-after.json", after)
    save("attempt-outcome.json", {"suites_passed": passed, "input_hashes_fixed": before == after,
        "temporary_fixtures_cleaned": not list(temp.iterdir()), "runs": runs})
assert before == after, "Frozen source, author records, tests or compiler changed"
assert not list(temp.iterdir()), "Disposable fixture unexpectedly left behind"
verification = {
    "status": "CODEX_INTERNAL_NONAUTHOR_WORKER_REUSE_REVISION2_SAFETY_PASS",
    "recorded_utc": datetime.now(timezone.utc).isoformat(), "source_sha256": expected_sources,
    "reviewer_authored_new_patch": False, "reviewer_authored_old_baseline_hardening": True,
    "author_final": str(author_final), "author_final_sha256": sha(author_final),
    "author_frozen_artifact_count": len(frozen), "tracked_hash_count": len(before),
    "source_and_author_hashes_fixed": before == after, "python39_ast_pass": True,
    "root_suite_tests": root_tests["tests"], "internal_core_suite_tests": internal_tests["tests"],
    "reviewer_added_test_methods": negative["test_methods"], "skipped": 0,
    "reviewer_negative_run": str(negative_dir / "verification.json"),
    "reviewer_negative_receipt_sha256": sha(negative_dir / "verification.json"),
    "reviewer_negatives_reused_exact_actual_run": True,
    "first_frozen_revision_independently_rejected": True,
    "old_hidden_wip_actual_probe": str(W / "evidence/hidden-index-wip-probe/observations.json"),
    "old_fast_forward_actual_probe": str(W / "evidence/fast-forward-hidden-wip-probe/observations.json"),
    "new_guard_rejects_hidden_content_mode_and_missing_leaves_before_native_merge": True,
    "all_git_mutations_disposable_fixtures_only": True,
    "project_git_or_task_state_operations": False, "production_changes_by_reviewer": False,
    "claude_or_model_calls": False, "integration_deployed": False,
    "real_auto_codex_reconciled": False, "mathematical_milestone_closed": False,
    "synthetic_software_acceptances_are_not_mathematical_receipts": True,
    "os_sandbox_or_arbitrary_external_writer_race_proof_claimed": False,
    "runs": runs}
save("verification.json", verification)
(W / "verification.json").write_text(json.dumps(verification, indent=2) + "\n")
print(json.dumps({k: verification[k] for k in ["status", "root_suite_tests", "internal_core_suite_tests",
    "reviewer_added_test_methods", "author_frozen_artifact_count", "tracked_hash_count"]}, indent=2), flush=True)
