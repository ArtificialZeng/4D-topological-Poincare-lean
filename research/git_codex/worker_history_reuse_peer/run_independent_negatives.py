"""Run reviewer tests against exact revision-2 bodies, with isolated fixtures."""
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
E = W / "evidence/independent-negatives-revision-2"
assert not E.exists(), "Retain previous attempts instead of overwriting"
EXPECTED = {
    "tools/proof_orchestrator/core.py": "caedf782e201b711c62269cbac83aaec0eca615b098111900560b5fa328d790d",
    "tests/test_worker_reuse.py": "73c46b5572247fa5678414d5898875be842f6a011140543273e8af4d399222f4",
}
sha = lambda p: hashlib.sha256(Path(p).read_bytes()).hexdigest()
tracked = {ROOT / p for p in EXPECTED} | {
    ROOT / "tools/proof_orchestrator/validation.py", W / "test_independent_reuse.py",
    Path(__file__), ROOT / "research/git_codex/worker_history_reuse/revision-2/SOURCE_FREEZE.json"}
before = {str(p): sha(p) for p in sorted(tracked)}
assert all(before[str(ROOT / p)] == expected for p, expected in EXPECTED.items())
for p in [ROOT / p for p in EXPECTED] + [Path(__file__), W / "test_independent_reuse.py"]:
    ast.parse(p.read_text(), feature_version=(3, 9))
E.mkdir(parents=True)
temp = E / "temporary-test-fixtures"
temp.mkdir()
save = lambda name, value: (E / name).write_text(json.dumps(value, indent=2) + "\n")
save("hashes-before.json", before)
env = {k: v for k, v in os.environ.items() if k in {
    "PATH", "HOME", "USER", "LOGNAME", "LANG", "LC_ALL", "LC_CTYPE", "TZ"}}
env.update(TMPDIR=str(temp), TMP=str(temp), TEMP=str(temp), PYTHONDONTWRITEBYTECODE="1",
           GIT_CONFIG_NOSYSTEM="1", GIT_CONFIG_GLOBAL=os.devnull, GIT_CONFIG_SYSTEM=os.devnull,
           GIT_TERMINAL_PROMPT="0", GIT_LITERAL_PATHSPECS="1")
command = [sys.executable, "-B", str(W / "test_independent_reuse.py"), "-v"]
started = time.monotonic()
result = subprocess.run(command, cwd=ROOT, env=env, capture_output=True, text=True, timeout=180)
log = result.stdout + result.stderr
(E / "tests.log").write_text(log)
after = {str(p): sha(p) for p in sorted(tracked)}
save("hashes-after.json", after)
summary = re.search(r"Ran (\d+) tests? in ([0-9.]+)s", log)
skipped = bool(re.search(r"(?m)^.*\.\.\. skipped\b|^OK\s*\([^)]*skipped=", log))
passed = result.returncode == 0 and summary is not None and int(summary[1]) == 12 and not skipped
receipt = {"status": "PASS" if passed and before == after else "FAIL",
    "recorded_utc": datetime.now(timezone.utc).isoformat(), "command": command,
    "cwd": str(ROOT), "exit_code": result.returncode, "seconds": time.monotonic() - started,
    "test_methods": int(summary[1]) if summary else None, "skipped": skipped,
    "input_hashes_fixed": before == after, "source_sha256": EXPECTED,
    "log_sha256": sha(E / "tests.log"), "python39_ast_pass": True,
    "all_git_mutation_disposable_fixture_only": True, "shared_git_or_state_operations": False,
    "synthetic_software_acceptances_only": True, "model_calls": False,
    "temporary_fixtures_cleaned": not list(temp.iterdir())}
save("verification.json", receipt)
print(json.dumps(receipt, indent=2), flush=True)
assert receipt["status"] == "PASS" and receipt["temporary_fixtures_cleaned"], log[-12000:]
