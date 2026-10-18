"""Frozen pre-fix fast-forward hidden-WIP probe, disposable repositories only."""
import hashlib
import importlib.util
import json
import os
from pathlib import Path
import sys
import tempfile
from unittest.mock import patch

W = Path(__file__).resolve().parent
ROOT = W.parents[2]
sys.path.insert(0, str(ROOT))
OUT = W / "evidence/fast-forward-hidden-wip-probe"
OUT.mkdir(parents=True, exist_ok=True)
TMP = OUT / "temporary-fixtures"
TMP.mkdir(exist_ok=True)
tempfile.tempdir = str(TMP)
EXPECTED = {
    "tools/proof_orchestrator/core.py": "11683ebc27b4c5013b419c2ec3ce08642102b35a7ef18f154e2f01162125659f",
    "tests/test_worker_reuse.py": "c01d1de75ac25a1d2bc3099920f3e01b30427e7ccd19f77c5961879d093fe525",
}


def hashes():
    return {p: hashlib.sha256((ROOT / p).read_bytes()).hexdigest() for p in EXPECTED}


assert hashes() == EXPECTED, "Locked body changed before probe"
spec = importlib.util.spec_from_file_location("reviewed_worker_reuse_fixtures_ff", ROOT / "tests/test_worker_reuse.py")
fixtures = importlib.util.module_from_spec(spec)
spec.loader.exec_module(fixtures)
safe_env = fixtures.validation._env()
os.environ.clear()
os.environ.update(safe_env)
records = []

for flag in ["--assume-unchanged", "--skip-worktree"]:
    for operation in ["replace", "delete"]:
        h = fixtures.WorkerReuseTests(methodName="runTest")
        h.setUp()
        name = flag[2:] + "-" + operation
        case = OUT / name
        case.mkdir(exist_ok=True)
        try:
            if operation == "delete":
                h.integration = h.commit(h.root, {"README.md": None})
            worker = h.directory / "ff-worker"
            h.git(h.root, "worktree", "add", "-q", "-b", "auto/ff", str(worker), h.base)
            h.worker = worker
            h.worker_head = h.base
            h.engine.cfg["agents"]["codex"].update(worktree=str(worker), branch="auto/ff")
            path = worker / "README.md"
            hidden = ("Hidden fast-forward WIP: " + name + "\n").encode()
            h.git(worker, "update-index", flag, "--", "README.md")
            path.write_bytes(hidden)
            before = {"worker_head": h.head(worker), "integration_head": h.head(h.root),
                "index_tree": h.git(worker, "write-tree"),
                "status": h.git(worker, "status", "--porcelain"),
                "ls_files_v": h.git(worker, "ls-files", "-v", "--", "README.md"),
                "raw_file_sha256": hashlib.sha256(hidden).hexdigest()}
            (case / "physical-before.txt").write_bytes(hidden)
            calls = []
            original = fixtures.core.git

            def recording(repo, *args):
                if args[:1] == ("merge",):
                    calls.append({"args": list(args)})
                try:
                    result = original(repo, *args)
                    if args[:1] == ("merge",):
                        calls[-1].update(outcome="returned", output=result)
                    return result
                except Exception as exc:
                    if args[:1] == ("merge",):
                        calls[-1].update(outcome="raised", error_type=type(exc).__name__, error=str(exc))
                    raise

            error = None
            with patch.object(fixtures.core, "git", side_effect=recording):
                try:
                    result = h.prepare()
                    outcome = "returned_worktree"
                    assert result == worker
                except Exception as exc:
                    error = {"type": type(exc).__name__, "message": str(exc)}
                    outcome = "raised"
            raw = path.read_bytes() if path.exists() else None
            if raw is not None:
                (case / "physical-after.txt").write_bytes(raw)
            after = {"worker_head": h.head(worker), "integration_head": h.head(h.root),
                "index_tree": h.git(worker, "write-tree"),
                "status": h.git(worker, "status", "--porcelain"),
                "ls_files_v": h.git(worker, "ls-files", "-v", "--", "README.md"),
                "file_exists": path.exists(),
                "raw_file_sha256": hashlib.sha256(raw).hexdigest() if raw is not None else None}
            record = {"case": name, "flag": flag, "operation": operation,
                "git_version": h.git(worker, "--version"), "before": before, "after": after,
                "outcome": outcome, "error": error, "native_merge_calls": calls,
                "manual_wip_preserved": raw == hidden,
                "worker_head_preserved": before["worker_head"] == after["worker_head"],
                "integration_head_preserved": before["integration_head"] == after["integration_head"],
                "only_disposable_git_operations": True}
            records.append(record)
            (case / "observation.json").write_text(json.dumps(record, indent=2) + "\n")
            print(json.dumps({k: record[k] for k in ["case", "outcome", "error", "manual_wip_preserved", "worker_head_preserved"]}), flush=True)
        finally:
            h.doCleanups()

after_hashes = hashes()
assert after_hashes == EXPECTED, "Locked body changed during probe"
(OUT / "observations.json").write_text(json.dumps({
    "schema": "worker-reuse-peer/fast-forward-hidden-wip-probe/v1",
    "source_sha256_before": EXPECTED, "source_sha256_after": after_hashes,
    "records": records, "all_mutation_in_disposable_repositories": True,
    "manual_wip_lost_in_any_case": any(not r["manual_wip_preserved"] for r in records)
}, indent=2) + "\n")
