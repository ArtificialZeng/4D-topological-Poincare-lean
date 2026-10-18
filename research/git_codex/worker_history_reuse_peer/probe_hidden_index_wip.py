"""Actual disposable-repository probes, not production Git/state operations."""
import hashlib
import importlib.util
import json
from pathlib import Path
import sys
import tempfile

W = Path(__file__).resolve().parent
ROOT = W.parents[2]
sys.path.insert(0, str(ROOT))
OUT = W / "evidence/hidden-index-wip-probe"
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


assert hashes() == EXPECTED, "Locked author body changed before probe"
spec = importlib.util.spec_from_file_location("reviewed_worker_reuse_fixtures", ROOT / "tests/test_worker_reuse.py")
fixtures = importlib.util.module_from_spec(spec)
spec.loader.exec_module(fixtures)
git = fixtures.validation._git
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
            path = h.worker / "README.md"
            head_blob = fixtures.validation._blob(h.worker, h.worker_head, "README.md")
            hidden = ("Hidden manual WIP: " + name + "\n").encode()
            h.git(h.worker, "update-index", flag, "--", "README.md")
            path.write_bytes(hidden)
            before = {
                "worker_head": h.head(h.worker), "integration_head": h.head(h.root),
                "index_tree": h.git(h.worker, "write-tree"),
                "status": h.git(h.worker, "status", "--porcelain"),
                "ls_files_v": h.git(h.worker, "ls-files", "-v", "--", "README.md"),
                "raw_file_sha256": hashlib.sha256(path.read_bytes()).hexdigest(),
                "head_blob_sha256": hashlib.sha256(head_blob).hexdigest(),
            }
            (case / "physical-before.txt").write_bytes(hidden)
            (case / "head-blob.txt").write_bytes(head_blob)
            merge_calls = []
            original = fixtures.validation._git

            def recording(repo, *args, **kwargs):
                result = original(repo, *args, **kwargs)
                if "merge" in args:
                    merge_calls.append({"args": list(args), "returncode": result.returncode,
                        "stdout": result.stdout.decode(errors="replace"),
                        "stderr": result.stderr.decode(errors="replace")})
                return result

            error = None
            with fixtures.patch.object(fixtures.validation, "_git", side_effect=recording):
                try:
                    result = h.prepare()
                    outcome = "returned_worktree"
                    assert result == h.worker
                except Exception as exc:
                    error = {"type": type(exc).__name__, "message": str(exc)}
                    outcome = "raised"
            exists = path.exists()
            after_raw = path.read_bytes() if exists else None
            if exists:
                (case / "physical-after.txt").write_bytes(after_raw)
            after = {
                "worker_head": h.head(h.worker), "integration_head": h.head(h.root),
                "index_tree": h.git(h.worker, "write-tree"),
                "status": h.git(h.worker, "status", "--porcelain"),
                "ls_files_v": h.git(h.worker, "ls-files", "-v", "--", "README.md"),
                "file_exists": exists,
                "raw_file_sha256": hashlib.sha256(after_raw).hexdigest() if exists else None,
                "merge_head_exists": (Path(h.git(h.worker, "rev-parse", "--git-path", "MERGE_HEAD"))).exists(),
            }
            record = {"case": name, "flag": flag, "operation": operation,
                "git_version": h.git(h.worker, "--version"), "before": before, "after": after,
                "outcome": outcome, "error": error, "native_merge_calls": merge_calls,
                "manual_wip_preserved": after_raw == hidden,
                "worker_head_preserved": after["worker_head"] == before["worker_head"],
                "integration_head_preserved": after["integration_head"] == before["integration_head"],
                "synthetic_software_acceptances_only": True, "shared_project_git_operations": False}
            records.append(record)
            (case / "observation.json").write_text(json.dumps(record, indent=2) + "\n")
            print(json.dumps({k: record[k] for k in ["case", "outcome", "error", "manual_wip_preserved", "worker_head_preserved"]}), flush=True)
        finally:
            h.doCleanups()

after_hashes = hashes()
assert after_hashes == EXPECTED, "Locked author body changed during probe"
payload = {"schema": "worker-reuse-peer/hidden-index-wip-probe/v1", "source_sha256": EXPECTED,
    "source_sha256_after": after_hashes, "records": records,
    "all_mutation_in_disposable_repositories": True,
    "manual_wip_lost_in_any_case": any(not r["manual_wip_preserved"] for r in records)}
(OUT / "observations.json").write_text(json.dumps(payload, indent=2) + "\n")
