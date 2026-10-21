#!/usr/bin/env python3
"""Verify actual compiler receipt bindings and the actual all-owned gate log.

No compilation, Git operation, or dependency-bank scan is performed.
"""
import datetime
import hashlib
import json
import pathlib
import re

root = pathlib.Path(__file__).resolve().parent.parent
codex_scopes = root.parent


def digest(path):
    return hashlib.sha256(pathlib.Path(path).read_bytes()).hexdigest()


def check_receipt(path, source):
    receipt = json.loads(path.read_text())
    assert receipt["exit_code"] == 0, path
    assert not receipt["timed_out"], path
    assert digest(source) == receipt["source_sha256"] == receipt["source_sha256_after"], source
    for path_key, hash_key in [
        ("source_snapshot", "source_snapshot_sha256"),
        ("log_path", "log_sha256"),
        ("environment", "environment_sha256"),
        ("olean_path", "olean_sha256"),
    ]:
        assert digest(receipt[path_key]) == receipt[hash_key], (path, path_key)
    assert receipt["source_snapshot_sha256"] == receipt["source_sha256"], path
    return {
        "receipt": str(path),
        "receipt_sha256": digest(path),
        "source": str(source),
        "source_sha256": digest(source),
        "log": receipt["log_path"],
        "olean": receipt["olean_path"],
    }


owned = {}
for module in ["NativePBallMiddleTarget", "NativePBallMiddle", "AuditPBallMiddle"]:
    attempts = sorted((root / "build").glob(module + "-*.json"))
    assert attempts, module
    owned[module] = check_receipt(attempts[-1], root / "source" / (module + ".lean"))

freeze = json.loads((root / "TARGET_FREEZE.json").read_text())
assert owned["NativePBallMiddleTarget"]["source_sha256"] == freeze["target_source_sha256"]

provenance = json.loads((root / "PROVENANCE.json").read_text())
for source in provenance["read_only_native_sources"]:
    assert digest(source["path"]) == source["sha256"], source["path"]

suppliers = []
for scope, module, attempt in [
    ("native_cancel_p_inner_angular_exit", "NativePInnerAngularExitFinal", "001"),
    ("native_cancel_p_first_axial_entry", "NativePFirstAxialEntry", "002"),
    ("native_cancel_p_annulus_middle_entry_recovery", "NativePAnnulusMiddleEntryFinal", "005"),
]:
    base = codex_scopes / scope
    suppliers.append(check_receipt(
        base / "build" / (module + "-" + attempt + ".json"),
        base / "source" / (module + ".lean"),
    ))

log = pathlib.Path(owned["AuditPBallMiddle"]["log"]).read_text()
for marker in [
    "PBALL_MIDDLE_ALL_OWNED_PRIVATE_GENERATED_STD3_SAFETY_PASS",
    "PBALL_MIDDLE_EXACT_ORIGINAL_RAW_AND_ACTUAL_CHART_CONSUMERS_PASS",
]:
    assert marker in log, marker
counts = dict((name, int(count)) for name, count in
              re.findall(r"^MODULE\t(\S+)\t(\d+)$", log, flags=re.M))
assert set(counts) == {"NativePBallMiddleTarget", "NativePBallMiddle"}, counts
assert all(count > 0 for count in counts.values()), counts
total = int(re.search(r"^COUNT\t(\d+)$", log, flags=re.M)[1])
assert total == sum(counts.values()) == len(re.findall(r"^AUDIT\t", log, flags=re.M))
assert len(re.findall(r"^EXAMPLE_STD3_SAFETY\t", log, flags=re.M)) == 2

result = {
    "task": "LEAD-001",
    "checked_at": datetime.datetime.now(datetime.timezone.utc).isoformat(),
    "status": "PASS",
    "verification_script_sha256": digest(__file__),
    "owned_compiler_receipts": owned,
    "all_owned_module_counts": counts,
    "all_owned_count": total,
    "exact_consumers_checked": 2,
    "frozen_supplier_receipts_checked_without_recompilation": suppliers,
    "read_only_native_sources_unchanged": True,
    "target_source_unchanged_from_Target001": True,
    "leader_reported_target_commit": freeze["target_commit_sha"],
    "git_used": False,
    "independent_semantic_review": "PENDING",
}
destination = root / "build" / "verification.json"
destination.write_text(json.dumps(result, indent=2) + "\n")
print("PASS: current source/snapshot/environment/log/object receipt bindings;")
print(f"ALL{total} owned declarations, std3/safety, and both exact consumers.")
print(destination)
