"""Check source-matched probes, official objects, and the final audit marker."""
import hashlib
import json
from pathlib import Path

scope = Path(__file__).resolve().parent.parent
modules = {
    "B7WhiskerBaseChange": "base",
    "B7SharedOutsideWhiskers": "shared",
    "B7SharedEndLoops": "end",
    "B7SharedConjugacy": "conjugacy",
    "B7SharedCoreRead": "core",
    "B7SharedOtherCylinder": "other",
    "B7SharedAnnularSlide": "annular",
    "B7SharedJointComparison": "joint",
    "B7SharedLegacyWhisker": "legacy",
    "B7SharedAnnularLongitude": "longitude",
    "AuditB7SharedWhiskers": "audit",
}

def digest(path):
    return hashlib.sha256(Path(path).read_bytes()).hexdigest()

def relative(path):
    return str(Path(path).relative_to(scope))

def check(module, tag):
    source = scope / "source" / f"{module}.lean"
    source_hash = digest(source)
    receipts = sorted((scope / "build").glob(f"{module}-*.json"))
    assert 0 < len(receipts) <= 3, module
    receipt_file = receipts[-1]
    receipt = json.loads(receipt_file.read_text())
    assert receipt["exit_code"] == 0 and receipt["watchdog_kill"] is None, module
    assert "-DmaxHeartbeats=8000000" in receipt["command"], module
    assert source_hash == receipt["source_sha256"] == receipt["source_sha256_after"], module
    assert source_hash == digest(receipt["source_snapshot"]) == receipt["source_snapshot_sha256"], module
    assert digest(receipt["log_path"]) == receipt["log_sha256"], module
    assert digest(receipt["olean_path"]) == receipt["olean_sha256"], module
    assert digest(receipt["environment"]) == receipt["environment_sha256"], module
    guards = sorted((scope / "dev/guard").glob(f"{tag}-official-*.json"))
    assert len(guards) == len(receipts), module
    guard_file = guards[-1]
    guard = json.loads(guard_file.read_text())
    assert guard["command"][-1] == module, module
    assert guard["exit_code"] == 0 and guard["guard"] is None, module
    assert 0 < guard["peak_sampled_rss_kib"] < 8 * 1024**2, module
    assert 0 < guard["elapsed_seconds"] < 240, module
    probe = next(
        path / "log.txt"
        for path in sorted((scope / "dev/probe/runs").glob(f"*-{module}"), reverse=True)
        if digest(path / f"{source.name}.txt") == source_hash
        and "\nexit=0 killed=None " in (path / "log.txt").read_text()
    )
    return {
        "module": module,
        "source": relative(source),
        "source_sha256": source_hash,
        "probe": relative(probe),
        "official_receipt": relative(receipt_file),
        "official_receipt_sha256": digest(receipt_file),
        "guard": relative(guard_file),
        "elapsed_seconds": guard["elapsed_seconds"],
        "peak_rss_kib": guard["peak_sampled_rss_kib"],
    }

evidence = [check(module, tag) for module, tag in modules.items()]
audit_path = scope / evidence[-1]["official_receipt"]
receipt = json.loads(audit_path.read_text())
log = Path(receipt["log_path"]).read_text()
marker = next(line.partition("B7_SHARED_WHISKERS_AUDIT_PASS ")[2]
              for line in log.splitlines() if "B7_SHARED_WHISKERS_AUDIT_PASS " in line)
bindings = scope / "environment/supplier-bindings.json"
supplier_manifest = json.loads(bindings.read_text())
exit_record = {
    "status": "passed",
    "author_base": supplier_manifest["author_base"],
    "lean_version": supplier_manifest["lean_version"],
    "supplier_bindings_sha256": digest(bindings),
    "audit": marker,
    "modules": evidence,
}
(scope / "EXIT.json").write_text(json.dumps(exit_record, indent=2) + "\n")
print(marker)
for record in evidence:
    print(record["module"], record["probe"], record["elapsed_seconds"], record["peak_rss_kib"])
