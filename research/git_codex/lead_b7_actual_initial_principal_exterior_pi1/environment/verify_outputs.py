"""Check source-matched probes, official objects, and the final audit marker."""
import hashlib
import json
from pathlib import Path

scope = Path(__file__).resolve().parent.parent
modules = {
    "B7InitialPrincipal": "principal",
    "B7PrincipalTubes": "tubes",
    "B7PrincipalTubeGroups": "tubegroups",
    "B7PrincipalFillingAlgebra": "algebra",
    "B7PrincipalCornerMotion": "cornermotion",
    "B7InitialMarkedRead": "marked",
    "B7InitialMeridian": "meridian",
    "B7InitialOverlapImage": "overlapimage",
    "AuditB7InitialPrincipalBase": "auditbase",
    "B7PrincipalKernelTransport": "kerneltransport",
    "B7PrincipalOpenUnion": "openunion",
    "B7PrincipalFillCover": "fillcover",
    "B7PrincipalFillStep": "fillstep",
    "B7PrincipalCorner": "corner",
    "B7InitialPrincipalKernel": "kernel",
    "AuditB7InitialPrincipal": "audit",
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
    assert guard["guard"] is None, module
    if guard["exit_code"] != 0:
        # The interrupted turn left one complete Lean receipt before the Python wrapper exited.
        assert receipt_file.name == "B7PrincipalCorner-001.json" and guard["exit_code"] == 120, module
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
        "wrapper_exit_code": guard["exit_code"],
        "elapsed_seconds": guard["elapsed_seconds"],
        "peak_rss_kib": guard["peak_sampled_rss_kib"],
    }

def has_receipt(module):
    return any((scope / "build").glob(f"{module}-*.json"))

full_audit = "AuditB7InitialPrincipal"
base_audit = "AuditB7InitialPrincipalBase"
evidence = [check(module, tag) for module, tag in modules.items() if has_receipt(module)]
awaiting = [module for module in modules if not has_receipt(module) and module != base_audit]
audits = {}
for row in evidence:
    module = row["module"]
    if not module.startswith("Audit"):
        continue
    audit = json.loads((scope / row["official_receipt"]).read_text())
    log = Path(audit["log_path"]).read_text()
    marker = "_BASE" if module.endswith("Base") else ""
    marker = f"B7_INITIAL_PRINCIPAL{marker}_AUDIT_PASS "
    audits[module] = next(line.partition(marker)[2] for line in log.splitlines() if marker in line)
if full_audit in audits:
    assert not awaiting, awaiting
else:
    assert base_audit in audits, "A source-bound official audit is required"
bindings = scope / "environment/supplier-bindings.json"
supplier_manifest = json.loads(bindings.read_text())
exit_record = {
    "status": "passed" if full_audit in audits else "certified_subset",
    "pending_modules": awaiting,
    "author_base": supplier_manifest["author_base"],
    "lean_version": supplier_manifest["lean_version"],
    "supplier_bindings_sha256": digest(bindings),
    "audits": audits,
    "modules": evidence,
}
(scope / "EXIT.json").write_text(json.dumps(exit_record, indent=2) + "\n")
print(audits)
for record in evidence:
    print(record["module"], record["probe"], record["elapsed_seconds"], record["peak_rss_kib"])
