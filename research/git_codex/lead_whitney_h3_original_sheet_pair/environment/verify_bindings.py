#!/usr/bin/env python3
"""Verify the frozen supplier packets and the matching local official receipts."""

import hashlib
import json
import subprocess
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
TREES = ROOT.parents[3]
CFG = ROOT / "environment/environment.json"
BASE = "300b8848f75684576d652ba0ec67608f8641791f"

SUPPLIERS = (
    ("48262886cf", "claude-q", "research/git_claude/lead_h3_design", "H3Target", "001", True),
    ("1cca3d4883", "codex", "research/git_codex/lead_h1_arc_site", "ARCFinal", "001", True),
    ("7d69231c31", "codex-desk", "research/git_codex/actual_native_sphere_puncture_chart",
     "NativeSpherePunctureCore", "002", False),
)

LOCAL_MODULES = (
    "H3OriginalSheetPairRaw",
    "H3OriginalSphereArcs",
    "H3OriginalPhysicalCircle",
    "H3OriginalSheetPair",
    "H3OriginalSheetPairLiteral",
    "H3SheetPairSafety",
)


def digest(path):
    with path.open("rb") as stream:
        return hashlib.file_digest(stream, "sha256").hexdigest()


def git(*args):
    return subprocess.check_output(["git", "-C", str(ROOT), *args])


def require(condition, message):
    if not condition:
        raise SystemExit(message)


def verify_receipt(receipt_path, source, obj):
    receipt = json.loads(receipt_path.read_bytes())
    require(receipt["exit_code"] == 0 and
            not (receipt.get("watchdog_reason") or receipt.get("watchdog_kill")),
            f"Unsuccessful receipt: {receipt_path}")
    require(Path(receipt["command"][0]) == Path(config["lean"]) and
            "-DmaxHeartbeats=8000000" in receipt["command"],
            f"Wrong compiler or heartbeat cap: {receipt_path}")
    require(str(source) in receipt["command"] and
            Path(receipt["command"][-1]) == obj and Path(receipt["olean_path"]) == obj,
            f"Different compiler source or output path: {receipt_path}")
    require(digest(source) == receipt["source_sha256"] == receipt["source_sha256_after"] ==
            receipt["source_snapshot_sha256"] == digest(Path(receipt["source_snapshot"])),
            f"Source differs from receipt or snapshot: {source}")
    require(digest(obj) == receipt["olean_sha256"], f"Object changed: {obj}")
    require(digest(Path(receipt["log_path"])) == receipt["log_sha256"],
            f"Log changed: {receipt_path}")
    environment = Path(receipt.get("environment_snapshot", receipt["environment"]))
    require(digest(environment) == receipt["environment_sha256"],
            f"Receipt environment changed: {environment}")
    peak = receipt.get("peak_rss_bytes", receipt.get("peak_rss_kb", 0) * 1024)
    require(0 < peak <= 8 * 1024**3, f"Invalid RSS measurement: {receipt_path}")
    return {
        "receipt": str(receipt_path),
        "receipt_sha256": digest(receipt_path),
        "source_sha256": receipt["source_sha256"],
        "object_sha256": receipt["olean_sha256"],
        "environment_sha256": receipt["environment_sha256"],
        "peak_rss_bytes": peak,
    }


def candidates(module):
    parts = module.split(".")
    rel = Path(*parts).with_suffix(".olean")
    return [p / rel for p in search_path if (p / rel).is_file()]


config = json.loads(CFG.read_bytes())
search_path = [Path(p) for p in config["LEAN_PATH"].split(":")]
search_path.append(Path(config["lean"]).parents[1] / "lib/lean")
require(git("rev-parse", "HEAD").decode().strip() == BASE, "Unexpected author base")

suppliers = {}
for commit, tree, relative, module, build, tracked_object in SUPPLIERS:
    supplier = TREES / tree / relative
    source = supplier / "source" / f"{module}.lean"
    obj = supplier / "objects" / f"{module}.olean"
    receipt = supplier / "build" / f"{module}-{build}.json"
    tracked = (source, receipt, obj) if tracked_object else (source, receipt)
    for file in tracked:
        key = f"{commit}:{relative}/{file.relative_to(supplier)}"
        require(git("show", key) == file.read_bytes(), f"Git bytes differ: {key}")
    proof = verify_receipt(receipt, source, obj)
    options = candidates(module)
    require(options and options[0].resolve() == obj.resolve(),
            f"Unexpected object resolution: {module} {options}")
    require(all(digest(p) == proof["object_sha256"] for p in options),
            f"Conflicting objects for supplier {module}: {options}")
    suppliers[module] = {
        **proof, "commit": git("rev-parse", commit).decode().strip(),
        "source_git_blob": git("rev-parse", f"{commit}:{relative}/source/{module}.lean").decode().strip(),
        "object_in_commit": tracked_object,
        "candidate_paths": list(map(str, options)),
    }

local = {}
for module in LOCAL_MODULES:
    source = ROOT / "source" / f"{module}.lean"
    obj = ROOT / "objects" / f"{module}.olean"
    receipts = sorted((ROOT / "build").glob(f"{module}-*.json"))
    require(bool(receipts), f"No local receipt for {module}")
    proof = verify_receipt(receipts[-1], source, obj)
    require(proof["environment_sha256"] == digest(CFG), f"Old local environment: {module}")
    require(candidates(module) == [obj], f"Shadowed local module: {module}")
    local[module] = proof

audit_path = Path(local["H3SheetPairSafety"]["receipt"]).with_suffix(".log")
log = audit_path.read_text().splitlines()
marks = [line for line in log if line.startswith("AUDIT PASS")]
require(len(marks) == 1, "Expected exactly one successful Lean audit marker")

checked_imports = {}
for line in log:
    if not line.startswith("IMPORT_MODULE "):
        continue
    _, module, loaded_path = line.split(maxsplit=2)
    options = candidates(module)
    require(bool(options), f"Import object missing: {module}")
    require(Path(loaded_path).resolve() == options[0].resolve(),
            f"Compiler resolved a different object for {module}: {loaded_path}")
    files = {path.resolve() for path in options}
    if len(files) > 1:
        require(len({digest(path) for path in files}) == 1,
                f"Nonidentical import objects for {module}: {options}")
    checked_imports[module] = str(options[0])

report = {
    "status": "PASS",
    "author_base": BASE,
    "official_lean": subprocess.check_output([config["lean"], "--version"], text=True).strip(),
    "environment_sha256": digest(CFG),
    "supplier_bindings": suppliers,
    "local_bindings": local,
    "audit": marks[0],
    "loaded_imports": len(checked_imports),
    "loaded_import_resolution_sha256": hashlib.sha256(
        json.dumps(checked_imports, sort_keys=True).encode()).hexdigest(),
}
(ROOT / "VERIFICATION.json").write_text(json.dumps(report, indent=2) + "\n")
print(f"SOURCE/OBJECT BINDING PASS — {len(suppliers)} suppliers, "
      f"{len(local)} local modules, {len(checked_imports)} resolved imports")
