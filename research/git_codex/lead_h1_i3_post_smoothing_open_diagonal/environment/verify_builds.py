#!/usr/bin/env python3
"""Verify the exact upstream and new official module bindings for this proof."""
import hashlib
import json
from pathlib import Path
import subprocess

ROOT = Path(__file__).resolve().parent.parent
TREES = ROOT.parents[3]
CONFIG = ROOT / "environment/environment.json"
CONFIG_DATA = json.loads(CONFIG.read_bytes())
AUTHOR = TREES / "codex" / "research/git_codex"

SUPPLIERS = (
    ("lead_h1_i3_original_smooth_middle", "H1I3ApproximationWindow", 1, "2e0a7eb725"),
    ("lead_h1_i3_original_smooth_middle", "H1I3AuxiliaryModel", 1, "2e0a7eb725"),
    ("lead_h1_i3_controlled_middle_path_homotopy", "H1I3MiddleControl", 1, "a9bcec9635"),
    ("lead_h1_i3_controlled_middle_path_homotopy", "H1I3MiddleHomotopy", 1, "a9bcec9635"),
    ("four_dimensional_embedded_loop_supplier", "ReferenceEmbeddedSlices", 2, "2c146a2349"),
)
MODULES = (
    "H1I3PostSmoothingOpenDiagonal",
    "H1I3PostSmoothingAuxiliarySlice",
    "H1I3PostSmoothingAudit",
)


def digest(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


def require(condition, message):
    if not condition:
        raise SystemExit(message)


def git_bytes(commit, relative):
    return subprocess.check_output(["git", "-C", str(ROOT), "show", f"{commit}:{relative}"])


def verify(package, module, receipt_path, legacy=False):
    receipt = json.loads(receipt_path.read_bytes())
    source = package / "source" / f"{module}.lean"
    log = receipt_path.with_suffix(".log")
    obj = package / "objects" / f"{module}.olean"
    snapshot = receipt_path.with_suffix(".source.lean.txt")
    environment = package / "environment/environment.json"
    require(receipt["exit_code"] == 0 and not receipt.get("guard"), str(receipt_path))
    require(
        receipt["command"][0] == CONFIG_DATA["lean"]
        and str(source) in receipt["command"]
        and receipt["command"][-1] == str(obj),
        f"Unexpected invocation at {receipt_path}",
    )
    require(
        digest(source) == receipt["source_sha256"] == receipt["source_sha256_after"],
        f"Source mismatch at {receipt_path}",
    )
    if not legacy:
        require(digest(snapshot) == receipt["source_sha256"], f"Snapshot mismatch at {receipt_path}")
    require(digest(obj) == receipt["olean_sha256"], f"Object mismatch at {receipt_path}")
    require(digest(log) == receipt["log_sha256"], f"Log mismatch at {receipt_path}")
    require(digest(environment) == receipt["environment_sha256"], f"Environment mismatch at {receipt_path}")
    candidates = [
        obj_path
        for directory in CONFIG_DATA["LEAN_PATH"].split(":")
        if (obj_path := Path(directory) / f"{module}.olean").is_file()
    ]
    require(candidates and candidates[0].resolve() == obj.resolve(), f"Wrong loaded object for {module}")
    require(all(digest(path) == receipt["olean_sha256"] for path in candidates), f"Shadowed {module}")
    return {
        "receipt": str(receipt_path),
        "receipt_sha256": digest(receipt_path),
        "source_sha256": receipt["source_sha256"],
        "snapshot_sha256": None if legacy else digest(snapshot),
        "log_sha256": receipt["log_sha256"],
        "olean_sha256": receipt["olean_sha256"],
        "environment_sha256": receipt["environment_sha256"],
        "effective_olean": str(candidates[0]),
    }


suppliers = {}
for scope, module, attempt, commit in SUPPLIERS:
    package = AUTHOR / scope
    receipt_path = package / "build" / f"{module}-{attempt:03d}.json"
    for path in (package / "source" / f"{module}.lean", receipt_path):
        relative = Path("research/git_codex") / scope / path.relative_to(package)
        require(path.read_bytes() == git_bytes(commit, relative), f"Commit mismatch {commit}:{relative}")
    suppliers[module] = {
        "integration_commit": commit,
        **verify(package, module, receipt_path, legacy=module == "ReferenceEmbeddedSlices"),
    }

local = {}
for module in MODULES:
    receipt_path = sorted((ROOT / "build").glob(f"{module}-*.json"))[-1]
    receipt = json.loads(receipt_path.read_bytes())
    require(
        receipt["mode"] == "official" and receipt["live_rss_samples"] > 0
        and 0 < receipt["elapsed_seconds"] <= CONFIG_DATA["max_seconds"]
        and 0 < receipt["peak_rss_bytes"] <= CONFIG_DATA["max_rss_bytes"]
        and f"-DmaxHeartbeats={CONFIG_DATA['max_heartbeats']}" in receipt["command"],
        f"Bounded invocation mismatch {receipt_path}",
    )
    require("warning:" not in receipt_path.with_suffix(".log").read_text(), f"Warning at {receipt_path}")
    local[module] = verify(ROOT, module, receipt_path)

audit_log = Path(local[MODULES[-1]]["receipt"]).with_suffix(".log").read_text()
audit = [line for line in audit_log.splitlines() if line.startswith("AUDIT PASS")]
require(len(audit) == 1, "Missing final audit pass")
verification = {
    "environment_sha256": digest(CONFIG),
    "guard_script_sha256": digest(ROOT / "environment/build.py"),
    "suppliers": suppliers,
    "local": local,
    "audit": audit[0],
}
(ROOT / "VERIFICATION-20261119.json").write_text(json.dumps(verification, indent=2) + "\n")
print(f"Source binding PASS for {len(suppliers)} suppliers and {len(local)} local builds")
