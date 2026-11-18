#!/usr/bin/env python3
"""Verify the source-bound builds and actual selected inputs for the annular projection."""
import hashlib
import json
import os
from pathlib import Path
import subprocess

ROOT = Path(__file__).resolve().parents[1]
INTEGRATION = ROOT.parents[2]
WORKTREES = INTEGRATION.parent
CONFIG = ROOT / "environment/environment.json"
SETTINGS = json.loads(CONFIG.read_bytes())

MODULES = (
    "ActualWhiteheadAnnularProjection",
    "ActualWhiteheadAnnularCore",
    "ActualWhiteheadAnnularBranches",
    "ActualWhiteheadAnnularMarkedCrossings",
    "ActualWhiteheadAnnularAudit",
)
LIFT_SCOPE = "research/git_codex/lead_casson_actual_whitehead_lifted_clasp"
DESIGN_SCOPE = "research/git_claude/actual_design_datum"
SHRINK_SCOPE = "research/git_claude/shrinking"
R3_SCOPE = "research/git_claude/lead_unified_environment_r3"
R3_SELECTION = f"{R3_SCOPE}/environment/module_selections_r3.json"
LEGACY = (
    ("WhiteheadSpanningDisk", "6ec4caa309", "97e9349d57c288bc06fb58f55a05d2ab967da1d83c9b73d2b30ac1b2b4070fb8"),
    ("WhiteheadTube", "aa2e4042b3", "4260d15a2edcad978f9b050ca27a39b5ddaa4c3b4a6817a0126ca44ece8c9d7d"),
    ("ActualBoundaryPsi", "850a67dc0d", "c1f6947dc596f3bf35abbdf05ac91b5dcbf1266491c7fcca272fe62049f98a4a"),
)


def require(condition, message):
    if not condition:
        raise SystemExit(message)


def sha(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


def git_bytes(commit, path):
    return subprocess.check_output(
        ["git", "-C", str(INTEGRATION), "show", f"{commit}:{path}"]
    )


def pinned_source(commit, path):
    source = INTEGRATION / path
    require(source.read_bytes() == git_bytes(commit, path), f"Git source mismatch: {path}")
    return source


def selected_object(module):
    choices = [
        obj
        for directory in SETTINGS["LEAN_PATH"].split(":")
        if (obj := Path(directory) / f"{module}.olean").is_file()
    ]
    require(len(choices) == 1, f"Unexpected object choices for {module}: {choices}")
    return choices[0]


def check_build(package, name, receipt):
    data = json.loads(receipt.read_bytes())
    source = package / "source" / f"{name}.lean"
    snapshot = receipt.with_suffix(".source.lean.txt")
    log = receipt.with_suffix(".log")
    obj = selected_object(name)
    require(data["exit_code"] == 0 and not data["guard"], f"Failed build: {receipt}")
    require(data["command"][0] == SETTINGS["lean"] and str(source) in data["command"]
            and data["command"][-1] == str(obj), f"Wrong build invocation: {receipt}")
    require(data["mode"] == "official" and data["live_rss_samples"] > 0
            and 0 < data["elapsed_seconds"] <= SETTINGS["max_seconds"]
            and 0 < data["peak_rss_bytes"] <= SETTINGS["max_rss_bytes"]
            and f"-DmaxHeartbeats={SETTINGS['max_heartbeats']}" in data["command"],
            f"Missing or exceeded compiler limits: {receipt}")
    require(sha(source) == sha(snapshot) == data["source_sha256"] == data["source_sha256_after"],
            f"Source digest mismatch: {receipt}")
    require(sha(obj) == data["olean_sha256"], f"Object digest mismatch: {receipt}")
    require(sha(log) == data["log_sha256"] and "warning:" not in log.read_text(),
            f"Log mismatch or warning: {receipt}")
    return {
        "source": str(source),
        "source_sha256": sha(source),
        "receipt": str(receipt),
        "receipt_sha256": sha(receipt),
        "log_sha256": sha(log),
        "effective_olean": str(obj),
        "olean_sha256": sha(obj),
    }


selected = json.loads(git_bytes("d70cd3e83e", R3_SELECTION))
for name, _, _ in LEGACY:
    obj = selected_object(name)
    require(obj.resolve() == Path(selected[name]["path"]), f"Legacy R3 selection mismatch for {name}")

suppliers = {}
for name, commit, object_hash in LEGACY:
    source = pinned_source(commit, f"{SHRINK_SCOPE}/{name}.lean")
    peer_source = WORKTREES / "claude" / source.relative_to(INTEGRATION)
    require(sha(source) == sha(peer_source), f"Legacy author source mismatch for {name}")
    obj = selected_object(name)
    require(sha(obj) == object_hash, f"Legacy object mismatch for {name}")
    suppliers[name] = {"source_commit": commit, "source": str(source), "source_sha256": sha(source),
                       "selection_commit": "d70cd3e83e", "effective_olean": str(obj),
                       "resolved_olean": str(obj.resolve()), "olean_sha256": sha(obj)}

name = "ActualWhiteheadLiftedClasp"
pinned_source("541b17ae78", f"{LIFT_SCOPE}/source/{name}.lean")
lift_receipt = pinned_source("541b17ae78", f"{LIFT_SCOPE}/build/{name}-001.json")
suppliers[name] = {"source_commit": "541b17ae78", **check_build(INTEGRATION / LIFT_SCOPE, name, lift_receipt)}

name = "DesignDatum"
source = pinned_source("e64e7886a7", f"{DESIGN_SCOPE}/source/{name}.lean")
receipt = pinned_source("e64e7886a7", f"{DESIGN_SCOPE}/build/{name}-001.json")
data = json.loads(receipt.read_bytes())
obj = selected_object(name)
require(obj.resolve() == Path(data["olean_path"]) == Path(selected[name]["path"])
        and sha(obj) == data["olean_sha256"] and data["exit_code"] == 0
        and not data["watchdog_kill"] and data["command"][0] == SETTINGS["lean"]
        and sha(source) == data["source_sha256"] == data["source_sha256_after"]
        and sha(source) == sha(Path(data["source_snapshot"])) == data["source_snapshot_sha256"],
        "DesignDatum source, object or receipts mismatch")
suppliers[name] = {"source_commit": "e64e7886a7", "source": str(source), "source_sha256": sha(source),
                   "receipt": str(receipt), "receipt_sha256": sha(receipt), "effective_olean": str(obj),
                   "resolved_olean": str(obj.resolve()), "olean_sha256": sha(obj)}

local = {}
for name in MODULES:
    receipt = sorted((ROOT / "build").glob(f"{name}-*.json"))[-1]
    data = json.loads(receipt.read_bytes())
    require(data["environment_sha256"] == sha(CONFIG), f"Unexpected environment: {receipt}")
    local[name] = check_build(ROOT, name, receipt)

audit_log = Path(local[MODULES[-1]]["receipt"]).with_suffix(".log")
audit = [line for line in audit_log.read_text().splitlines() if line.startswith("ActualWhiteheadAnnularAudit PASS")]
require(len(audit) == 1, "Missing unique audit outcome")

env = {**os.environ, "LEAN_PATH": SETTINGS["LEAN_PATH"]}
for key in ("LEAN_SYSROOT", "LEAN_SRC_PATH"):
    env.pop(key, None)
bindings = {}
for name in MODULES:
    lines = subprocess.check_output(
        [SETTINGS["lean"], "--deps", local[name]["source"]], env=env, text=True
    ).splitlines()
    bindings[name] = {}
    for item in lines:
        dep = Path(item)
        known = (suppliers | local).get(dep.stem)
        if known is not None:
            require(dep.resolve() == Path(known["effective_olean"]).resolve(), f"Wrong compiler binding for {dep.stem}")
        bindings[name][item] = sha(dep)
    require(bool(bindings[name]), f"Missing direct imports for {name}")

report = {
    "environment_sha256": sha(CONFIG),
    "guard_script_sha256": sha(ROOT / "environment/build.py"),
    "suppliers": suppliers,
    "local": local,
    "direct_compiler_bindings": bindings,
    "audit": audit[0],
}
(ROOT / "VERIFICATION.json").write_text(json.dumps(report, indent=2) + "\n")
print(f"Source binding PASS for {len(suppliers)} suppliers and {len(local)} local builds")
