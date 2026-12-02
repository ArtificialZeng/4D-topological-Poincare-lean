#!/usr/bin/env python3
"""Verify the source-bound builds and actual selected inputs for the actual crossing boxes."""
import hashlib
import json
import os
from pathlib import Path
import subprocess

ROOT = Path(__file__).resolve().parents[1]
INTEGRATION = ROOT.parents[2]
CONFIG = ROOT / "environment/environment.json"
SETTINGS = json.loads(CONFIG.read_bytes())

MODULES = (
    "ActualWhiteheadCrossingIsolation",
    "ActualWhiteheadCrossingBase",
    "ActualWhiteheadCrossingFibers",
    "ActualWhiteheadCrossingPair",
    "ActualWhiteheadCrossingWires",
    "ActualWhiteheadCrossingComplement",
    "ActualWhiteheadCrossingAudit",
)
ANNULAR_SCOPE = "research/git_codex/lead_casson_actual_whitehead_annular_projection"
PINNED = (
    (ANNULAR_SCOPE, "ActualWhiteheadAnnularProjection", "a3678847f5"),
    (ANNULAR_SCOPE, "ActualWhiteheadAnnularCore", "a3678847f5"),
    (ANNULAR_SCOPE, "ActualWhiteheadAnnularBranches", "a3678847f5"),
    (ANNULAR_SCOPE, "ActualWhiteheadAnnularMarkedCrossings", "a3678847f5"),
    ("research/git_codex/lead_casson_actual_whitehead_core_exterior_retraction",
     "ActualWhiteheadCoreExteriorDeformation", "9eed431a87"),
    ("research/git_codex/lead_casson_actual_whitehead_exterior_cover",
     "ActualWhiteheadExteriorCoverDomain", "c9aa4d6c47"),
    ("research/git_codex/lead_casson_actual_whitehead_lifted_longitude",
     "ActualWhiteheadLiftedTube", "932453100a"),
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


suppliers = {}
for scope, name, commit in PINNED:
    pinned_source(commit, f"{scope}/source/{name}.lean")
    receipt = pinned_source(commit, f"{scope}/build/{name}-001.json")
    suppliers[name] = {"source_commit": commit, **check_build(INTEGRATION / scope, name, receipt)}

local = {}
for name in MODULES:
    receipt = sorted((ROOT / "build").glob(f"{name}-*.json"))[-1]
    data = json.loads(receipt.read_bytes())
    require(data["environment_sha256"] == sha(CONFIG), f"Unexpected environment: {receipt}")
    local[name] = check_build(ROOT, name, receipt)

audit_log = Path(local[MODULES[-1]]["receipt"]).with_suffix(".log")
audit = [line for line in audit_log.read_text().splitlines() if line.startswith("ActualWhiteheadCrossingAudit PASS")]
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
