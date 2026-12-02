#!/usr/bin/env python3
"""Check the official proof and audit receipts against the frozen scoped sources."""
import hashlib
import json
from pathlib import Path
import re
import subprocess

scope = Path(__file__).resolve().parents[1]
env = scope / "environment/environment.json"
config = json.loads(env.read_text())
pins = scope / "environment/dependencies.json"
dependencies = json.loads(pins.read_text())

def sha(file):
    return hashlib.sha256(file.read_bytes()).hexdigest()

assert dependencies["environment_sha256"] == sha(env)
assert subprocess.check_output(
    ["git", "rev-parse", "HEAD"], cwd=scope, text=True).strip() == dependencies["base"]
modules = ["ActualFirstSuccessorComposite", "ActualFirstSuccessorFilling",
           "ActualFirstSuccessorTreeCollapse", "ActualFirstSuccessorDiskCone",
           "ActualFirstSuccessorCircleTrace", "ActualFirstSuccessorFilledCore",
           "ActualFirstSuccessorAdjunction", "ActualFirstSuccessorTracks",
           "ActualFirstSuccessorSpineReduction", "ActualFirstSuccessorHEP",
           "ActualFirstSuccessorPointHEP", "ActualFirstSuccessorStar",
           "ActualFirstSuccessorWedgeMove", "ActualFirstSuccessorSpineTerminal",
           "ActualFirstSuccessorSpineAudit"]
builds = {}
for name in modules:
    source = scope / "source" / f"{name}.lean"
    obj = scope / "objects" / f"{name}.olean"
    receipts = list((scope / "build").glob(f"{name}-*.json"))
    assert len(receipts) == 1, name
    receipt = receipts[0]
    data = json.loads(receipt.read_text())
    log = receipt.with_suffix(".log")
    assert sha(log) == data["log_sha256"] and not re.search(r"\bwarning:", log.read_text())
    assert data["exit_code"] == 0 and data["guard"] is None and data["mode"] == "official"
    assert data["command"][0] == config["lean"] and "-DmaxHeartbeats=8000000" in data["command"]
    assert data["elapsed_seconds"] <= config["max_seconds"] and data["live_rss_samples"] > 0
    assert data["peak_rss_bytes"] <= config["max_rss_bytes"]
    assert sha(source) == sha(receipt.with_suffix(".source.lean.txt")) == data["source_sha256"]
    assert data["source_sha256"] == data["source_sha256_after"] and sha(obj) == data["olean_sha256"]
    assert sha(env) == data["environment_sha256"]
    assert not re.search(r"\b(?:sorry|admit|sorryAx|unsafe)\b|^\s*axiom\b", source.read_text(), re.M)
    assert not re.search(r"^\s*set_option maxHeartbeats\b", source.read_text(), re.M)
    builds[name] = {"receipt": str(receipt.relative_to(scope)), "receipt_sha256": sha(receipt), **data}

audit = (scope / "build/ActualFirstSuccessorSpineAudit-001.log").read_text()
exact = audit.count("EXACT_TYPE_PASS")
suppliers = audit.count("SUPPLIER_PASS")
assert exact == 16 and suppliers == 11
counts = re.search(
    r"ActualFirstSuccessorSpineAudit PASS owned=(\d+) closure=(\d+) "
    r"axioms=\[Quot.sound, Classical.choice, propext\]", audit)
assert counts
data = dict(base=dependencies["base"], toolchain=dependencies["toolchain"],
            environment_sha256=sha(env), dependency_manifest_sha256=sha(pins),
            guard_script_sha256=sha(scope / "environment/build.py"),
            audited_exact_types=exact, audited_supplier_origins=suppliers,
            owned_declarations=int(counts[1]), closure_declarations=int(counts[2]),
            closure_axioms=["propext", "Classical.choice", "Quot.sound"], builds=builds)
(scope / "VERIFICATION-20261119.json").write_text(json.dumps(data, indent=2) + "\n")
for name, result in builds.items():
    print(f"| `{name}` | 1 | {result['elapsed_seconds']:.2f} s | "
          f"{result['peak_rss_bytes']/1024**3:.2f} GiB | {result['live_rss_samples']} |")
