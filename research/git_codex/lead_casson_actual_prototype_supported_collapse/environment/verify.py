#!/usr/bin/env python3
"""Verify the official local evidence and original supplier bindings."""
import hashlib
import json
from pathlib import Path
import re
import subprocess
import sys

root = Path(__file__).resolve().parents[1]
cfg = root / "environment/environment.json"
config = json.loads(cfg.read_text())
search = [Path(p) for p in config["LEAN_PATH"].split(":")]
modules = (
    "ActualPrototypeRadialClamp", "ActualPrototypeCollapseMargin",
    "ActualPrototypeSupportedCollapse", "ActualPortChildCollapse",
    "ActualPortChildCollapseDescent", "ActualPrototypeSupportedCollapseAudit",
)


def digest(p):
    return hashlib.sha256(p.read_bytes()).hexdigest()


assert len(search) == len(set(search)) and search[0] == root / "objects"
assert config["max_seconds"] == 240
assert config["max_rss_bytes"] == 8 * 1024**3
assert config["max_heartbeats"] == 8_000_000
assert config["max_official_attempts"] == 3
subprocess.run([sys.executable, str(root / "environment/pin.py")], cwd=root, check=True)
version = subprocess.check_output([config["lean"], "--version"], text=True).strip()
assert "4.35.0" in version and "eb6cafb7290e8bd5f2937522d8d804f58f02bafc" in version
print(version)
print("environment", digest(cfg))
print("original bindings", digest(root / "environment/ORIGINAL-BINDINGS.json"))
for module in modules:
    src = root / "source" / f"{module}.lean"
    assert not re.search(r"\b(sorry|admit|sorryAx)\b|^\s*(axiom|unsafe)\b", src.read_text(), flags=re.M)
    obj = root / "objects" / f"{module}.olean"
    assert [p / obj.name for p in search if (p / obj.name).is_file()] == [obj]
    attempts = sorted((root / "build").glob(f"{module}-*.json"))
    assert 1 <= len(attempts) <= 3
    path = attempts[-1]
    r = json.loads(path.read_text())
    stem = path.with_suffix("")
    assert r["mode"] == "official" and r["exit_code"] == 0 and r["guard"] is None
    assert r["command"][:5] == [config["lean"], "-DautoImplicit=false", "-DmaxHeartbeats=8000000", "-M", "8192"]
    assert r["command"][-1] == str(obj)
    assert 0 < r["peak_rss_bytes"] <= 8 * 1024**3 and 0 < r["elapsed_seconds"] <= 240
    assert r["live_rss_samples"] > 0
    assert r["source_sha256"] == r["source_sha256_after"] == digest(src)
    assert digest(stem.with_suffix(".source.lean.txt")) == r["source_sha256"]
    assert digest(stem.with_suffix(".log")) == r["log_sha256"]
    assert digest(obj) == r["olean_sha256"]
    assert r["environment_sha256"] == digest(cfg)
    probes = sorted((root / "dev/runs").glob(f"{module}-*.json"))
    matches = []
    for p in probes:
        pr = json.loads(p.read_text())
        if (pr["exit_code"] == 0 and pr["source_sha256"] == r["source_sha256"]
                and pr["source_sha256_after"] == r["source_sha256"]):
            assert pr["environment_sha256"] == digest(cfg)
            assert pr["mode"] == "probe" and pr["guard"] is None
            assert digest(p.with_suffix("").with_suffix(".source.lean.txt")) == r["source_sha256"]
            matches.append(p.name)
    assert matches
    print(f'{module}: {path.name}, {len(attempts)} official, {len(probes)} probes, {matches[-1]}, '
          f'{r["elapsed_seconds"]:.2f} s, {r["peak_rss_bytes"] / 1024**3:.2f} GiB')
    print("  source", r["source_sha256"], "object", r["olean_sha256"], "log", r["log_sha256"])

exact = (root / "build/EXACT-TYPES.txt").read_text()
assert exact == stem.with_suffix(".log").read_text()
assert exact.count("EXACT_TYPE_PASS") == 4
assert exact.count("PROOF_DEPENDENCIES_PASS") == 4
assert exact.count("SUPPLIER_PASS") == 9
assert "ACTUAL_PROTOTYPE_SUPPORTED_COLLAPSE_PASS" in exact
for line in exact.splitlines():
    if any(mark in line for mark in ("PASS", "OWNED_MODULE")):
        print(line)
print("ACTUAL_PROTOTYPE_RECEIPTS_AND_BINDINGS_PASS")
