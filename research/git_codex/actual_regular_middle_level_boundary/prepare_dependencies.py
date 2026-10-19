"""Resolve complementary frozen namespace banks without rebuilding a library.

Writes only this scope's ignored dependency_objects/ and its build receipts.
No original source/object bank, shared index, or Git reference is modified.
"""
from pathlib import Path
import hashlib
import json
import os
import subprocess
import time

p = Path(__file__).resolve().parent
e = json.loads((p / "environment.json").read_text())
overlay = p / "dependency_objects"
(overlay / "DifferentialGeometry").mkdir(parents=True, exist_ok=True)
excluded = {str(p / "objects"), str(overlay)}
banks = []
seen = {}
for prefix in e["LEAN_PATH"].split(":"):
    if prefix in excluded:
        continue
    src = Path(prefix) / "DifferentialGeometry"
    if not src.is_dir():
        continue
    banks.append(str(src))
    for root, dirs, files in os.walk(src):
        for name in files:
            f = Path(root) / name
            rel = f.relative_to(src)
            if str(rel) in seen:
                continue
            seen[str(rel)] = str(f)
            target = overlay / "DifferentialGeometry" / rel
            target.parent.mkdir(parents=True, exist_ok=True)
            if not target.exists() and not target.is_symlink():
                target.symlink_to(f)
(p / "dependency-overlay.json").write_text(json.dumps({
    "namespace": "DifferentialGeometry", "banks": banks,
    "file_count": len(seen),
    "purpose": "Complementary frozen object banks; first existing matching filename wins"
}, indent=2) + "\n")

# Compile only missing unchanged reference producer objects.
import re
records = []
def build_reference(module):
    relative = Path(*module.split("."))
    target = overlay / relative.with_suffix(".olean")
    if target.exists():
        return
    source = Path(e["reference_source_root"]) / relative.with_suffix(".lean")
    text = source.read_text()
    for dependency in re.findall(r"^(?:public )?import ([A-Za-z0-9_.]+)", text, re.M):
        if dependency.startswith("DifferentialGeometry."):
            build_reference(dependency)
    target.parent.mkdir(parents=True, exist_ok=True)
    (p / "build").mkdir(exist_ok=True)
    cmd = [e["lean"], "--root=" + e["reference_source_root"], str(source), "-o", str(target)]
    started = time.monotonic()
    r = subprocess.run(cmd, env=dict(os.environ, LEAN_PATH=e["LEAN_PATH"]), capture_output=True, text=True)
    log = p / "build" / ("dependency-" + module.split(".")[-1] + ".log")
    log.write_text(r.stdout + r.stderr)
    record = {"module": module, "command": cmd, "source_sha256": hashlib.sha256(source.read_bytes()).hexdigest(),
              "exit_code": r.returncode, "seconds": time.monotonic() - started, "log": str(log.relative_to(p)),
              "source_modified": False, "existing_reference_source": True}
    records.append(record)
    (p / "dependency-builds.json").write_text(json.dumps(records, indent=2) + "\n")
    print(r.stdout + r.stderr, end="")
    print(module, "EXIT", r.returncode, flush=True)
    if r.returncode:
        raise SystemExit(r.returncode)
for module in ["DifferentialGeometry.Topology.Manifold.ProductBoundaryExtension", "DifferentialGeometry.Topology.Manifold.IntervalReflection"]:
    build_reference(module)
print("Private namespace ready; no original bank modified.")
