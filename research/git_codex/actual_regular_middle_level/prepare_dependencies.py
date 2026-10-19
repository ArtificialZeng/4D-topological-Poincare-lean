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

# This one unchanged reference module had no object in the frozen banks.
# Reuse the saved source directly; do not port or duplicate its mathematics.
reference = Path(e["reference_source_root"])
source = reference / "DifferentialGeometry/Topology/Manifold/Homeomorph/Transport.lean"
target = overlay / "DifferentialGeometry/Topology/Manifold/Homeomorph/Transport.olean"
receipt = p / "dependency-build.json"
source_hash = hashlib.sha256(source.read_bytes()).hexdigest()
old = json.loads(receipt.read_text()) if receipt.exists() else {}
if not target.exists() or old.get("source_sha256") != source_hash:
    target.parent.mkdir(parents=True, exist_ok=True)
    (p / "build").mkdir(exist_ok=True)
    cmd = [e["lean"], "--root=" + str(reference), str(source), "-o", str(target)]
    started = time.monotonic()
    r = subprocess.run(cmd, env=dict(os.environ, LEAN_PATH=e["LEAN_PATH"]),
                       capture_output=True, text=True)
    (p / "build/dependency-HomeomorphTransport.log").write_text(r.stdout + r.stderr)
    receipt.write_text(json.dumps({
        "command": cmd, "source_sha256": source_hash,
        "exit_code": r.returncode, "seconds": time.monotonic() - started,
        "source_modified": False, "reused_existing_reference_source": True,
        "scope": "Only one missing reference object; no existing library rebuild"
    }, indent=2) + "\n")
    print(r.stdout + r.stderr, end="")
    if r.returncode:
        raise SystemExit(r.returncode)
print("Frozen namespace overlay ready; no original bank changed.")
