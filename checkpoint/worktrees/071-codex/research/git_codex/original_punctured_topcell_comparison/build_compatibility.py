#!/usr/bin/env python3
"""Compile one import-only alias; never write through inherited object links."""
from pathlib import Path
import hashlib
import json
import os
import subprocess
import time

p = Path(__file__).resolve().parent
compat = p / "compatibility"
objects = compat / "objects"
objects.mkdir(parents=True, exist_ok=True)
base = p.parent / "finite_ordered_cell_comparison/compatibility/objects"
parts = ["Poincare4D", "Freedman", "Smoothing", "OpenImmersion", "EdwardsKirby"]
src, dst = base, objects
for part in parts:
    for child in src.iterdir():
        target = dst / child.name
        if child.name != part and not target.exists() and not target.is_symlink():
            target.symlink_to(child, target_is_directory=child.is_dir())
    src, dst = src / part, dst / part
    if dst.is_symlink():
        raise SystemExit("refusing to write through an inherited directory symlink")
    dst.mkdir(exist_ok=True)
for child in src.iterdir():
    target = dst / child.name
    if child.name != "ActualOpenChart.olean" and not target.exists() and not target.is_symlink():
        target.symlink_to(child, target_is_directory=child.is_dir())
module = ".".join(parts + ["ActualOpenChart"])
source = compat / (module.replace(".", "/") + ".lean")
if source.read_text() != "import ActualOpenChart\n":
    raise SystemExit("the compatibility source must remain the single import")
output = objects / (module.replace(".", "/") + ".olean")
if output.is_symlink():
    raise SystemExit("refusing to overwrite an inherited object symlink")
config = json.loads((p / "environment.json").read_text())
command = [config["lean"], "--root=" + str(compat), str(source), "-o", str(output)]
started = time.monotonic()
result = subprocess.run(command, cwd=p,
                        env=dict(os.environ, LEAN_PATH=config["LEAN_PATH"]),
                        capture_output=True, text=True)
(compat / "ActualOpenChart.log").write_text(result.stdout + result.stderr)
(compat / "ActualOpenChart.json").write_text(json.dumps({
    "command": command,
    "source_sha256": hashlib.sha256(source.read_bytes()).hexdigest(),
    "exit_code": result.returncode,
    "seconds": time.monotonic() - started,
    "inherited_readonly_prefix": str(base),
    "LEAN_PATH": config["LEAN_PATH"],
}, indent=2) + "\n")
print(result.stdout + result.stderr)
raise SystemExit(result.returncode)
