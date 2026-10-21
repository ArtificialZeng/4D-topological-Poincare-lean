#!/usr/bin/env python3
"""Reproduce only the two new modules; import the frozen existing bank."""
import json, os, pathlib, subprocess
scope = pathlib.Path(__file__).resolve().parent
e = json.loads((scope / "environment/environment.json").read_text())
env = {**os.environ, "LEAN_PATH": e["LEAN_PATH"]}
commands = [
    ("reproduce-main.log", [e["lean"], "-o", str(scope / "objects/NativeCancelCompleteFlow.olean"), str(scope / "source/NativeCancelCompleteFlow.lean")]),
    ("reproduce-audit.log", [e["lean"], str(scope / "source/AuditCancelCompleteFlow.lean")]),
]
for label, command in commands:
    with (scope / "build" / label).open("w") as log:
        result = subprocess.run(command, cwd=e["cwd"], env=env, stdout=log, stderr=subprocess.STDOUT)
    print(label, result.returncode)
    if result.returncode:
        raise SystemExit(result.returncode)
