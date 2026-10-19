#!/usr/bin/env python3
"""Compile only modules in this task, with inherited dependency banks read-only."""
from pathlib import Path
import json, os, subprocess, sys, time
p = Path(__file__).resolve().parent
e = json.loads((p / "environment.json").read_text())
env = dict(os.environ, LEAN_PATH=e["LEAN_PATH"])
names = sys.argv[1:] or ["NormedBallAmbientTransport"]
for name in names:
    if not name.isidentifier(): raise SystemExit("Expected a local module name")
    cmd = [e["tool"], "-DautoImplicit=false", "--root=" + str(p),
           "-o", str(p / "objects" / (name + ".olean")), str(p / (name + ".lean"))]
    start = time.monotonic()
    r = subprocess.run(cmd, cwd=p, env=env, text=True, stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
    (p / (name + ".build.log")).write_text(r.stdout)
    print(r.stdout, end="")
    print(name, "exit", r.returncode, "seconds", round(time.monotonic()-start, 3))
    if r.returncode: raise SystemExit(r.returncode)
