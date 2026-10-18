"""Build one actual germ simplicial source against read-only inherited objects."""
from pathlib import Path
import datetime
import hashlib
import json
import os
import subprocess
import sys
import time

work = Path(__file__).resolve().parent
root = work.parent
cfg = json.loads((work / "environment.json").read_text())
name = sys.argv[1] if len(sys.argv) > 1 else "RegularGermSSet"
source = root / (name + ".lean")
number = len(list(work.glob(name + "-*.json"))) + 1
stem = name + f"-{number:02}"
env = os.environ.copy()
env.pop("LEAN_SYSROOT", None)
env["LEAN_PATH"] = os.pathsep.join(map(str, [
    work / "objects", root / "build-compatible-face", root / "build-compatible-overlap",
    root / "build-empty/objects", root / "build-kan/objects",
    Path(cfg["tool"]).parent.parent / "lib/lean",
]))
cmd = [cfg["tool"], "-DautoImplicit=false", "-DmaxHeartbeats=800000",
       "--root=" + str(root), str(source), "-o", str(work / "objects" / (name + ".olean"))]
start = time.monotonic()
result = subprocess.run(cmd, cwd=root, env=env, capture_output=True, text=True, timeout=240)
(work / (stem + ".log")).write_text(result.stdout + result.stderr)
(work / (stem + ".source.lean")).write_bytes(source.read_bytes())
receipt = dict(command=cmd, cwd=str(root), LEAN_PATH=env["LEAN_PATH"],
               at=datetime.datetime.now(datetime.timezone.utc).isoformat(),
               source_sha256=hashlib.sha256(source.read_bytes()).hexdigest(),
               exit_code=result.returncode, seconds=time.monotonic()-start,
               log=str(work / (stem + ".log")), shared_cache_mutation=False)
(work / (stem + ".json")).write_text(json.dumps(receipt, indent=2) + "\n")
print(result.stdout + result.stderr)
print(json.dumps({k:receipt[k] for k in ["exit_code", "seconds", "source_sha256", "log"]}))
raise SystemExit(result.returncode)
