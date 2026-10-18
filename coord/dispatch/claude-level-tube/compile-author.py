"""Compile only the approved original-loop parametrization source."""
from pathlib import Path
import datetime
import hashlib
import json
import os
import subprocess
import time

packet = Path(__file__).resolve().parent
cfg = json.loads((packet / "environment.json").read_text())
source = Path(cfg["proof_source"])
base = source.parent / "LevelLoop.lean"
assert hashlib.sha256(base.read_bytes()).hexdigest() == cfg["LevelLoop_source_sha256"], "Original LevelLoop changed; request an exact handoff without overwriting WIP."
assert source.is_file(), "Write the approved LevelLoopParam.lean first."
output = Path(cfg["proof_output"])
output.parent.mkdir(parents=True, exist_ok=True)
number = len(list(output.parent.glob("run-*.json"))) + 1
stem = f"run-{number:02}"
env = os.environ.copy()
env.pop("LEAN_SYSROOT", None)
env.pop("LEAN_SRC_PATH", None)
env["LEAN_PATH"] = cfg["LEAN_PATH"]
command = [cfg["tool"], "-DautoImplicit=false", "-DmaxHeartbeats=8000000", "--root=" + str(source.parent), str(source), "-o", str(output)]
start = time.monotonic()
result = subprocess.run(command, cwd=cfg["cwd"], env=env, capture_output=True, text=True)
log = output.parent / (stem + ".log")
log.write_text(result.stdout + result.stderr)
receipt = dict(command=command, cwd=cfg["cwd"], LEAN_PATH=env["LEAN_PATH"], at=datetime.datetime.now(datetime.timezone.utc).isoformat(), exit_code=result.returncode, seconds=time.monotonic()-start, source_sha256=hashlib.sha256(source.read_bytes()).hexdigest(), log=str(log), reference_commit=cfg["fixed_commit"], old_library_recompiled=False)
(output.parent / (stem + ".json")).write_text(json.dumps(receipt, indent=2) + "\n")
print(result.stdout + result.stderr)
print(json.dumps({k: receipt[k] for k in ["exit_code", "seconds", "source_sha256", "log"]}))
raise SystemExit(result.returncode)
