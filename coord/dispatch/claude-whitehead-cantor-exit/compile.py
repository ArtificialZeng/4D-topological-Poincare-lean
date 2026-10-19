"""Build only the assigned new Claude Cantor-exit scope; never rebuild dependencies."""
import hashlib
import json
import os
from pathlib import Path
import subprocess
import sys
import time

packet = Path(__file__).resolve().parent
config = json.loads((packet / "environment.json").read_text())
scope = Path(config["cwd"]).resolve()
if len(sys.argv) != 3:
    raise SystemExit("usage: python3 compile.py SOURCE.lean MODULE")
source = Path(sys.argv[1]).resolve()
module = sys.argv[2]
if not source.is_relative_to(scope) or source.suffix != ".lean":
    raise SystemExit("Only new sources inside the assigned whitehead_cantor_exit scope may be compiled")
if not all(part.isidentifier() for part in module.split(".")):
    raise SystemExit("invalid module name")
output = Path(config["objects"]) / (module.replace(".", "/") + ".olean")
output.parent.mkdir(parents=True, exist_ok=True)
evidence = scope / "evidence"
evidence.mkdir(exist_ok=True)
stamp = f"{time.time_ns()}-{module.replace('.', '-')}"
command = [config["tool"], "-DautoImplicit=false", "-DmaxHeartbeats=8000000",
           "--root=" + str(scope), str(source), "-o", str(output)]
env = dict(os.environ, LEAN_PATH=config["LEAN_PATH"])
env.pop("LEAN_SYSROOT", None)
env.pop("LEAN_SRC_PATH", None)
started = time.monotonic()
result = subprocess.run(command, cwd=scope, env=env, capture_output=True, text=True)
(evidence / (stamp + ".log")).write_text(result.stdout + result.stderr)
record = {"command": command, "source_sha256": hashlib.sha256(source.read_bytes()).hexdigest(),
          "exit_code": result.returncode, "seconds": time.monotonic() - started,
          "environment": str(packet / "environment.json")}
(evidence / (stamp + ".json")).write_text(json.dumps(record, indent=2) + "\n")
print(json.dumps(record, indent=2))
print(result.stdout + result.stderr)
raise SystemExit(result.returncode)
