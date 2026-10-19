import hashlib
import json
import os
from pathlib import Path
import subprocess
import sys

base = Path(__file__).resolve().parent.parent
build = base / "build-time"
objects = build / "objects"
objects.mkdir(exist_ok=True)
env_ref = base.parent / "contraction_naturality" / "environment.json"
config = json.loads(env_ref.read_text())
env = os.environ.copy()
env["LEAN_PATH"] = str(objects) + ":" + config["LEAN_PATH"]
tag = sys.argv[1]
source = base / "SimplexIntervalTime.lean"
command = [config["tool"], "-o", str(objects / "SimplexIntervalTime.olean"),
           "-i", str(objects / "SimplexIntervalTime.ilean"), str(source)]
result = subprocess.run(command, cwd=base, env=env, capture_output=True, text=True)
(build / f"run-{tag}.source.lean").write_text(source.read_text())
(build / f"run-{tag}.log").write_text(result.stdout + result.stderr)
(build / f"run-{tag}.json").write_text(json.dumps({
    "command": command, "cwd": str(base), "LEAN_PATH": env["LEAN_PATH"],
    "source_sha256": hashlib.sha256(source.read_bytes()).hexdigest(),
    "exit_code": result.returncode, "stdout": result.stdout, "stderr": result.stderr,
}, indent=2))
print(result.stdout, end="")
print(result.stderr, end="", file=sys.stderr)
print("EXIT_CODE", result.returncode)
sys.exit(result.returncode)
