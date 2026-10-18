"""Compile only the recorded minimal Hurewicz closure, in dependency order."""
from pathlib import Path
import hashlib
import json
import os
import subprocess
import sys
import time

study = Path(__file__).resolve().parent
root = study.parents[1]
project = root / "stable435/formal"
port = study / "port"
logs = study / "port_logs"
logs.mkdir(exist_ok=True)
order = json.loads((study / "topological-module-order.json").read_text())
record_file = study / "port-build-results.json"
records = json.loads(record_file.read_text()) if record_file.exists() and "--fresh" not in sys.argv else {}
env = os.environ.copy()
env["LEAN_PATH"] = str(port) + (":" + env["LEAN_PATH"] if env.get("LEAN_PATH") else "")

for index, module in enumerate(order):
    source = port / (module.replace(".", "/") + ".lean")
    obj = source.with_suffix(".olean")
    sha = hashlib.sha256(source.read_bytes()).hexdigest()
    old = records.get(module, {})
    if old.get("exit_code") == 0 and old.get("sha256") == sha and obj.exists():
        continue
    log = logs / (module + ".log")
    command = ["lake", "env", "lean", "--root=" + str(port), str(source), "-o", str(obj)]
    start = time.monotonic()
    with log.open("w") as output:
        result = subprocess.run(command, cwd=project, env=env, stdout=output, stderr=subprocess.STDOUT)
    records[module] = {"index": index, "sha256": sha, "exit_code": result.returncode,
        "seconds": round(time.monotonic() - start, 3), "log": str(log.relative_to(study))}
    record_file.write_text(json.dumps(records, indent=2) + "\n")
    print(f"{index + 1}/{len(order)} {module}: exit {result.returncode}", flush=True)
    if result.returncode:
        print(log.read_text(), flush=True)
        sys.exit(result.returncode)

print(f"All {len(order)} modules compiled.", flush=True)
