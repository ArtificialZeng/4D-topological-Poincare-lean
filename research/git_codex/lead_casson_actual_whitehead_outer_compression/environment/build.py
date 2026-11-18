#!/usr/bin/env python3
"""Run pinned Lean against a source snapshot with measured wall and RSS guards."""
import argparse
import ctypes
import datetime
import hashlib
import json
import os
from pathlib import Path
import re
import signal
import subprocess
import time

root = Path(__file__).resolve().parents[1]
config_path = root / "environment/environment.json"
config = json.loads(config_path.read_text())
parser = argparse.ArgumentParser(description=__doc__)
parser.add_argument("mode", choices=["probe", "official", "reference"])
parser.add_argument("module")
args = parser.parse_args()
official = args.mode == "official"
reference = args.mode == "reference"
pattern = r"[A-Za-z][A-Za-z0-9_]*(?:[.][A-Za-z][A-Za-z0-9_]*)*" if reference else r"[A-Za-z][A-Za-z0-9_]*"
if not re.fullmatch(pattern, args.module):
    parser.error("expected a Lean module name")
source_dir = root / ("source" if official else "dev")
source = source_dir / (args.module + ".lean")
if reference:
    dg = Path(config["reference_source_root"])
    source_dir = dg if args.module.startswith("DifferentialGeometry.") else dg / ".lake/packages/mathlib"
    source = source_dir / (args.module.replace(".", "/") + ".lean")
object_dir = root / ("reference-objects" if reference else "objects" if official else "dev/objects")
receipt_dir = root / ("build" if official else "dev/reference-runs" if reference else "dev/runs")
object_dir.mkdir(exist_ok=True)
receipt_dir.mkdir(exist_ok=True)
attempts = list(receipt_dir.glob(args.module + "-*.json"))
if official and len(attempts) >= config["max_official_attempts"]:
    parser.error("official attempt limit reached")
stem = receipt_dir / f"{args.module}-{len(attempts) + 1:03}"
snapshot = Path(str(stem) + ".source.lean.txt")
snapshot.write_bytes(source.read_bytes())
log = Path(str(stem) + ".log")
obj = object_dir / (args.module.replace(".", "/") + ".olean")
obj.parent.mkdir(exist_ok=True, parents=True)
command = [
    config["lean"], "-DautoImplicit=false", f"-DmaxHeartbeats={config['max_heartbeats']}",
    f"--root={source_dir}", str(source), "-o", str(obj),
]
env = os.environ.copy()
env["LEAN_PATH"] = config["LEAN_PATH"] + ("" if official or reference else f":{object_dir}")
for key in ("LEAN_SYSROOT", "LEAN_SRC_PATH"):
    env.pop(key, None)

# Darwin proc_pid_rusage v2, with ri_resident_size at offset 72.
# This monitors our own child when the sandbox denies ps.
libproc = ctypes.CDLL("/usr/lib/libproc.dylib", use_errno=True)
get_usage = libproc.proc_pid_rusage
get_usage.argtypes = [ctypes.c_int, ctypes.c_int, ctypes.c_void_p]
usage = (ctypes.c_uint64 * 32)()
start = time.monotonic()
timestamp = datetime.datetime.now(datetime.timezone.utc).isoformat()
kill = None
samples = 0
peak = 0
with log.open("w") as out:
    proc = subprocess.Popen(command, cwd=root, env=env, stdout=out, stderr=subprocess.STDOUT)
    while True:
        pid, status, usage_final = os.wait4(proc.pid, os.WNOHANG)
        if pid:
            break
        if get_usage(proc.pid, 2, ctypes.byref(usage)) == 0:
            samples += 1
            peak = max(peak, usage[9])
        if peak > config["max_rss_bytes"]:
            kill = "RSS"
        elif time.monotonic() - start > config["max_seconds"]:
            kill = "TIME"
        if kill:
            proc.send_signal(signal.SIGKILL)
            _, status, usage_final = os.wait4(proc.pid, 0)
            break
        time.sleep(0.1)
proc.returncode = os.waitstatus_to_exitcode(status)
peak = max(peak, usage_final.ru_maxrss)
elapsed = time.monotonic() - start
if not kill:
    if peak > config["max_rss_bytes"]:
        kill = "RSS"
    elif elapsed > config["max_seconds"]:
        kill = "TIME"
    elif samples == 0:
        kill = "NO_LIVE_RSS_SAMPLES"
code = 124 if kill else proc.returncode

def digest(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()

receipt = dict(mode=args.mode, command=command, started_at=timestamp, elapsed_seconds=elapsed,
               peak_rss_bytes=peak, live_rss_samples=samples, exit_code=code, guard=kill,
               source_sha256=digest(snapshot), source_sha256_after=digest(source),
               environment_sha256=digest(config_path), log_sha256=digest(log))
if code == 0:
    receipt["olean_sha256"] = digest(obj)
Path(str(stem) + ".json").write_text(json.dumps(receipt, indent=2) + "\n")
print(log.read_text(), end="")
print(f"exit={code} elapsed={elapsed:.2f}s peak_RSS={peak / 1024**3:.2f} GiB samples={samples} {stem.name}")
raise SystemExit(code)
