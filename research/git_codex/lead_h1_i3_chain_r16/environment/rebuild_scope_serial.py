#!/usr/bin/env python3
"""Rebuild the scope through the official probe and build scripts."""
import csv
from concurrent.futures import FIRST_COMPLETED, ThreadPoolExecutor, wait
from datetime import datetime, timezone
import hashlib
import json
from pathlib import Path
import re
import shutil
import subprocess
import sys
import time

workers = int(sys.argv[1])
env_path = Path("environment/environment.json")
environment_hash = hashlib.sha256(env_path.read_bytes()).hexdigest()
sources = {p.stem: p for p in Path("source").glob("*.lean")}
imports = {
    m: set(re.findall(r"^\s*(?:public\s+)?import\s+(\S+)", p.read_text(), re.M)) & sources.keys()
    for m, p in sources.items()
}
imports["I3CAudit4"] = set(sources) - {"I3CAudit4"}

def digest(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()

def receipt(m):
    candidates = sorted(Path("build").glob(m + "-*.json"))
    if not candidates:
        return None
    d = json.loads(candidates[-1].read_text())
    obj = Path("objects", m + ".olean")
    if (d["exit_code"] == 0 and d["environment_sha256"] == environment_hash and obj.exists()
            and d["source_sha256"] == d["source_sha256_after"] == digest(sources[m])
            and d["olean_sha256"] == digest(obj)):
        return d
    return None

ok = {m for m in sources if receipt(m) is not None}
remaining = set(sources) - ok

children = {m: set() for m in sources}
for m, deps in imports.items():
    for d in deps:
        children[d].add(m)

def depth(m, ancestry=frozenset()):
    if m in ancestry:
        raise SystemExit(f"Import cycle: {m}")
    if m not in depths:
        depths[m] = 1 + max((depth(a, ancestry | {m}) for a in children[m]), default=0)
    return depths[m]

depths = {}
for m in sources:
    depth(m)

def rebuild(m):
    probe = Path("dev/probe", m + ".lean")
    shutil.copyfile(sources[m], probe)
    log = Path("build", m + ".r16-run5-driver.log")
    results = []
    for stage, cmd in (
        ("probe", ["python3", "dev/probe/run.py", str(probe)]),
        ("official", ["python3", "environment/build.py", m]),
    ):
        start = time.monotonic()
        with log.open("ab") as handle:
            process = subprocess.run(cmd, stdout=handle, stderr=subprocess.STDOUT)
        seconds = round(time.monotonic() - start, 1)
        results.append((stage, process.returncode, seconds))
        if process.returncode:
            break
    if results[-1][1] == 0 and receipt(m) is None:
        results.append(("receipt", 1, 0))
    return m, results

def record(m, results):
    with Path("environment/r16-run5-build-seconds.csv").open("a") as csv_file, Path("PROGRESS.md").open("a") as progress:
        writer = csv.writer(csv_file)
        for stage, code, seconds in results:
            now = datetime.now(timezone.utc).strftime("%H:%M:%S")
            writer.writerow([m, stage, code, seconds, environment_hash])
            print(f"{now} UTC — {m} {stage} — exit {code} — {seconds:.1f}s", file=progress)
    last = results[-1]
    print(f"{m}: exit {last[1]} ({', '.join(f'{a} {c:.1f}s' for a,b,c in results)})", flush=True)

print(f"{len(ok)} current receipts, {len(remaining)} to build, {workers} concurrent jobs", flush=True)
with ThreadPoolExecutor(max_workers=workers) as pool:
    active = {}
    failures = set()
    while remaining or active:
        if digest(env_path) != environment_hash:
            raise SystemExit("Environment changed while rebuilding")
        ready = sorted((m for m in remaining if imports[m] <= ok), key=lambda m: (-depths[m], m))
        for m in ready[:workers-len(active)]:
            active[pool.submit(rebuild, m)] = m
            remaining.remove(m)
        if not active:
            break
        done, _ = wait(active, return_when=FIRST_COMPLETED)
        for future in done:
            m, results = future.result()
            active.pop(future)
            record(m, results)
            if results[-1][1] == 0:
                ok.add(m)
            else:
                failures.add(m)
    print(f"Verified {len(ok)}/{len(sources)}, failed {sorted(failures)}, blocked {len(remaining)}", flush=True)
    sys.exit(0 if len(ok) == len(sources) else 1)
