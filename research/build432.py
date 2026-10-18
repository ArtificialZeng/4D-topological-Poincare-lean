"""Compile only the required upstream closure against frozen Mathlib.

All outputs are isolated here; neither reference source files nor cached
Mathlib objects are modified. This is a compatibility probe, not a proof of
the missing four-dimensional recognition theorem.
"""
import concurrent.futures
import hashlib
import json
import os
from pathlib import Path
import re
import subprocess
import time

ROOT = Path(__file__).resolve().parents[1]
UPSTREAM = ROOT / "differential-geometry"
OUT = ROOT / "research/build432"
MATHLIB = Path("/Users/zeng/Documents/ChatGPT/math/StrongMasonAudit/mathlib")
BIN = Path("/Users/zeng/Documents/ChatGPT/math/StrongMasonAudit/toolchain/lean-4.32.2-darwin_aarch64/bin")
OUT.mkdir(parents=True, exist_ok=True)
OBJS = OUT / "lib/lean"
OBJS.mkdir(parents=True, exist_ok=True)
roots = [
    "DifferentialGeometry.Topology.Homology.Spheres.HomotopySphereCompactness",
    "DifferentialGeometry.Topology.Manifold.GeneralPosition.ChartDiskComplement",
]
dependencies = {}


def source(module):
    return UPSTREAM / (module.replace(".", "/") + ".lean")


def visit(module):
    if module in dependencies:
        return
    text = source(module).read_text()
    imports = re.findall(r"^(?:public )?import\s+([A-Za-z0-9_.]+)", text, re.M)
    dependencies[module] = {m for m in imports if source(m).exists()}
    for dep in dependencies[module]:
        visit(dep)


for root in roots:
    visit(root)

lean_path = subprocess.run(
    [str(BIN / "lake"), "env", "printenv", "LEAN_PATH"],
    cwd=MATHLIB, text=True, capture_output=True, check=True,
).stdout.strip()
env = os.environ.copy()
env["LEAN_PATH"] = str(OBJS) + os.pathsep + lean_path
results = {}


def compile_module(module):
    target = OBJS / (module.replace(".", "/") + ".olean")
    target.parent.mkdir(parents=True, exist_ok=True)
    cmd = [str(BIN / "lean"), "-R", str(UPSTREAM), "-j2",
           "-DautoImplicit=false", "-DmaxSynthPendingDepth=3",
           "-o", str(target), str(source(module))]
    start = time.monotonic()
    proc = subprocess.run(cmd, cwd=UPSTREAM, env=env, text=True, capture_output=True)
    log = OUT / (module + ".log")
    log.write_text(proc.stdout + proc.stderr)
    return {"exit_code": proc.returncode, "seconds": round(time.monotonic()-start, 2),
            "command": cmd, "log": str(log.relative_to(ROOT)),
            "source_sha256": hashlib.sha256(source(module).read_bytes()).hexdigest()}


with concurrent.futures.ThreadPoolExecutor(max_workers=4) as executor:
    pending = set(dependencies)
    running = {}
    while pending or running:
        blocked = {m for m in pending if any(
            d in results and results[d]["exit_code"] != 0 for d in dependencies[m])}
        for module in blocked:
            results[module] = {"exit_code": None, "blocked_by_dependency": True}
        pending -= blocked
        ready = sorted(m for m in pending if all(
            d in results and results[d]["exit_code"] == 0 for d in dependencies[m]))
        for module in ready[:4-len(running)]:
            running[executor.submit(compile_module, module)] = module
            pending.remove(module)
        if not running:
            if pending:
                raise RuntimeError("Dependency scheduler stalled")
            break
        done, _ = concurrent.futures.wait(running, return_when=concurrent.futures.FIRST_COMPLETED)
        for task in done:
            module = running.pop(task)
            results[module] = task.result()
            print(f"{results[module]['exit_code']} {module}", flush=True)
        (OUT / "results.json").write_text(json.dumps({
            "scope": "frozen-version compatibility probe of required upstream closure only",
            "roots": roots, "results": results, "remaining": sorted(pending),
            "running": sorted(running.values()),
        }, indent=2) + "\n")

failed = [m for m, result in results.items() if result["exit_code"] != 0]
(OUT / "results.json").write_text(json.dumps({
    "scope": "frozen-version compatibility probe of required upstream closure only",
    "roots": roots, "results": results, "remaining": [], "running": [],
    "complete": True, "successful_modules": len(results)-len(failed),
    "unsuccessful_modules": len(failed),
}, indent=2) + "\n")
print(f"Compiled {len(results)-len(failed)}/{len(dependencies)} modules; unsuccessful {len(failed)}", flush=True)
raise SystemExit(bool(failed))
