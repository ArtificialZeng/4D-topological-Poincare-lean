import os, re, subprocess, json, time

M = "/Users/zeng/.codex/.chatgpt-projects/g-p-6ad1415d97d4819196422fe58fd19182/stable435/formal/.lake/packages/mathlib"
LEAN = "/Users/zeng/.codex/.chatgpt-projects/g-p-6ad1415d97d4819196422fe58fd19182/toolchains/lean-4.35.0-darwin_aarch64/bin/lean"
WORK = os.path.dirname(os.path.abspath(__file__))
OBJ = os.path.join(WORK, "objects")
base = json.load(open(os.path.join(WORK, "..", "..", "..", "coord/handoffs/DS-001-normal-tube-environment.json")))
env = dict(os.environ, LEAN_PATH=OBJ + ":" + base["LEAN_PATH"])

mods = [
    "Mathlib.Analysis.LocallyConvex.AbsConvex",
    "Mathlib.Analysis.Convex.Caratheodory",
    "Mathlib.Analysis.Convex.Radon",
    "Mathlib.Topology.Semicontinuity.Michael",
]
for m in mods:
    src = os.path.join(M, m.replace(".", "/") + ".lean")
    out = os.path.join(OBJ, m.replace(".", "/") + ".olean")
    os.makedirs(os.path.dirname(out), exist_ok=True)
    t0 = time.time()
    r = subprocess.run([LEAN, f"--root={M}", "-DautoImplicit=false", src, "-o", out],
                       capture_output=True, text=True, env=env, cwd=WORK)
    print(f"{'OK' if r.returncode==0 else 'FAIL'} {m} ({time.time()-t0:.1f}s)", flush=True)
    if r.returncode != 0:
        print(r.stderr[:3000], flush=True)
        break
