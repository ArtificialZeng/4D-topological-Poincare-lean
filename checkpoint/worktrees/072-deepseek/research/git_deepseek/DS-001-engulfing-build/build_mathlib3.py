import os, subprocess, json, time
M = "/Users/zeng/.codex/.chatgpt-projects/g-p-6ad1415d97d4819196422fe58fd19182/stable435/formal/.lake/packages/mathlib"
LEAN = "/Users/zeng/.codex/.chatgpt-projects/g-p-6ad1415d97d4819196422fe58fd19182/toolchains/lean-4.35.0-darwin_aarch64/bin/lean"
WORK = os.path.dirname(os.path.abspath(__file__))
MERGED = os.path.join(WORK, "merged")
env = dict(os.environ, LEAN_PATH=MERGED)
mods = [
    "Mathlib.Analysis.LocallyConvex.AbsConvex",
    "Mathlib.Topology.Semicontinuity.Michael",
    "Mathlib.Analysis.Convex.Radon",
]
for m in mods:
    src = os.path.join(M, m.replace(".", "/") + ".lean")
    out = os.path.join(MERGED, m.replace(".", "/") + ".olean")
    os.makedirs(os.path.dirname(out), exist_ok=True)
    t0 = time.time()
    r = subprocess.run([LEAN, "-DautoImplicit=false", src, "-o", out],
                       capture_output=True, text=True, env=env, cwd=M)
    ok = r.returncode == 0
    print(f"{'OK' if ok else 'FAIL'} {m} ({time.time()-t0:.1f}s)", flush=True)
    if not ok:
        print(r.stdout[:2000], flush=True); print(r.stderr[:2000], flush=True); break
