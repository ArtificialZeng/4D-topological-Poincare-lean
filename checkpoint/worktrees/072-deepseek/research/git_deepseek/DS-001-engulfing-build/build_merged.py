import os, re, subprocess, json, time

M = "/Users/zeng/.codex/.chatgpt-projects/g-p-6ad1415d97d4819196422fe58fd19182/stable435/formal/.lake/packages/mathlib"
LEAN = "/Users/zeng/.codex/.chatgpt-projects/g-p-6ad1415d97d4819196422fe58fd19182/toolchains/lean-4.35.0-darwin_aarch64/bin/lean"
WORK = os.path.dirname(os.path.abspath(__file__))
SRC = os.path.join(WORK, "src")
MERGED = os.path.join(WORK, "merged")
env = dict(os.environ, LEAN_PATH=MERGED)

report = json.load(open(os.path.join(WORK, "build_report.json")))
order = report["order"]
failed = []
for n, m in enumerate(order, 1):
    src = os.path.join(SRC, m.replace(".", "/") + ".lean")
    out = os.path.join(MERGED, m.replace(".", "/") + ".olean")
    if os.path.lexists(out):
        print(f"[{n}/{len(order)}] have {m}", flush=True)
        continue
    os.makedirs(os.path.dirname(out), exist_ok=True)
    t0 = time.time()
    r = subprocess.run([LEAN, "-DautoImplicit=false", src, "-o", out],
                       capture_output=True, text=True, env=env, cwd=WORK)
    ok = r.returncode == 0
    print(f"[{n}/{len(order)}] {'OK' if ok else 'FAIL'} {m} ({time.time()-t0:.1f}s)", flush=True)
    if not ok:
        failed.append(m)
        with open(os.path.join(WORK, "merged_failures.log"), "a") as f:
            f.write(f"=== {m} ===\n{r.stdout[:2000]}\n{r.stderr[:2000]}\n")
        break
print("FAILED:", len(failed), failed[:5])
