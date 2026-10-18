import os, re, subprocess, json, sys, time

R = "/Users/zeng/.codex/.chatgpt-projects/g-p-6ad1415d97d4819196422fe58fd19182/stable435/differential-geometry"
B = os.path.join(R, ".lake/build/lib/lean")
LEAN = "/Users/zeng/.codex/.chatgpt-projects/g-p-6ad1415d97d4819196422fe58fd19182/toolchains/lean-4.35.0-darwin_aarch64/bin/lean"
WORK = os.path.dirname(os.path.abspath(__file__))
SRC = os.path.join(WORK, "src")
OBJ = os.path.join(WORK, "objects")
os.makedirs(SRC, exist_ok=True)
os.makedirs(OBJ, exist_ok=True)

def path_of(mod): return os.path.join(R, mod.replace(".", "/") + ".lean")
def olean_of(mod): return os.path.join(B, mod.replace(".", "/") + ".olean")

def imports(mod):
    p = path_of(mod)
    if not os.path.exists(p): return None
    return [m.group(1) for line in open(p, encoding="utf-8") if (m := re.match(r"^import\s+(\S+)", line))]

start = "DifferentialGeometry.Topology.Engulfing.ProtectedPolyhedron"
seen = set(); stack = [start]
while stack:
    m = stack.pop()
    if m in seen: continue
    seen.add(m)
    for i in imports(m) or []:
        if i.startswith("DifferentialGeometry") and i not in seen:
            stack.append(i)

# topological order (dependencies first)
order = []
state = {}  # 0 visiting, 1 done
def visit(m):
    if state.get(m) == 1: return
    if state.get(m) == 0:
        print("CYCLE at", m); sys.exit(1)
    state[m] = 0
    for i in imports(m) or []:
        if i.startswith("DifferentialGeometry") and i in seen:
            visit(i)
    state[m] = 1
    order.append(m)
for m in sorted(seen):
    visit(m)

# copy sources
for m in order:
    src = path_of(m)
    dst = os.path.join(SRC, m.replace(".", "/") + ".lean")
    os.makedirs(os.path.dirname(dst), exist_ok=True)
    with open(src, "rb") as f: data = f.read()
    with open(dst, "wb") as f: f.write(data)

base = json.load(open(os.path.join(WORK, "..", "..", "..", "coord/handoffs/DS-001-normal-tube-environment.json")))
lean_path = OBJ + ":" + base["LEAN_PATH"]
env = dict(os.environ, LEAN_PATH=lean_path)

failed = []
for n, m in enumerate(order, 1):
    src = os.path.join(SRC, m.replace(".", "/") + ".lean")
    out = os.path.join(OBJ, m.replace(".", "/") + ".olean")
    os.makedirs(os.path.dirname(out), exist_ok=True)
    t0 = time.time()
    r = subprocess.run([LEAN, f"--root={SRC}", "-DautoImplicit=false", src, "-o", out],
                       capture_output=True, text=True, env=env, cwd=WORK)
    dt = time.time() - t0
    status = "OK" if r.returncode == 0 else "FAIL"
    print(f"[{n}/{len(order)}] {status} {m} ({dt:.1f}s)", flush=True)
    if r.returncode != 0:
        failed.append(m)
        with open(os.path.join(WORK, "failures.log"), "a") as f:
            f.write(f"=== {m} ===\n{r.stderr[:4000]}\n{r.stdout[:2000]}\n")
print("FAILED:", len(failed))
for m in failed: print("  ", m)
json.dump({"order": order, "failed": failed}, open(os.path.join(WORK, "build_report.json"), "w"), indent=1)
