import os, re, subprocess, json, time, sys

M = "/Users/zeng/.codex/.chatgpt-projects/g-p-6ad1415d97d4819196422fe58fd19182/stable435/formal/.lake/packages/mathlib"
R = "/Users/zeng/.codex/.chatgpt-projects/g-p-6ad1415d97d4819196422fe58fd19182/stable435/differential-geometry"
LEAN = "/Users/zeng/.codex/.chatgpt-projects/g-p-6ad1415d97d4819196422fe58fd19182/toolchains/lean-4.35.0-darwin_aarch64/bin/lean"
WORK = os.path.dirname(os.path.abspath(__file__))
MERGED = os.path.join(WORK, "merged")
env = dict(os.environ, LEAN_PATH=MERGED)
rx = re.compile(r'^(?:public |private )?import\s+(\S+)')

def src_and_root(mod):
    for root in (R, M):
        p = os.path.join(root, mod.replace(".", "/") + ".lean")
        if os.path.exists(p): return p, root
    return None, None

def imports(mod):
    p, _ = src_and_root(mod)
    if not p: return []
    return [m.group(1) for line in open(p, encoding="utf-8") if (m := rx.match(line))]

def built(mod):
    return os.path.exists(os.path.join(MERGED, mod.replace(".", "/") + ".olean"))

target = sys.argv[1] if len(sys.argv) > 1 else "DifferentialGeometry.Topology.Engulfing.NewmanTheorem"
for round_ in range(20):
    seen = set(); stack = [target]
    while stack:
        m = stack.pop()
        if m in seen: continue
        seen.add(m)
        for i in imports(m):
            if (i.startswith("DifferentialGeometry") or i.startswith("Mathlib")) and i not in seen:
                stack.append(i)
    missing = [m for m in seen if not built(m)]
    print(f"round {round_}: closure {len(seen)}, missing {len(missing)}", flush=True)
    if not missing:
        print("DONE", flush=True); break
    order = []; state = {}
    def visit(m):
        if state.get(m) == 1: return
        if state.get(m) == 0: return
        state[m] = 0
        for i in imports(m):
            if i in missing and i != m: visit(i)
        state[m] = 1; order.append(m)
    for m in missing: visit(m)
    fails = 0
    for m in order:
        src, root = src_and_root(m)
        if src is None:
            print("  NO SOURCE", m, flush=True); fails += 1; break
        out = os.path.join(MERGED, m.replace(".", "/") + ".olean")
        os.makedirs(os.path.dirname(out), exist_ok=True)
        t0 = time.time()
        r = subprocess.run([LEAN, "-DautoImplicit=false", src, "-o", out],
                           capture_output=True, text=True, env=env, cwd=root)
        ok = r.returncode == 0
        print(f"  {'OK' if ok else 'FAIL'} {m} ({time.time()-t0:.1f}s)", flush=True)
        if not ok:
            fails += 1
            with open(os.path.join(WORK, "all_failures.log"), "a") as f:
                f.write(f"=== {m} ===\n{r.stdout[:1200]}\n{r.stderr[:1200]}\n")
            break
    if fails:
        print("STOPPED", flush=True); break
print("final missing:", len([m for m in seen if not built(m)]), flush=True)
