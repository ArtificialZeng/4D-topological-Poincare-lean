#!/usr/bin/env python3
"""Error scan spread over several runners. Diagnostic only, like discover.py.
  swarm.py daemon                 compiles whatever is in the queue, in the background, for the whole job
  swarm.py round I                merge the other runners' results of round I-1, plan, queue my share, pack at the deadline
  swarm.py merge                  only merge, before the final save
Every runner computes the same plan from the same merged state; results travel as workflow artifacts."""
import heapq, json, os, re, hashlib, signal, subprocess, sys, time
from pathlib import Path
B = Path(os.environ.get("SWARM_DIR", "/tmp/swarm")); OL = B / "oleans"; RES = B / "res"
SHARD, SHARDS = int(os.environ["SHARD"]), int(os.environ["SHARDS"]); JOBS = int(os.environ.get("JOBS", 3))
T0, DT = float(os.environ["T0"]), float(os.environ["DT"]); RUN = os.environ["GITHUB_RUN_ID"]
FT = float(os.environ.get("FILE_TIMEOUT", 2700)); sh = lambda c: subprocess.run(c, shell=True, check=True)
# "kernel" mode (ci/scan-mode): every file is compiled once more with the kernel switched on, against the .olean files
# that exist already. Nothing depends on anything then, and the new .olean files are thrown away.
MODE = Path("ci/scan-mode").read_text().strip() if Path("ci/scan-mode").exists() else "errors"; KER = MODE == "kernel"
# "lake" mode: the real build. Every file is built by `lake build +Module` (kernel on, nothing lenient) in dependency order, and
# everything Lake writes for it is passed on. A file counts as done only for the present text of itself and of all it imports.
LAKE = MODE == "lake"
def jload(p, d): return json.loads(Path(p).read_text()) if Path(p).exists() else d
def jsave(p, x): t = Path(str(p) + ".tmp"); t.write_text(json.dumps(x)); t.rename(p)
src = lambda m: Path(m.replace(".", "/") + ".lean"); olean = lambda m: OL / ("lib/lean/" if LAKE else "") / (m.replace(".", "/") + ".olean")
def products(m):
    if not LAKE: return list(olean(m).parent.glob(olean(m).name + "*"))
    return [f for d in (olean(m).parent, OL / "ir" / Path(m.replace(".", "/")).parent) for f in d.glob(olean(m).stem + ".*")]
def graph():
    mods = Path("ci/order.txt").read_text().split(); S = set(mods); dep, sha, size = {}, {}, {}
    for m in mods:
        b = src(m).read_bytes(); sha[m] = hashlib.sha256(b).hexdigest(); size[m] = len(b)
        dep[m] = [x for x in dict.fromkeys(re.findall(r"^(?:public )?import (\S+)", b.decode(), re.M)) if x in S]
    if LAKE:
        for m in mods: sha[m] = hashlib.sha256(" ".join([sha[m]] + [sha[d] for d in dep[m]]).encode()).hexdigest()  # mods is sorted by dependency
    return mods, dep, sha, size

def memory():
    """Free memory in GiB, and the memory used by each process group."""
    free = int(re.search(r"MemAvailable:\s+(\d+)", Path("/proc/meminfo").read_text())[1]) / 2**20; use = {}
    for l in subprocess.run(["ps", "-eo", "pgid=,rss="], capture_output=True, text=True).stdout.splitlines():
        g, k = l.split(); use[int(g)] = use.get(int(g), 0) + int(k) / 2**20
    return free, use
def kill(p):
    try: os.killpg(p.pid, signal.SIGKILL)
    except ProcessLookupError: pass
    p.wait()

def daemon():
    procs = {}; peak = {}; cap = JOBS; RES.mkdir(parents=True, exist_ok=True); lp = f"{OL}:{os.environ['LEAN_PATH']}"
    while not (B / "stop").exists():
        free, use = memory()
        for m, x in procs.items(): peak[m] = max(peak.get(m, 0), use.get(x[0].pid, 0))
        if free < .8 and len(procs) > 1 and not os.environ.get("SWARM_TEST"):  # before the machine starts to swap: stop the file started last, it is done again later
            m = max(procs, key=lambda m: procs[m][1]); kill(procs[m][0]); procs[m][3].close(); del procs[m]; cap = len(procs); print(f"memory is short: {m} stopped", flush=True)
        for m, (p, t, h, f) in list(procs.items()):
            rc = p.poll()
            if rc is None and time.time() - t > FT: kill(p); rc = 99
            if rc is None: continue
            for x in Path("/tmp/junk").glob(f"{m}.olean*"): x.unlink()
            f.close(); log = (B / f"log-{m}").read_text(errors="replace"); (B / f"log-{m}").unlink(); n = log.count("@@ERR")
            if rc: log += f"\n@@EXIT {rc}"
            jsave(RES / f"{m}.json", dict(sha=h, ok=rc == 0, n=n if rc == 0 else max(n, 1), sec=round(time.time() - t), mem=round(peak.pop(m, 0), 1),
                                          log=log[-60000:] if n or rc else "", t=time.time(), run=RUN, k=LAKE and "lake" or KER)); del procs[m]; cap = JOBS
        q = jload(B / "queue.json", dict(mods=[], have=[], dep={})); have = set(q["have"]); redo = set(q.get("redo", [])); fin = {p.name[:-5] for p in RES.glob("*.json")}
        only = jload(B / "reserved.json", None)
        for m in q["mods"]:
            if len(procs) >= cap or procs and free < 5 and not os.environ.get("SWARM_TEST"): break
            if m in procs or m in fin or (m in have and m not in redo) or (only is not None and m not in only): continue
            if all(d in have or d in fin and json.loads((RES / f"{d}.json").read_text())["ok"] for d in q["dep"][m]):
                f = open(B / f"log-{m}", "w"); h = q["sha"][m] if LAKE else hashlib.sha256(src(m).read_bytes()).hexdigest()
                procs[m] = (subprocess.Popen(["bash", "ci/scan1.sh", str(src(m)), m, f"/tmp/junk/{m}.olean" if KER else str(olean(m))], stdout=f,
                            stderr=subprocess.STDOUT, start_new_session=True, env=dict(os.environ, LEAN_PATH=lp, KERNEL="1" if KER else "", MODE=MODE)), time.time(), h, f); free -= 2.5
        jsave(B / "running.json", {m: x[1] for m, x in procs.items()}); time.sleep(1)
    for x in procs.values(): kill(x[0])

def plan(mods, dep, cost, done, avail, bad, busy, shards, jobs, budget, dup=200):
    todo = [m for m in mods if m not in done and m not in bad]; idx = {m: i for i, m in enumerate(mods)}; kids = {m: [] for m in mods}
    for m in todo:
        for d in dep[m]:
            if d not in avail: kids[d].append(m)
    tail = {}  # "avail" also holds files that must be checked again but whose earlier .olean is good enough for others
    for m in reversed(todo): tail[m] = cost[m] + max((tail[k] for k in kids[m]), default=0)
    fin = [{} for _ in range(shards)]; slots = [[0.0] * jobs for _ in range(shards)]; out = [[] for _ in range(shards)]
    for m, (s, left) in busy.items(): fin[s][m] = left; heapq.heapreplace(slots[s], slots[s][0] + left)
    INF = 1e9
    def missing(m, s):
        seen, st = set(), [m]
        while st:
            for d in dep[st.pop()]:
                if d not in avail and d not in fin[s] and d not in seen:
                    if d in bad or d in busy: return None
                    seen.add(d); st.append(d)
        return sorted(seen, key=idx.get)
    def sim(ms, s, commit):
        f, sl = {}, sorted(slots[s])
        for x in ms:
            f[x] = max([sl[0]] + [f.get(d) or fin[s].get(d, 0) for d in dep[x] if d not in avail]) + cost[x]; heapq.heapreplace(sl, f[x])
        if commit: fin[s].update(f); slots[s] = sl; out[s] += ms
        return f[ms[-1]]
    ind = {m: sum(d not in avail for d in dep[m]) for m in todo}; h = [(-tail[m], idx[m], m) for m in todo if not ind[m]]; heapq.heapify(h)
    while h:
        _, _, m = heapq.heappop(h)
        if m not in busy:
            best = None
            for s in range(shards):
                ms = missing(m, s)
                if ms is None or sum(cost[x] for x in ms) > dup: continue
                start = min(slots[s]); f = sim(ms + [m], s, False)
                if start < budget and (best is None or f < best[0]): best = (f, s, ms)
            if best is None: continue
            sim(best[2] + [m], best[1], True)
        for k in kids[m]:
            ind[k] -= 1
            if not ind[k]: heapq.heappush(h, (-tail[k], idx[k], k))
    return out

def merge(state, new):
    for m, s in new.items():
        if m not in state or s.get("t", 0) >= state[m].get("t", 0): state[m] = s
def rnd(i):
    t1 = time.time(); state = jload(B / "state.json", {}); peers = {}; commit = None
    # The last two rounds are read, in case an upload came late; reading one twice does no harm.
    for x, d in sorted(((jload(d / "part.json", {}), d) for d in Path(os.environ.get("SWARM_IN", "/tmp/in")).glob("*")), key=lambda y: (y[0].get("round", -1), str(y[1]))):
        if not x: continue
        if x["shard"] != SHARD and (d / "oleans.tar.zst").exists(): sh(f"tar --zstd -xf {d}/oleans.tar.zst -C {OL}")
        merge(state, x["state"]); peers[x["shard"]] = x
        if x["shard"] == 0: commit = x["commit"]
    if i < 0: return jsave(B / "state.json", state)
    if commit: subprocess.run(f"git fetch -q origin {commit} && git checkout -q {commit} -- Submission", shell=True)
    mods, dep, sha, size = graph()
    # A file that uses `module` stores addresses into the output of its imports: redo it when one of those was redone.
    ismod = {m for m in mods if re.search(r"^module\b", src(m).read_text(), re.M)}; drop = set(); T = lambda m: state[m].get("t", 0)
    # Results from before this time stamp may have been built against an earlier version of an import.
    for m in mods if MODE == "errors" else []:
        if m in ismod and m in state and (T(m) < 1798180300 or any(d in ismod and (d in drop or d in state and T(d) > T(m)) for d in dep[m])): drop.add(m)
    newest = max([T(m) for m in ismod if m in state], default=0)
    drop |= {m for m, s in state.items() if not s["ok"] and ("region_reader" in s["log"] and T(m) < newest or s.get("run") != RUN)}
    if MODE == "errors" and Path("ci/redo.txt").exists(): drop |= {m for m in Path("ci/redo.txt").read_text().split() if m in state and state[m].get("run") != RUN}
    if KER: drop = {m for m, s in state.items() if s.get("k") is not True}
    if LAKE: drop = {m for m, s in state.items() if s.get("k") != "lake" or not s["ok"] and s.get("run") != RUN}
    if drop: print(f"to redo because of their imports: {len(drop)}")
    state = {m: s for m, s in state.items() if m not in drop}
    cur = {m: s for m, s in state.items() if m in sha and s["sha"] == sha[m]}
    done = {m for m, s in cur.items() if s["ok"] and (not s["n"] or s.get("run") == RUN)}; bad = {m for m, s in cur.items() if not s["ok"] and s.get("run") == RUN}
    cost = {m: (size[m] / 1e6 * 780 + 9) / (20 if os.environ.get("SWARM_TEST") else 1) for m in mods}
    for m, s in cur.items():
        if s.get("run") == RUN: cost[m] = s["sec"]
    for s in state: # an edited file that was slow in this run is probably still slow
        if s in cost and state[s].get("run") == RUN: cost[s] = max(cost[s], .7 * state[s]["sec"])
    now = time.time(); busy = {}
    for s, x in peers.items():
        for m, st in x["running"].items():
            if m not in done and m in cost and m not in busy: busy[m] = (s, max(15, cost[m] - (now - st)))
    avail = done  # few changes are left, so an edited import is always compiled before the files that use it
    if KER: avail = {m for m in mods if olean(m).exists()}
    out = plan(mods, dep, cost, done, avail, bad, busy, SHARDS, JOBS, DT * 1.3); mine = [m for m, (s, _) in busy.items() if s == SHARD] + out[SHARD]
    # my own fresh results that have been merged are no longer needed as separate files
    for p in RES.glob("*.json"):
        s = json.loads(p.read_text()); m = p.name[:-5]
        if m in sha and s["sha"] != sha[m] or m in done or m in drop: p.unlink(missing_ok=True)
    have = [m for m in avail if olean(m).exists()]
    jsave(B / "queue.json", dict(mods=mine, have=have, redo=[m for m in have if m not in done], dep={m: dep[m] for m in mine}, sha={m: sha[m] for m in mine})); (B / "reserved.json").unlink(missing_ok=True); jsave(B / "state.json", state)
    left = len(mods) - len(done); end = T0 + (i + 1) * DT
    print(f"round {i}: done {len(done)}/{len(mods)}, errors in {sum(1 for s in cur.values() if s['n'])} files, failed {len(bad)}, running {len(busy)}, "
          f"queued per runner {[len(o) for o in out]}, planning took {time.time()-t1:.0f}s, {end-time.time():.0f}s to go", flush=True)
    if SHARD == 0: publish(state, cur, mods, len(done), bad)
    if not busy and not any(out):
        print("nothing left to do"); open(os.environ["GITHUB_ENV"], "a").write("FIN=1\n"); (B / "stop").touch(); return
    packed = jload(B / "packed.json", {})
    while time.time() < end:
        r = jload(B / "running.json", {}); f = {p.name[:-5] for p in RES.glob("*.json")}
        time.sleep(min(5, max(.1, end - time.time())))
    # hand over: name what I am busy with, plus the next few files, so that nobody else is given them
    fin = {p.name[:-5]: json.loads(p.read_text()) for p in RES.glob("*.json")}; run = jload(B / "running.json", {})
    ok = set(have) | {m for m, s in fin.items() if s["ok"]}
    nxt = [m for m in mine if m not in fin and m not in run and all(d in ok or d in run for d in dep[m])][:JOBS + 1]
    jsave(B / "reserved.json", nxt + list(run)); time.sleep(1.5); run = jload(B / "running.json", {})
    fin = {p.name[:-5]: json.loads(p.read_text()) for p in RES.glob("*.json")}
    new = {m: s for m, s in fin.items() if packed.get(m) != s["t"]}; o = B / "out"; subprocess.run(f"rm -rf {o}", shell=True); o.mkdir()
    fl = [] if KER else [str(f.relative_to(OL)) for m, s in new.items() if s["ok"] for f in products(m)]; (B / "list").write_text("\n".join(fl) + "\n")
    if fl: sh(f"tar --zstd -cf {o}/oleans.tar.zst -C {OL} -T {B}/list")
    head = subprocess.run("git fetch -q origin leaneval-4.36 && git rev-parse FETCH_HEAD", shell=True, capture_output=True, text=True).stdout.strip() if SHARD == 0 else ""
    jsave(o / "part.json", dict(shard=SHARD, round=i, state=new, running={**{m: time.time() for m in nxt if m not in fin}, **run}, commit=head))
    packed.update({m: s["t"] for m, s in new.items()}); jsave(B / "packed.json", packed); print(f"packed {len(new)} results, still running {list(run)}")
def publish(state, cur, mods, nd, bad):
    L = Path("/tmp/logs")
    if not L.exists() and not os.environ.get("SWARM_TEST"):
        url = f"https://x-access-token:{os.environ['GH_TOKEN']}@github.com/{os.environ['GITHUB_REPOSITORY']}"
        sh(f"git clone -q --depth 1 --branch leaneval-logs {url} /tmp/logs; git -C /tmp/logs config user.name 'github-actions[bot]'; "
           "git -C /tmp/logs config user.email '41898282+github-actions[bot]@users.noreply.github.com'")
    if not L.exists(): return
    (L / "errors.json").write_text(json.dumps({m: s for m, s in state.items() if s.get("log")}, indent=0, ensure_ascii=False))
    (L / "summary.txt").write_text(f"{time.strftime('%F %T')} UTC\nchecked {len(cur)}/{len(mods)}\nfiles with errors {sum(1 for s in cur.values() if s['n'])}\n"
        f"errors {sum(s['n'] for s in cur.values())}\nfailed {sorted(bad)}\nkernel {KER}, CPU hours {sum(s['sec'] for s in cur.values())/3600:.1f}\n"
        + "".join(f"{s['sec']} {s.get('mem', '')} {m}\n" for m, s in sorted(cur.items(), key=lambda x: -x[1]["sec"])[:150]))
    subprocess.run("cd /tmp/logs && git add -A && git commit -qm log && git push -q origin HEAD:leaneval-logs", shell=True)
if __name__ == "__main__": daemon() if sys.argv[1] == "daemon" else rnd(int(sys.argv[2]) if sys.argv[1] == "round" else -1)
