#!/usr/bin/env python3
"""Collect every porting error in one pass (see Lenient.lean). Diagnostic only: the .olean files made here
may contain `sorryAx` and are never used by the real build. usage: discover.py MINUTES JOBS"""
import re, subprocess, sys, time, json, hashlib, os
from concurrent.futures import ThreadPoolExecutor, wait, FIRST_COMPLETED
from pathlib import Path
limit, jobs = time.time() + 60 * float(sys.argv[1]), int(sys.argv[2])
OUT, STATE = Path("/tmp/disc/oleans"), Path("/tmp/disc/state.json")
OUT.mkdir(parents=True, exist_ok=True)
state = json.loads(STATE.read_text()) if STATE.exists() else {}
mods = Path("ci/order.txt").read_text().split(); S = set(mods); pos = {m: i for i, m in enumerate(mods)}
src = {m: Path(m.replace(".", "/") + ".lean") for m in mods}
dep = {m: {x for x in re.findall(r"^(?:public )?import (\S+)", src[m].read_text(), re.M) if x in S} for m in mods}
sha = {m: hashlib.sha256(src[m].read_bytes()).hexdigest() for m in mods}
done = {m for m in mods if state.get(m, {}).get("sha") == sha[m] and state[m].get("ok")}
env = dict(os.environ, LEAN_PATH=f"{OUT}:{os.environ['LEAN_PATH']}")
def run(m):
    t = time.time()
    try:
        p = subprocess.run(["lean", "--run", "ci/Lenient.lean", str(src[m]), m, str(OUT / (m.replace(".", "/") + ".olean"))],
                           env=env, capture_output=True, text=True, timeout=5400)
        return m, p.returncode, p.stdout + p.stderr, time.time() - t
    except subprocess.TimeoutExpired: return m, 99, "@@TIMEOUT", time.time() - t
def publish():
    STATE.write_text(json.dumps(state))
    d = Path("/tmp/logs"); (d / "errors.json").write_text(json.dumps(
        {m: s for m, s in state.items() if s.get("log")}, indent=0, ensure_ascii=False))
    ok = sum(1 for m in mods if state.get(m, {}).get("sha") == sha[m])
    (d / "summary.txt").write_text(f"{time.strftime('%F %T')} UTC\nchecked {ok}/{len(mods)}\nfiles with errors "
        f"{sum(1 for m in mods if state.get(m, {}).get('n'))}\nerrors {sum(state.get(m, {}).get('n', 0) for m in mods)}\n")
    subprocess.run("cd /tmp/logs && git add -A && git commit -qm log && git push -q origin HEAD:leaneval-logs", shell=True)
rem = {m: dep[m] - done for m in mods}; todo = [m for m in mods if m not in done]; started = set(); last = time.time()
blocked = set()
with ThreadPoolExecutor(jobs) as ex:
    fs = set()
    while True:
        if time.time() < limit:
            for m in todo:
                if len(fs) >= jobs: break
                if m not in started and not (rem[m] - done): started.add(m); fs.add(ex.submit(run, m))
        if not fs: break
        fin, fs = wait(fs, timeout=60, return_when=FIRST_COMPLETED)
        for f in fin:
            m, rc, log, dt = f.result(); n = log.count("@@ERR")
            state[m] = dict(sha=sha[m], ok=rc == 0, n=n if rc == 0 else max(n, 1), sec=round(dt), log=log[-60000:] if n or rc else "")
            if rc == 0 and not (n and m.endswith('.Port436')): done.add(m)
            print(f"{len(done)}/{len(mods)} rc={rc} err={n} {dt:.0f}s {m}", flush=True)
        if time.time() - last > 480: publish(); last = time.time()
publish()
left = [m for m in mods if m not in done]
if not left: s = "done"
elif time.time() >= limit: s = "partial"
else: s = "stuck"
print(s, len(left), left[:10]); open(os.environ["GITHUB_OUTPUT"], "a").write(f"state={s}\n")
