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
# Files that had errors in an earlier job are checked once more: many errors only came from files they import.
done = {m for m in mods if state.get(m, {}).get("sha") == sha[m] and state[m].get("ok") and not state[m].get("n")}
env = dict(os.environ, LEAN_PATH=f"{OUT}:{os.environ['LEAN_PATH']}")
def run(m):
    t = time.time(); h = hashlib.sha256(src[m].read_bytes()).hexdigest()
    try:
        p = subprocess.run(["lean", "--run", "ci/Lenient.lean", str(src[m]), m, str(OUT / (m.replace(".", "/") + ".olean"))],
                           env=env, capture_output=True, text=True, timeout=5400)
        return m, p.returncode, p.stdout + p.stderr, time.time() - t, h
    except subprocess.TimeoutExpired: return m, 99, "@@TIMEOUT", time.time() - t, h
def publish():
    STATE.write_text(json.dumps(state))
    d = Path("/tmp/logs"); (d / "errors.json").write_text(json.dumps(
        {m: s for m, s in state.items() if s.get("log")}, indent=0, ensure_ascii=False))
    ok = sum(1 for m in mods if state.get(m, {}).get("sha") == sha[m])
    (d / "summary.txt").write_text(f"{time.strftime('%F %T')} UTC\nchecked {ok}/{len(mods)}\nfiles with errors "
        f"{sum(1 for m in mods if state.get(m, {}).get('n'))}\nerrors {sum(state.get(m, {}).get('n', 0) for m in mods)}\n")
    subprocess.run("cd /tmp/logs && git add -A && git commit -qm log && git push -q origin HEAD:leaneval-logs", shell=True)
def refresh():
    """Pick up fixes pushed while this job runs."""
    if subprocess.run("git fetch -q origin leaneval-4.36 && git checkout -q FETCH_HEAD -- Submission", shell=True).returncode: return
    for m in mods:
        h = hashlib.sha256(src[m].read_bytes()).hexdigest()
        if h != sha[m]: sha[m] = h; done.discard(m); started.discard(m); print("changed", m, flush=True)
# Longest remaining chain first, so the machine stays busy.
kids = {m: [] for m in mods}
for m in mods:
    for d in dep[m]: kids[d].append(m)
tail = {}
for m in reversed(mods): tail[m] = 8 + src[m].stat().st_size / 1000 + max((tail[k] for k in kids[m]), default=0)
todo = sorted(mods, key=lambda m: -tail[m]); started, running = set(done), set(); last = time.time()
with ThreadPoolExecutor(jobs) as ex:
    fs = set()
    while True:
        if time.time() < limit:
            for m in todo:
                if len(fs) >= jobs: break
                if m not in started and m not in running and dep[m] <= done:
                    started.add(m); running.add(m); fs.add(ex.submit(run, m))
        if not fs: break
        fin, fs = wait(fs, timeout=60, return_when=FIRST_COMPLETED)
        for f in fin:
            m, rc, log, dt, h = f.result(); running.discard(m); n = log.count("@@ERR")
            state[m] = dict(sha=h, ok=rc == 0, n=n if rc == 0 else max(n, 1), sec=round(dt), log=log[-60000:] if n or rc else "")
            if rc == 0 and h == sha[m] and not (n and m.endswith('.Port436')): done.add(m)
            print(f"{len(done)}/{len(mods)} rc={rc} err={n} {dt:.0f}s {m}", flush=True)
        if time.time() - last > 480: publish(); refresh(); last = time.time()
publish()
left = [m for m in mods if m not in done]
if not left: s = "done"
elif time.time() >= limit: s = "partial"
else: s = "stuck"
print(s, len(left), left[:10]); open(os.environ["GITHUB_OUTPUT"], "a").write(f"state={s}\n")
