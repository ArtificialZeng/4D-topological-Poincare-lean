import datetime as dt
import json
import os
from pathlib import Path
import signal
import subprocess
import sys
import time

run = Path(sys.argv[1])
watch = {x["lane"]: x for x in json.loads((run / "RUNS.json").read_text())["runs"]}
if len(sys.argv) > 2:
    watch = {sys.argv[2]: watch[sys.argv[2]]}
seen = {}
killed = set()
while watch:
    procs = {}
    for line in subprocess.check_output(["ps", "-axo", "pid=,ppid=,rss=,comm="], text=True).splitlines():
        pid, ppid, rss, name = line.split(maxsplit=3)
        procs[int(pid)] = (int(ppid), int(rss), name)
    now = time.monotonic()
    for lane in list(watch):
        desk = run / lane
        if (desk / "EXIT.json").is_file():
            del watch[lane]
            continue
        process = desk / "PROCESS.json"
        if not process.is_file():
            continue
        root = json.loads(process.read_text())["cli_pid"]
        if root not in procs:
            del watch[lane]
            continue
        for pid, (_, rss, name) in procs.items():
            if not name.endswith("/bin/lean"):
                continue
            cur = pid
            while cur in procs and cur > 1 and cur != root:
                cur = procs[cur][0]
            if cur != root:
                continue
            k = (lane, pid)
            first, peak = seen.get(k, (now, 0))
            if not peak:
                print(json.dumps({"lane": lane, "pid": pid, "rss_kib": rss, "event": "first_sample", "time": dt.datetime.now(dt.timezone.utc).isoformat()}), flush=True)
            if rss > peak:
                print(json.dumps({"lane": lane, "pid": pid, "rss_kib": rss, "event": "peak", "time": dt.datetime.now(dt.timezone.utc).isoformat()}), flush=True)
            seen[k] = (first, max(peak, rss))
            if k not in killed and (rss > 8 * 1048576 or now - first > 240):
                killed.add(k)
                # Only signal this currently observed Lean descendant, not its writer.
                try:
                    os.kill(pid, signal.SIGTERM)
                    print(json.dumps({"lane": lane, "pid": pid, "rss_kib": rss, "event": "host_guard", "reason": "RSS" if rss > 8 * 1048576 else "TIME", "time": dt.datetime.now(dt.timezone.utc).isoformat()}), flush=True)
                except ProcessLookupError:
                    pass
    if watch:
        time.sleep(0.75)
