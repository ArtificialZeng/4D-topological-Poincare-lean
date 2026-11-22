from pathlib import Path
import datetime as dt
import json
import subprocess

p = Path(__file__).resolve().parent
integration = p.parent.parent.parent

def read_json(path):
    try:
        return json.loads(path.read_text())
    except (FileNotFoundError, json.JSONDecodeError):
        return None

def stamp(t):
    return dt.datetime.fromtimestamp(t, dt.timezone.utc).isoformat()

def pid_live(pid):
    return bool(pid and subprocess.run(["ps", "-p", str(pid), "-o", "pid="],
        capture_output=True, text=True).stdout.strip())

observed = []
for run in sorted(p.glob("2026*Z")):
    data = read_json(run / "RUNS.json")
    if not data:
        continue
    start = dt.datetime.strptime(run.name, "%Y%m%dT%H%M%SZ").replace(tzinfo=dt.timezone.utc).timestamp()
    for lane in data["runs"]:
        sc = Path(lane["scope"])
        rr = run / lane["lane"]
        ev = []
        events = rr / "events.jsonl"
        for line in events.read_text(errors="replace").splitlines() if events.is_file() else []:
            try:
                ev.append(json.loads(line))
            except json.JSONDecodeError:
                pass
        result = read_json(rr / "EXIT.json")
        finish = dt.datetime.fromisoformat(result["finished_at"]).timestamp() if result else float("inf")
        finder = lambda pattern: sorted((x for x in sc.glob(pattern)
            if start <= x.stat().st_mtime <= finish), key=lambda x: x.stat().st_mtime)
        def scoped_record(explicit, names):
            accepted = [explicit] if explicit else names
            matches = [record for name in accepted for record in sorted(sc.glob(name))
                       if record.is_file()]
            return next((record for record in matches
                if start <= record.stat().st_mtime <= finish), None)
        a = scoped_record(lane.get("ack_file"), ("ACK-20261118.md", "ACK.md", "ACK-*.md"))
        handoff = scoped_record(lane.get("report_file"),
            ("REPORT-20261118.md", "REPORT-20261118-FINALIZE.md", "HANDOFF.md",
             "REPORT.md", "REPORT-*.md"))
        edited = finder("source/*.lean")
        probes = finder("dev/probe/runs/*/log.txt")
        compiled = []
        for f in finder("build/*.json"):
            r = read_json(f)
            if not r or not r.get("source_sha256") or "exit_code" not in r:
                continue
            if not r.get("module") and r.get("mode") != "official":
                continue
            compiled.append({"file": str(f), "exit_code": r["exit_code"],
                "started_at": r.get("started_at"),
                "watchdog_kill": r.get("watchdog_kill", r.get("guard"))})
        process = read_json(rr / "PROCESS.json") or {}
        observed.append({**lane, **process,
            "worktree_head_at_observation":subprocess.check_output(
                ["git", "-C", lane["worktree"], "rev-parse", "HEAD"], text=True).strip(),
            "actual_thread": next((e.get("thread_id") for e in ev if e.get("type")=="thread.started"), None),
            "event_count":len(ev),
            "live_at_observation":result is None and pid_live(process.get("cli_pid")),
            "ack": {"file": str(a), "mtime": stamp(a.stat().st_mtime)} if a else None,
            "first_source": {"file": str(edited[0]), "mtime":stamp(edited[0].stat().st_mtime)} if edited else None,
            "latest_source": str(edited[-1]) if edited else None,
            "latest_probe": str(probes[-1]) if probes else None,
            "official_receipts": compiled,
            "result": result,
            "handoff_report": str(handoff) if handoff else None})
payload = {"last_checked_at": stamp(dt.datetime.now(dt.timezone.utc).timestamp()),
    "integration_head_at_observation": subprocess.check_output(
        ["git","-C",str(integration),"rev-parse","HEAD"], text=True).strip(),
    "github_main":"2707bd74843d82bdcbf3cfa8119ba31203ee1314",
    "github_latest_integration_snapshot":"cec10bbbef59cd9fa7ca58a08f784e9bc411cdef",
    "original_theorem_complete":False,"observations":observed}
target = p / "OBSERVATION.json"
tmp = target.with_suffix(".tmp")
tmp.write_text(json.dumps(payload, indent=2)+"\n")
tmp.replace(target)
for w in observed:
    print(w["lane"], "LIVE" if w["live_at_observation"] else w["result"], "ACK", bool(w["ack"]),
          "official", len(w["official_receipts"]), "report", bool(w["handoff_report"]))
