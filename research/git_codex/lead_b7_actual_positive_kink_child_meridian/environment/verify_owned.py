#!/usr/bin/env python3
"""Verify each selected guarded Lean build against the current scope files."""
import datetime
import hashlib
import json
from pathlib import Path
import sys

scope = Path(__file__).resolve().parent.parent
config = scope / "environment/environment.json"
env = json.loads(config.read_text())
attempts = sys.argv[1:]
assert attempts
entries = []


def digest(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


for attempt in attempts:
    path = scope / "build" / (attempt + ".json")
    receipt = json.loads(path.read_text())
    module = receipt["module"]
    src = scope / "source" / (module + ".lean")
    obj = scope / "objects" / (module + ".olean")
    log = Path(receipt["log_path"])
    snapshot = Path(receipt["source_snapshot"])
    started = datetime.datetime.fromisoformat(receipt["started_at"])
    finished = datetime.datetime.fromisoformat(receipt["finished_at"])
    elapsed = (finished - started).total_seconds()
    assert receipt["exit_code"] == 0 and receipt["watchdog_kill"] is None, attempt
    assert 0 < receipt["peak_rss_kb"] <= 8 * 1048576, attempt
    assert 0 < elapsed <= 240, attempt
    assert receipt["command"][0] == env["lean"], attempt
    assert "-DmaxHeartbeats=8000000" in receipt["command"], attempt
    assert str(src) in receipt["command"] and str(obj) in receipt["command"], attempt
    assert digest(src) == digest(snapshot) == receipt["source_sha256"] == receipt["source_sha256_after"]
    assert digest(snapshot) == receipt["source_snapshot_sha256"], attempt
    assert str(config) == receipt["environment"] and digest(config) == receipt["environment_sha256"]
    assert str(obj) == receipt["olean_path"] and digest(obj) == receipt["olean_sha256"], attempt
    assert digest(log) == receipt["log_sha256"], attempt
    assert len(list((scope / "build").glob(module + "-*.json"))) <= 3, attempt
    entries.append(dict(module=module, receipt=str(path), seconds=elapsed,
                        peak_rss_kb=receipt["peak_rss_kb"], source_sha256=digest(src),
                        output_sha256=digest(obj)))
(scope / "environment/owned-bindings.json").write_text(json.dumps(entries, indent=2) + "\n")
for entry in entries:
    print(f'{entry["module"]} {entry["seconds"]:.2f}s {entry["peak_rss_kb"]}KiB')
