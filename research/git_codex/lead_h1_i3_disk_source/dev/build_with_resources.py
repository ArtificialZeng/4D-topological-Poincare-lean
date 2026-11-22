#!/usr/bin/env python3
"""Record macOS peak child RSS around the unchanged official build wrapper."""

import json
from pathlib import Path
import resource
import subprocess
import sys
import time

root = Path(__file__).resolve().parents[1]
module = sys.argv[1]
receipts = root / "build"
pattern = f"{module}-*.json"
previous = set(receipts.glob(pattern))
command = [sys.executable, "environment/build.py", module]
start = time.monotonic()
result = subprocess.run(command, cwd=root)
elapsed = time.monotonic() - start
peak = resource.getrusage(resource.RUSAGE_CHILDREN).ru_maxrss
budget = 8 * 1024**3

official, = set(receipts.glob(pattern)) - previous
record = official.with_name(f"resources-{official.name}")
with record.open("x") as out:
    json.dump({
        "command": command,
        "official_receipt": official.name,
        "exit_code": result.returncode,
        "measurement": "getrusage(RUSAGE_CHILDREN).ru_maxrss, bytes on macOS",
        "maximum_descendant_rss_bytes": peak,
        "rss_budget_bytes": budget,
        "elapsed_seconds": elapsed,
        "within_rss_budget": 0 < peak <= budget,
    }, out, indent=2)
    out.write("\n")
print(f"{record.name}: {peak} B peak descendant RSS, {elapsed:.2f} s")
sys.exit(result.returncode or (0 if 0 < peak <= budget else 1))
