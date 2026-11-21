#!/usr/bin/env python3
"""Check original-scope receipts and emit official wall-clock timings."""
import csv
from datetime import datetime
import hashlib
import json
from pathlib import Path
import re
import sys

def sha(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()

environment = sha(Path("environment/environment.json"))
names = re.findall(r"^import (\S+)", Path("dev/probe/I3CAllScopeInitial.lean").read_text(), re.M)
valid = {}
missing = []
for module in names:
    source = Path("source", module + ".lean")
    obj = Path("objects", module + ".olean")
    candidates = sorted(Path("build").glob(module + "-*.json"), reverse=True)
    for receipt in candidates:
        r = json.loads(receipt.read_text())
        if (r["exit_code"] == 0 and r["environment_sha256"] == environment
                and r["source_sha256"] == r["source_sha256_after"] == sha(source)
                and obj.exists() and r["olean_sha256"] == sha(obj)):
            valid[module] = receipt, r
            break
    else:
        missing.append(module)

violations = []
for module, (_, r) in valid.items():
    imports = re.findall(r"^\s*(?:public\s+)?import\s+(\S+)", Path("source", module + ".lean").read_text(), re.M)
    if module == "I3CAudit4":
        imports = [n for n in names if n != module]
    for dep in imports:
        if dep in valid and r["started_at"] < valid[dep][1]["finished_at"]:
            violations.append(f"{module} started before {dep} completed")

output = Path("environment/r16-run5-official-seconds.csv")
with output.open("w") as f:
    w = csv.writer(f)
    w.writerow(["module", "official_seconds", "peak_rss_kb", "started_at", "finished_at", "environment_sha256", "receipt"])
    for module, (receipt, r) in sorted(valid.items(), key=lambda item: item[1][1]["started_at"]):
        seconds = (datetime.fromisoformat(r["finished_at"]) - datetime.fromisoformat(r["started_at"])).total_seconds()
        w.writerow([module, f"{seconds:.3f}", r["peak_rss_kb"], r["started_at"], r["finished_at"], environment, receipt])
print(f"Environment {environment}: {len(valid)}/{len(names)} exact official receipts")
if missing:
    print("Pending:", ", ".join(missing[:8]), f"({len(missing)} total)")
if violations:
    print("Dependency-order mismatches:", "; ".join(violations[:8]))
sys.exit(bool(missing or violations))
