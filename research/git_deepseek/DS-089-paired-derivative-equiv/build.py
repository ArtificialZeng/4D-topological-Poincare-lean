#!/usr/bin/env python3
"""DS-089 reproducible compile and all-owned axiom-audit receipts.

Reads the copied official Lean 4.35.0 environment, compiles the actual source
and the all-owned/private/generated audit into this scope's objects directory,
and writes exact command/exit/time/log-hash receipts under build/ and logs/.
Read-only dependency caches are never written.
"""
import datetime
import hashlib
import json
import os
import re
import subprocess
import sys
from pathlib import Path

S = Path(__file__).resolve().parent
cfg = json.loads((S / "environment.json").read_text())
lean = cfg["tool"]
env = os.environ.copy()
env.pop("LEAN_SYSROOT", None)
env.pop("LEAN_SRC_PATH", None)
env["LEAN_PATH"] = cfg["LEAN_PATH"]


def sha(path):
    return hashlib.sha256(Path(path).read_bytes()).hexdigest()


def utc():
    return datetime.datetime.now(datetime.timezone.utc).isoformat()


for d in ("objects", "logs", "build"):
    (S / d).mkdir(exist_ok=True)

runs = [
    ("PairedDerivativeEquiv", ["PairedDerivativeEquiv.lean"],
     "objects/PairedDerivativeEquiv.olean"),
    ("Audit", ["Audit.lean"], "objects/Audit.olean"),
]
results = []
for name, sources, out in runs:
    cmd = [lean, "-DautoImplicit=false", "-DmaxHeartbeats=8000000",
           f"--root={S}", *[str(S / s) for s in sources], "-o", str(S / out)]
    log = S / "logs" / f"{name}.txt"
    started = utc()
    pr = subprocess.run(cmd, cwd=S, env=env, text=True, capture_output=True)
    finished = utc()
    text = pr.stdout + pr.stderr
    log.write_text(text)
    rec = {
        "task": "DS-089-paired-derivative-equiv",
        "run": name,
        "command": cmd,
        "cwd": str(S),
        "exit_code": pr.returncode,
        "started_at": started,
        "finished_at": finished,
        "log_path": str(log),
        "log_sha256": sha(log),
        "source_sha256": {s: sha(S / s) for s in sources},
        "lean_version": subprocess.check_output(
            [lean, "--version"], text=True, env=env).strip(),
        "diagnostics": text,
    }
    (S / "build" / f"{name}.json").write_text(
        json.dumps(rec, indent=2, ensure_ascii=False) + "\n")
    results.append(rec)
    if pr.returncode != 0 or "declaration uses 'sorry'" in text or "sorryAx" in text:
        print(f"{name} FAILED rc={pr.returncode}\n{text}")
        sys.exit(1)


def strip_comments(text):
    text = re.sub(r"/-.*?-/", "", text, flags=re.S)
    return re.sub(r"--[^\n]*", "", text)


for src in ("PairedDerivativeEquiv.lean", "Audit.lean"):
    body = strip_comments((S / src).read_text())
    for tok in ("sorry", "admit", "axiom", "unsafe", "partial", "implemented_by"):
        if re.search(r"\b" + tok + r"\b", body):
            print(f"forbidden token {tok!r} in {src}")
            sys.exit(1)

audit_log = (S / "logs" / "Audit.txt").read_text()
decls = [line for line in audit_log.splitlines() if line.startswith("DECL\t")]
if not decls or "AUDIT_OK" not in audit_log:
    print("all-owned audit did not report owned declarations")
    sys.exit(1)
for line in decls:
    if not line.rstrip().endswith("[propext, Classical.choice, Quot.sound]"):
        print("unexpected axiom set in audit line: " + line)
        sys.exit(1)

summary = {
    "status": "AUTHOR_KERNEL_PASS_PENDING_PEER",
    "task": "DS-089-paired-derivative-equiv",
    "owned_declarations_audited": len(decls),
    "owned_declarations": [line.split("\t")[2] for line in decls],
    "allowed_axioms": ["propext", "Classical.choice", "Quot.sound"],
    "rejected": ["owned axiom", "unsafe", "partial", "implementedBy"],
    "audit_ok": True,
    "no_sorry": True,
    "source_hashes": {
        src: sha(S / src) for src in
        ("PairedDerivativeEquiv.lean", "Audit.lean")
    },
    "runs": [{k: r[k] for k in
              ("run", "command", "cwd", "exit_code", "started_at",
               "finished_at", "log_path", "log_sha256")} for r in results],
}
(S / "build" / "SUMMARY.json").write_text(
    json.dumps(summary, indent=2, ensure_ascii=False) + "\n")
print(json.dumps({
    "status": summary["status"],
    "owned_declarations": len(decls),
    "main_log_sha256": results[0]["log_sha256"],
    "audit_log_sha256": results[1]["log_sha256"],
}, indent=2))
