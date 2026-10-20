#!/usr/bin/env python3
"""DS-090 reproducible official-Lean-4.35.0 compile and all-owned audit receipts.

The environment is the copied official compiler/LEAN_PATH from the accepted
smooth-buffer-transport bank with only this scope's objects prepended.  This
script compiles the actual source and the all-owned/private/generated Audit into
this scope's objects directory, then writes exact command/exit/time/log-hash
receipts under build/ and logs/.  Read-only dependency caches are never written.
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
    ("ActualFiniteForbiddenCriticalValues",
     ["ActualFiniteForbiddenCriticalValues.lean"],
     "objects/ActualFiniteForbiddenCriticalValues.olean"),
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
        "task": "DS-090-finite-critical-forbidden-values",
        "run": name,
        "command": cmd,
        "cwd": str(S),
        "exit_code": pr.returncode,
        "started_at": started,
        "finished_at": finished,
        "log_path": str(log),
        "log_sha256": sha(log),
        "source_sha256": {s: sha(S / s) for s in sources},
        "olean_path": str(S / out),
        "olean_sha256": sha(S / out) if (S / out).is_file() else None,
        "lean_version": subprocess.check_output(
            [lean, "--version"], text=True, env=env).strip(),
        "diagnostics": text,
    }
    if name == "Audit" and (S / "objects/ActualFiniteForbiddenCriticalValues.olean").is_file():
        rec["imported_olean_sha256"] = {
            "ActualFiniteForbiddenCriticalValues":
                sha(S / "objects/ActualFiniteForbiddenCriticalValues.olean")}
    (S / "build" / f"{name}.json").write_text(
        json.dumps(rec, indent=2, ensure_ascii=False) + "\n")
    results.append(rec)
    if pr.returncode != 0 or "declaration uses 'sorry'" in text or "sorryAx" in text:
        print(f"{name} FAILED rc={pr.returncode}\n{text}")
        sys.exit(1)


def strip_comments(text):
    text = re.sub(r"/-.*?-/", "", text, flags=re.S)
    return re.sub(r"--[^\n]*", "", text)


for src in ("ActualFiniteForbiddenCriticalValues.lean", "Audit.lean"):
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
ALLOWED = {"propext", "Classical.choice", "Quot.sound"}
owned_axiom_sets = {}
for line in decls:
    m = re.search(r"\[([^\]]*)\]\s*$", line.rstrip())
    if not m:
        print("missing axiom list in audit line: " + line)
        sys.exit(1)
    axs = [x.strip() for x in m.group(1).split(",") if x.strip()]
    extra = [x for x in axs if x not in ALLOWED]
    if extra:
        print("unexpected axiom set in audit line: " + line)
        sys.exit(1)
    owned_axiom_sets[line.split("\t")[2]] = axs
expected = ("Poincare4D.ActualFiniteForbiddenCriticalValues."
            "exists_actual_finset_critical_value_separation_avoiding_with_support")
target_decls = [line for line in decls if line.split("\t")[2] == expected]
if not target_decls:
    print("required separation-with-support theorem missing from owned audit")
    sys.exit(1)
if set(owned_axiom_sets.get(expected, [])) != ALLOWED:
    print("required theorem does not have exactly the allowed axiom set")
    sys.exit(1)

def resolve_module(name):
    for d in cfg["LEAN_PATH"].split(":"):
        cand = Path(d) / f"{name}.olean"
        if cand.is_file():
            return cand
    return None


PROOF_MODULES = ("ActualFiniteCriticalValueSeparation",
                 "ActualSingleCriticalValueSeparation",
                 "ActualNativeCriticalValueShift", "FiniteShiftAvoidance")
dep_olean = {}
for m in PROOF_MODULES:
    p = resolve_module(m)
    if p is None:
        print(f"missing predecessor olean: {m}")
        sys.exit(1)
    dep_olean[m] = {"path": str(p), "sha256": sha(p)}

C = Path("/Users/zeng/Lean4D-worktrees/codex/research/git_codex")
PROOF_SOURCES = {
    "ActualSingleCriticalValueSeparation.lean":
        C / "actual_finite_critical_value_separation/ActualSingleCriticalValueSeparation.lean",
    "ActualFiniteCriticalValueSeparation.lean":
        C / "actual_finite_critical_value_separation/ActualFiniteCriticalValueSeparation.lean",
    "ActualNativeCriticalValueShift.lean":
        C / "actual_native_critical_value_shift/ActualNativeCriticalValueShift.lean",
    "FiniteShiftAvoidance.lean":
        C / "actual_finite_critical_value_separation/FiniteShiftAvoidance.lean",
}
dep_source = {}
for name, path in PROOF_SOURCES.items():
    if not path.is_file():
        print(f"missing predecessor source: {path}")
        sys.exit(1)
    dep_source[name] = {"path": str(path), "sha256": sha(path)}

summary = {
    "status": "AUTHOR_KERNEL_PASS_PENDING_PEER",
    "task": "DS-090-finite-critical-forbidden-values",
    "owned_declarations_audited": len(decls),
    "owned_declarations": [line.split("\t")[2] for line in decls],
    "owned_axiom_sets": owned_axiom_sets,
    "allowed_axioms": ["propext", "Classical.choice", "Quot.sound"],
    "rejected": ["owned axiom", "unsafe", "partial", "implementedBy"],
    "audit_ok": True,
    "no_sorry": True,
    "source_hashes": {
        src: sha(S / src) for src in
        ("ActualFiniteForbiddenCriticalValues.lean", "Audit.lean")
    },
    "predecessor_olean_sha256": dep_olean,
    "predecessor_source_sha256": dep_source,
    "runs": [{k: r[k] for k in
              ("run", "command", "cwd", "exit_code", "started_at",
               "finished_at", "log_path", "log_sha256",
               "olean_path", "olean_sha256", "imported_olean_sha256")
              if k in r} for r in results],
}
(S / "build" / "SUMMARY.json").write_text(
    json.dumps(summary, indent=2, ensure_ascii=False) + "\n")
print(json.dumps({
    "status": summary["status"],
    "owned_declarations": len(decls),
    "main_log_sha256": results[0]["log_sha256"],
    "audit_log_sha256": results[1]["log_sha256"],
}, indent=2))
