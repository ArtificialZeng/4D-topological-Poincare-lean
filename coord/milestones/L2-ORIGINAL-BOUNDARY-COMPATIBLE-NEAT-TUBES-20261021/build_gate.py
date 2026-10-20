#!/usr/bin/env python3
"""Run the new integration-side audit only; never rebuild frozen mathematics."""
import datetime
import hashlib
import json
import os
from pathlib import Path
import subprocess
import time


def sha(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


def now():
    return datetime.datetime.now(datetime.timezone.utc).isoformat()


scope = Path(__file__).resolve().parent
environment_path = scope / "environment.json"
configuration = json.loads(environment_path.read_text())
source = scope / "Gate.lean"
objects = scope / "objects"
objects.mkdir(exist_ok=True)
output = objects / "Gate.olean"
log = scope / "Gate-001.log"
receipt = scope / "Gate-001.json"
if log.exists() or receipt.exists():
    raise SystemExit("Gate-001 already has run evidence; preserve it rather than overwrite")
command = [configuration["lean"], "--root=" + str(scope), str(source), "-o", str(output)]
process_environment = os.environ.copy()
process_environment["LEAN_PATH"] = configuration["LEAN_PATH"]
source_before = sha(source)
started = now()
t0 = time.monotonic()
with log.open("wb") as stream:
    process = subprocess.run(command, cwd=scope, env=process_environment,
                             stdout=stream, stderr=subprocess.STDOUT, check=False)
record = {
    "module": "Gate",
    "scope": "L2-ORIGINAL-BOUNDARY-COMPATIBLE-NEAT-TUBES-20261021",
    "purpose": "New integration-side kernel/axiom gate, frozen mathematical objects reused",
    "final_mathematics_commit": "eecb4c7f62186395784a9928c5733fc6d00b9f71",
    "independent_semantic_review_source": '/Users/zeng/Lean4D-worktrees/codex/research/git_codex/actual_boundary_halfspace_milestone_peer/REPORT.md',
    "independent_semantic_review_source_sha256": 'c911eb62acd2457489d99ad13c5da0ef0dd72e5ba6361991348c04fda5d92a89',
    "command": command,
    "cwd": str(scope),
    "started_at": started,
    "finished_at": now(),
    "seconds": time.monotonic() - t0,
    "exit_code": process.returncode,
    "source_path": str(source),
    "source_sha256": source_before,
    "source_sha256_after": sha(source),
    "source_stable": source_before == sha(source),
    "environment": str(environment_path),
    "environment_sha256": sha(environment_path),
    "log_path": str(log),
    "log_sha256": sha(log),
    "olean_path": str(output),
    "olean_sha256": sha(output) if output.exists() else None,
    "expected_owned_module_count": 9,
    "expected_owned_declaration_count": 104,
    "mathematical_sources_recompiled": [],
    "formal_acceptance": "not decided by this build script",
    "original_theorem_proved": False,
    "human_expert_semantics_confirmed": False,
}
receipt.write_text(json.dumps(record, indent=2) + "\n")
print(json.dumps(record, indent=2))
raise SystemExit(process.returncode)
