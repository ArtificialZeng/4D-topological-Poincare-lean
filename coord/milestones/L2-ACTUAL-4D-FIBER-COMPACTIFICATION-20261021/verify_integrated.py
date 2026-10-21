#!/usr/bin/env python3
"""Compile the four newly integrated sources, reusing pinned dependency objects.

This is a scoped integration check, not a clean repository build or a proof
of full four-dimensional design recognition or Casson standardness. Author all-owned gates and the
independent semantic review are separately retained with source provenance.
"""
import datetime
import hashlib
import json
import os
from pathlib import Path
import re
import shutil
import subprocess
import time

HERE = Path(__file__).resolve().parent
REPO = HERE.parents[2]
WORKTREES = REPO.parent
CODEX = WORKTREES / "codex/research/git_codex"
CLAUDE = WORKTREES / "claude/research/git_claude"
CONFIG = json.loads((CODEX / "target_window_signed_quadrant_pasting/environment/environment.json").read_text())
OUT = HERE / "verification"
OBJECTS = OUT / "objects"
OUT.mkdir(exist_ok=True)
OBJECTS.mkdir(exist_ok=True)
assert not (OUT / "result.json").exists(), "Preserve the previous verification; use a new attempt directory."
assert (CLAUDE / "multichild_framed/mathlib-objects/Mathlib").is_dir()
paths = [
    str(OBJECTS),
    str(HERE.parent / "L2-ACTUAL-4D-BOUNDARY-QUOTIENT-20261021/verification/objects"),
    str(CLAUDE / "residual_quotient/objects"),
    str(CLAUDE / "design_complement/objects"),
    str(CLAUDE / "depth_design/objects"),
    str(CLAUDE / "multichild_framed/objects"),
    str(CLAUDE / "multichild_framed/mathlib-objects"),
    CONFIG["LEAN_PATH"],
]
env = dict(os.environ)
env["LEAN_PATH"] = ":".join(paths)
for key in ["LEAN_SYSROOT", "LEAN_SRC_PATH"]:
    env.pop(key, None)
lean = CONFIG["lean"]
version = subprocess.check_output([lean, "--version"], text=True).strip()
assert "4.35.0" in version and "rc" not in version
modules = [
    REPO / "research/git_deepseek/DS-167-nested-quotient-exterior/source/NestedQuotientExterior.lean",
    REPO / "research/git_claude/actual_4d_fiber_compactification/FiberBoundaryTrace.lean",
    REPO / "research/git_claude/actual_4d_fiber_compactification/FiberContraction.lean",
    REPO / "research/git_claude/actual_4d_fiber_compactification/BlockInterior.lean",
]
digest = lambda p: hashlib.sha256(p.read_bytes()).hexdigest()
result = {
    "started_at": datetime.datetime.now(datetime.timezone.utc).isoformat(),
    "official_lean_version": version,
    "LEAN_PATH": env["LEAN_PATH"],
    "source_import_manifest": str(HERE / "source-imports.json"),
    "new_mathematical_modules_freshly_compiled": 4,
    "dependency_objects_reused": True,
    "whole_repository_clean_build": False,
    "original_theorem_complete": False,
    "compiles": [],
}
terminals = [
    "val_image_branchFiber", "preimage_boundaryImage", "openPieceHomeomorph",
    "quotientFiber_classification", "quotientFiber_inclusion_nullhomotopic",
    "blockInteriorHomeomorph", "blockInteriorHomeomorph_block",
]
probe = OUT / "IntegratedFiberTerminals.lean"
to_compile = modules + [probe]
prior_attempt = OUT / "attempt.json"
if prior_attempt.exists():
    prior = json.loads(prior_attempt.read_text())
    previous_math = prior["compiles"][:4]
    assert len(previous_math) == 4
    for source, record in zip(modules, previous_math):
        assert record["source"] == str(source) and record["exit_code"] == 0
        assert record["source_sha256"] == digest(source) == record["source_sha256_after"]
        assert record["log_sha256"] == digest(Path(record["log"]))
        assert (OBJECTS / (source.stem + ".olean")).is_file()
    assert prior["LEAN_PATH"] == result["LEAN_PATH"]
    # Preserve the failed display-option probe and all successful mathematics.
    # Only the concrete probe fault is repaired; the four sources are not rerun.
    for path in [prior_attempt, probe, OUT / "IntegratedFiberTerminals.log"]:
        backup = path.with_name(path.stem + "-attempt1" + path.suffix)
        assert not backup.exists()
        shutil.copyfile(path, backup)
    result["compiles"] = previous_math
    result["preserved_initial_probe_failure"] = str(OUT / "attempt-attempt1.json")
    result["previous_math_compile_started_at"] = prior["started_at"]
    result["math_sources_rerun_for_probe_repair"] = False
    to_compile = [probe]
probe.write_text("import FiberContraction\nimport BlockInterior\n" + "".join(
    "#check @Poincare4D.ActualFiberCompactification." + name + "\n"
    "#print axioms Poincare4D.ActualFiberCompactification." + name + "\n"
    for name in terminals
))
for source in to_compile:
    before = digest(source)
    command = [lean, "-DautoImplicit=false", "-DmaxHeartbeats=8000000",
               "--root=" + str(source.parent), str(source),
               "-o", str(OBJECTS / (source.stem + ".olean"))]
    start = time.monotonic()
    completed = subprocess.run(command, cwd=REPO, env=env, text=True,
                               stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
    log = OUT / (source.stem + ".log")
    log.write_text(completed.stdout)
    record = {"source": str(source), "source_sha256": before,
              "source_sha256_after": digest(source), "command": command,
              "cwd": str(REPO), "exit_code": completed.returncode,
              "elapsed_seconds": time.monotonic() - start,
              "log": str(log), "log_sha256": digest(log)}
    result["compiles"].append(record)
    (OUT / "attempt.json").write_text(json.dumps(result, indent=2) + "\n")
    print(source.stem + " exit=" + str(completed.returncode), flush=True)
    assert record["source_sha256"] == record["source_sha256_after"]
    if completed.returncode:
        raise SystemExit(completed.returncode)
    if source == probe:
        assert "sorryAx" not in completed.stdout
        axioms = re.findall(r"depends on axioms:\s*\[(.*?)\]", completed.stdout, re.S)
        assert len(axioms) == len(terminals)
        assert all(set(a.strip() for a in row.split(",")) <=
                   {"propext", "Classical.choice", "Quot.sound"} for row in axioms)
        result["printed_terminal_axioms"] = completed.stdout
result["finished_at"] = datetime.datetime.now(datetime.timezone.utc).isoformat()
result["status"] = "PASS_SCOPED_INTEGRATED_FOUR_SOURCES_AND_TERMINAL_TYPES_AXIOMS"
(OUT / "result.json").write_text(json.dumps(result, indent=2) + "\n")
print(result["status"])
