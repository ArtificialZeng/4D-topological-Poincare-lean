#!/usr/bin/env python3
"""Rebuild the local partial project and record the explicitly listed axiom audit.

This script never creates or submits a solution and does not certify that the
original Poincare theorem has been proved. That theorem is still absent.
"""

from __future__ import annotations

import hashlib
import json
import os
from pathlib import Path
import re
import subprocess
import sys


ROOT = Path(__file__).resolve().parents[2]
PROJECT = ROOT / "formal435"
OUTPUT = ROOT / "research/build435"
TOOLCHAIN = ROOT / "toolchains/lean-4.35.0-rc3-darwin_aarch64/bin"
AUDIT = ROOT / "research/AxiomAudit435.lean"
ENV = os.environ.copy()
ENV["PATH"] = str(TOOLCHAIN) + os.pathsep + ENV["PATH"]
ALLOWED = {"propext", "Classical.choice", "Quot.sound"}


def read_command(args: list[str], cwd: Path = PROJECT) -> str:
    return subprocess.check_output(args, cwd=cwd, env=ENV, text=True).strip()


def without_comments(source: str) -> str:
    """Remove nested Lean block comments and line comments for a source scan."""
    result: list[str] = []
    i = depth = 0
    in_string = False
    while i < len(source):
        if depth:
            if source.startswith("/-", i):
                depth += 1
                i += 2
            elif source.startswith("-/", i):
                depth -= 1
                i += 2
            else:
                if source[i] == "\n":
                    result.append("\n")
                i += 1
            continue
        if in_string:
            result.append(source[i])
            if source[i] == "\\" and i + 1 < len(source):
                result.append(source[i + 1])
                i += 2
                continue
            if source[i] == '"':
                in_string = False
            i += 1
            continue
        if source.startswith("/-", i):
            depth = 1
            i += 2
        elif source.startswith("--", i):
            end = source.find("\n", i)
            i = len(source) if end == -1 else end
        else:
            if source[i] == '"':
                in_string = True
            result.append(source[i])
            i += 1
    return "".join(result)


def main() -> int:
    modules = sorted((PROJECT / "Poincare4D").glob("*.lean"))
    imports = set(re.findall(r"^import (Poincare4D\.\w+)$", (PROJECT / "Poincare4D.lean").read_text(), re.M))
    expected_imports = {"Poincare4D." + path.stem for path in modules}
    sources = sorted(PROJECT.glob("*.lean")) + modules + [AUDIT]
    sources += [PROJECT / p for p in ("lakefile.toml", "lake-manifest.json", "lean-toolchain")]
    source_hashes = {
        str(path.relative_to(ROOT)): hashlib.sha256(path.read_bytes()).hexdigest()
        for path in sources
    }
    forbidden = []
    for path in modules + [PROJECT / "Poincare4D.lean"]:
        code = without_comments(path.read_text())
        for match in re.finditer(r"\b(?:sorry|admit|axiom|sorryAx)\b", code):
            forbidden.append({"file": str(path.relative_to(ROOT)), "token": match.group()})
    report = {
        "scope": "all listed local partial-project modules; no complete original theorem claimed",
        "entry_module": "Poincare4D",
        "module_count": len(modules),
        "aggregate_imports_all_local_modules": expected_imports <= imports,
        "sources": source_hashes,
        "source_integrity_scan": {"forbidden_occurrences": forbidden},
        "lean_version": read_command([str(TOOLCHAIN / "lean"), "--version"]),
        "upstream_revision": read_command(["git", "rev-parse", "HEAD"], ROOT / "differential-geometry"),
        "upstream_tracked_changes": read_command(["git", "status", "--porcelain", "--untracked-files=no"], ROOT / "differential-geometry"),
        "mathlib_revision": read_command(["git", "rev-parse", "HEAD"], ROOT / "differential-geometry/.lake/packages/mathlib"),
        "runs": [],
        "comparator_run": False,
        "submitted": False,
        "full_original_theorem_proved": False,
    }
    for name, args in (
        ("main-build", [str(TOOLCHAIN / "lake"), "build"]),
        ("main-axioms", [str(TOOLCHAIN / "lake"), "env", "lean", "-DautoImplicit=false", str(AUDIT)]),
    ):
        completed = subprocess.run(args, cwd=PROJECT, env=ENV, text=True, capture_output=True)
        output = completed.stdout + completed.stderr
        (OUTPUT / (name + ".log")).write_text(output)
        report["runs"].append({"stage": name, "command": args, "cwd": str(PROJECT), "exit_code": completed.returncode})
        print(name + ": " + str(completed.returncode), flush=True)
        if name == "main-axioms":
            blocks = re.findall(r"depends on axioms:\s*\[([^\]]*)\]", output)
            observed = {axiom.strip() for block in blocks for axiom in block.split(",") if axiom.strip()}
            report["axiom_check_count"] = len(re.findall(
                r"^'[^']+' (?:depends on axioms:|does not depend on any axioms)", output, re.M))
            report["axioms_observed"] = sorted(observed)
            report["nonstandard_axioms"] = sorted(observed - ALLOWED)
            report["requested_axiom_check_count"] = len(re.findall(r"^#print axioms ", AUDIT.read_text(), re.M))
        (OUTPUT / "main-verification.json").write_text(json.dumps(report, indent=2) + "\n")
        if completed.returncode:
            print(output)
            return completed.returncode
    unchanged = all(hashlib.sha256(path.read_bytes()).hexdigest() == source_hashes[str(path.relative_to(ROOT))] for path in sources)
    report["source_hashes_unchanged_during_verification"] = unchanged
    ok = unchanged and report["aggregate_imports_all_local_modules"] and not forbidden and not report["nonstandard_axioms"] and report["axiom_check_count"] == report["requested_axiom_check_count"]
    report["verification_passed"] = ok
    (OUTPUT / "main-verification.json").write_text(json.dumps(report, indent=2) + "\n")
    print(json.dumps({"module_count": len(modules), "axiom_check_count": report["axiom_check_count"], "verification_passed": ok}))
    return 0 if ok else 1


if __name__ == "__main__":
    sys.exit(main())
