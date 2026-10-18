#!/usr/bin/env python3
"""Freshly compile the three corner-compatible smoothing and perturbation consumers.

Previously verified geometry and Mathlib objects are reused as prerequisites.
This verifies all complete new sources and every public declaration, not a
fresh rebuild of the entire transitive geometry library.
"""
import hashlib
import json
import os
from pathlib import Path
import re
import subprocess

work = Path(__file__).resolve().parent
root = work.parent.parent
evidence = work / "corner-compatible-separated-evidence"
objects = evidence / "objects"
objects.mkdir(parents=True, exist_ok=True)
modules = ["CorneredSmoothFilling", "CorneredCutoffPerturbation", "CorneredSelfSeparation"]
sources = [work / (m + ".lean") for m in modules]
direct = [work / (m + ".lean") for m in ["DoubleCutoffPerturbation", "ContinuousWhitneyFilling", "RelativeWhitneyFilling"]] + [
    root / "research/mathlib_foundations" / (m + ".lean")
    for m in ["RelativeSmoothGerm", "CompactImmersion", "RelativeSelfSeparation"]]


def hashes():
    return {str(p.relative_to(root)): hashlib.sha256(p.read_bytes()).hexdigest()
            for p in sources + direct}


before = hashes()
env = os.environ.copy()
env.update(json.loads((work / "mixed-triple-environment.json").read_text()))
env["LEAN_PATH"] = os.pathsep.join([str(objects), str(root / "research/mathlib_foundations/relative-self-separation-435/objects"), str(root / "research/mathlib_foundations/verification-435-proper/objects"), env["LEAN_PATH"]])
lean = root / "toolchains/lean-4.35.0-darwin_aarch64/bin/lean"
runs, queries = [], []
for module, source in zip(modules, sources):
    body = source.read_text()
    assert not re.search(r"\b(sorry|admit|axiom)\b", body)
    queries += ["Poincare4D.CoreReembedding." + module + "." + name
                for name in re.findall(r"^(?:theorem|def) (\w+)", body, re.M)]
    output = objects / (module + ".olean")
    output.unlink(missing_ok=True)
    cmd = [str(lean), "--root=" + str(work), str(source), "-o", str(output)]
    p = subprocess.run(cmd, env=env, cwd=work, capture_output=True, text=True)
    log = p.stdout + p.stderr
    (evidence / (module + ".log")).write_text(log)
    runs.append({"module": module, "command": cmd, "exit_code": p.returncode,
                 "diagnostic_bytes": len(log.encode())})
    print(module, p.returncode, len(log.encode()), flush=True)
    assert p.returncode == 0 and not log, log
audit = evidence / "Audit.lean"
audit.write_text("import CorneredSmoothFilling\nimport CorneredCutoffPerturbation\nimport CorneredSelfSeparation\n" +
                 "\n".join("#print axioms " + q for q in queries) + "\n")
p = subprocess.run([str(lean), "--root=" + str(evidence), str(audit)],
                   env=env, cwd=work, capture_output=True, text=True)
log = p.stdout + p.stderr
(evidence / "axioms.log").write_text(log)
assert p.returncode == 0, log
matches = re.findall(r"depends on axioms:\s*\[([^\]]*)\]", log, re.S)
no_axioms = re.findall(r"does not depend on any axioms", log)
assert len(matches) + len(no_axioms) == len(queries), log
axioms = {a.strip() for group in matches for a in group.split(",") if a.strip()}
assert axioms <= {"propext", "Classical.choice", "Quot.sound"}, axioms
assert hashes() == before
report = {
    "pass": True, "sources_and_direct_prerequisite_hashes": before,
    "fresh_modules": modules, "public_query_count": len(queries),
    "queries": queries, "axioms": sorted(axioms), "runs": runs,
    "toolchain": subprocess.check_output([str(lean), "--version"], text=True).strip(),
    "lean_path": env["LEAN_PATH"], "source_hashes_unchanged": True,
    "scope": "Three complete new sources and every public declaration. Existing prerequisite objects reused; no full transitive geometry rebuild.",
    "full_original_theorem_proved": False,
    "original_boundary_germ_constructed": False,
    "protected_mixed_triple_condition_derived_from_original_boundary": False,
}
(evidence / "verification.json").write_text(json.dumps(report, indent=2) + "\n")
print("PASS", len(sources), "complete sources;", len(queries), "public queries", flush=True)
