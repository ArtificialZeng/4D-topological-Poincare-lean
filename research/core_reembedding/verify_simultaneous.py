#!/usr/bin/env python3
"""Compile the simultaneous-position consumer using final Mathlib foundations.

Only the two listed geometric sources are freshly compiled. The other geometric
prerequisites use existing cache objects; this is not a full recursive rebuild.
"""
import hashlib
import json
import os
from pathlib import Path
import re
import subprocess

work = Path(__file__).resolve().parent
root = work.parent.parent
base = root / "research/mathlib_foundations"
evidence = work / "simultaneous-evidence"
objects = evidence / "objects"
objects.mkdir(parents=True, exist_ok=True)
foundation = json.loads((base / "verification-435-stability/verification.json").read_text())
assert foundation["pass"]
modules = ["ReusableFiniteWhitneySelfPosition", "SimultaneousWhitneyPosition"]
sources = [work / (m + ".lean") for m in modules]
tracked = sources + [root / p for p in foundation["sources"]]


def hashes():
    return {str(p.relative_to(root)): hashlib.sha256(p.read_bytes()).hexdigest()
            for p in tracked}


before = hashes()
assert all(before[p] == h for p, h in foundation["sources"].items())
env = os.environ.copy()
env.update(json.loads((work / "reusable-foundations-environment.json").read_text()))
paths = [p for p in env["LEAN_PATH"].split(os.pathsep) if Path(p) != base]
env["LEAN_PATH"] = os.pathsep.join([str(objects),
    str(base / "verification-435-stability/objects")] + paths)
lean = root / "toolchains/lean-4.35.0-darwin_aarch64/bin/lean"
runs = []
queries = []
for module, source in zip(modules, sources):
    text = source.read_text()
    assert not re.search(r"\b(sorry|admit|axiom)\b", text)
    queries += ["Poincare4D.CoreReembedding." + module + "." + name
                for name in re.findall(r"^theorem (\w+)", text, re.M)]
    cmd = [str(lean), "--root=" + str(work), str(source),
           "-o", str(objects / (module + ".olean"))]
    result = subprocess.run(cmd, env=env, cwd=work, capture_output=True, text=True)
    log = result.stdout + result.stderr
    (evidence / (module + ".log")).write_text(log)
    runs.append({"module": module, "command": cmd, "exit_code": result.returncode,
                 "diagnostic_bytes": len(log.encode())})
    print(module, result.returncode, len(log.encode()), flush=True)
    assert not result.returncode and not log, log
audit = evidence / "Audit.lean"
audit.write_text("import SimultaneousWhitneyPosition\n" +
                 "\n".join("#print axioms " + q for q in queries) + "\n")
result = subprocess.run([str(lean), "--root=" + str(evidence), str(audit)],
                        env=env, cwd=work, capture_output=True, text=True)
log = result.stdout + result.stderr
(evidence / "axioms.log").write_text(log)
assert result.returncode == 0, log
matches = re.findall(r"depends on axioms:\s*\[([^\]]*)\]", log, re.S)
assert len(matches) == len(queries), log
axioms = {a.strip() for group in matches for a in group.split(",")}
assert axioms <= {"propext", "Classical.choice", "Quot.sound"}, axioms
assert hashes() == before
report = {"pass": True, "sources": before, "new_source": modules[1],
          "new_public_query_count": len(queries) - 1, "query_count": len(queries),
          "queries": queries, "axioms": sorted(axioms), "runs": runs,
          "source_hashes_unchanged": True,
          "toolchain": subprocess.check_output([str(lean), "--version"], text=True).strip(),
          "lean_path": env["LEAN_PATH"],
          "scope": "Two complete consumer sources freshly compiled using final verified Mathlib foundations. Other cached geometry prerequisites reused; no full recursive geometry audit.",
          "foundation_verification": "research/mathlib_foundations/verification-435-stability/verification.json"}
(evidence / "verification.json").write_text(json.dumps(report, indent=2) + "\n")
print("PASS", len(sources), "complete sources;", len(queries), "public queries", flush=True)
