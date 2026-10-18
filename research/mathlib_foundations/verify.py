#!/usr/bin/env python3
"""Freshly compile every candidate and query every public declaration.

The baseline reuses cached, pinned Mathlib dependencies from environment.json.
--upstream uses the separately pinned research/mathlib_upstream checkout and its
own toolchain/cache. Neither run reuses candidate objects from the author folder.
"""
import argparse
import datetime
import hashlib
import json
import os
from pathlib import Path
import re
import shutil
import subprocess

parser = argparse.ArgumentParser()
parser.add_argument("--upstream", action="store_true")
args = parser.parse_args()
work = Path(__file__).resolve().parent
root = work.parent.parent
modules = ["CompactImmersion", "FiniteRegularFiber", "RelativeSmoothGerm",
           "CompactSelfIntersections", "CompactRegularStability", "CoincidenceStability",
           "CountableImageAvoidance", "CompactTripleAvoidance", "SelfCoincidenceStability",
           "ProperSelfIntersections", "RelativeSelfSeparation",
           "Applications", "GeometryFoundations"]
label = "436" if args.upstream else "435"
evidence = work / ("verification-" + label + "-relative")
objects = evidence / "objects"
if objects.exists():
    shutil.rmtree(objects)
objects.mkdir(parents=True, exist_ok=True)
env = os.environ.copy()
env.pop("LEAN_SYSROOT", None)
if args.upstream:
    mathlib = root / "research/mathlib_upstream"
    toolchain = root / "toolchains/lean-4.36.0-rc1-darwin_aarch64"
    env["PATH"] = str(toolchain / "bin") + os.pathsep + env.get("PATH", "")
    env.pop("LEAN_PATH", None)
    env.pop("LEAN_SYSROOT", None)
    path = subprocess.check_output(
        [str(toolchain / "bin/lake"), "env", "printenv", "LEAN_PATH"],
        cwd=mathlib, env=env, text=True).strip()
    paths = [str((mathlib / p).resolve()) for p in path.split(os.pathsep) if p]
else:
    mathlib = root / "stable435/formal/.lake/packages/mathlib"
    toolchain = root / "toolchains/lean-4.35.0-darwin_aarch64"
    configured = json.loads((work / "environment.json").read_text())
    env.update(configured)
    paths = [p for p in configured["LEAN_PATH"].split(os.pathsep)
             if not Path(p).resolve().is_relative_to(work)]
env["LEAN_PATH"] = os.pathsep.join([str(objects)] + paths)
assert all("/DifferentialGeometry" not in p and "/differential-geometry" not in p
           and "/core_reembedding" not in p for p in paths)
lean = toolchain / "bin/lean"
sources = {m: work / (m + ".lean") for m in modules}
configs = [Path(__file__).resolve(), work / "environment.json",
           work / "lakefile.toml", work / "lean-toolchain",
           mathlib / "lean-toolchain", mathlib / "lake-manifest.json"]
configs += [mathlib / f for f in ["lakefile.toml", "lakefile.lean"]
            if (mathlib / f).is_file()]
frozen_modules = ["CountableImageAvoidance", "CompactTripleAvoidance", "SelfCoincidenceStability",
                  "ProperSelfIntersections", "RelativeSelfSeparation"]
configs += [work / (module + "-freeze.json") for module in frozen_modules]

def source_hashes():
    return {str(p.relative_to(root)): hashlib.sha256(p.read_bytes()).hexdigest()
            for p in sources.values()}

before = source_hashes()
config_before = {str(p.relative_to(root)): hashlib.sha256(p.read_bytes()).hexdigest()
                 for p in configs}
for module in frozen_modules:
    freeze = json.loads((work / (module + "-freeze.json")).read_text())
    assert freeze["status"] == "final_author_pass_frozen", module
    assert freeze["sources"][str(sources[module].relative_to(root))] == before[str(sources[module].relative_to(root))]
queries = []
for module, source in sources.items():
    text = source.read_text()
    assert not re.search(r"\b(sorry|admit|axiom)\b", text), module
    imports = re.findall(r"^(?:public )?import (\S+)", text, re.M)
    assert all(i.startswith("Mathlib.") or i in modules for i in imports), imports
    names = re.findall(r"^\s*theorem ([\w.]+)", text, re.M)
    if module == "Applications":
        names = ["FoundationApplications." + n for n in names]
    queries.extend(names)
assert len(modules) == 13 and len(queries) == 33

runs = []
for module, source in sources.items():
    cmd = [str(lean), "--root=" + str(work), str(source),
           "-o", str(objects / (module + ".olean"))]
    result = subprocess.run(cmd, cwd=work, env=env, capture_output=True, text=True)
    log = result.stdout + result.stderr
    (evidence / (module + ".log")).write_text(log)
    runs.append({"module": module, "exit_code": result.returncode,
                 "diagnostic_bytes": len(log.encode()), "command": cmd})
    print(module, result.returncode, len(log.encode()), flush=True)
    if result.returncode or log:
        print(log, flush=True)
        raise SystemExit("Source compilation was not clean")

audit = evidence / "AxiomAudit.lean"
audit.write_text("import GeometryFoundations\nimport Applications\n" +
                 "\n".join("#print axioms " + name for name in queries) + "\n")
result = subprocess.run([str(lean), "--root=" + str(evidence), str(audit)],
                        cwd=work, env=env, capture_output=True, text=True)
log = result.stdout + result.stderr
(evidence / "axioms.log").write_text(log)
assert result.returncode == 0, log
matches = re.findall(r"depends on axioms:\s*\[([^\]]*)\]", log, re.S)
assert len(matches) == len(queries), log
axioms = {a.strip() for group in matches for a in group.split(",") if a.strip()}
assert axioms <= {"propext", "Classical.choice", "Quot.sound"}, axioms
after = source_hashes()
assert before == after
config_after = {str(p.relative_to(root)): hashlib.sha256(p.read_bytes()).hexdigest()
                for p in configs}
assert config_before == config_after
report = {
    "pass": True,
    "recorded_utc": datetime.datetime.now(datetime.timezone.utc).isoformat(),
    "toolchain": subprocess.check_output([str(lean), "--version"], text=True).strip(),
    "mathlib_commit": subprocess.check_output(
        ["git", "-C", str(mathlib), "rev-parse", "HEAD"], text=True).strip(),
    "mathlib_source_status": subprocess.check_output(
        ["git", "-C", str(mathlib), "status", "--porcelain"], text=True).strip(),
    "scope": "Fresh complete candidate sources and all public declarations; cached Mathlib dependencies reused.",
    "sources": before,
    "source_count": len(modules),
    "core_module_count": len(modules) - 2,
    "core_public_declaration_count": len(queries) - 1,
    "application_public_declaration_count": 1,
    "checked_freeze_manifests": [str((work / (m + "-freeze.json")).relative_to(root))
                                 for m in frozen_modules],
    "source_hashes_unchanged": True,
    "config_hashes_before": config_before,
    "config_hashes_after": config_after,
    "config_hashes_unchanged": True,
    "public_declarations": queries,
    "query_count": len(queries),
    "axioms": sorted(axioms),
    "lean_path": env["LEAN_PATH"],
    "runs": runs,
}
(evidence / "verification.json").write_text(json.dumps(report, indent=2) + "\n")
print("PASS", len(modules), "complete sources;", len(queries), "public queries", flush=True)
