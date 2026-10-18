#!/usr/bin/env python3
"""Fresh compilation of the frozen PR source and an actual downstream consumer."""
import datetime
import hashlib
import json
import os
from pathlib import Path
import subprocess

here = Path(__file__).resolve().parent
root = here.parent.parent
repo = root / "research/mathlib_upstream"
toolchain = root / "toolchains/lean-4.36.0-rc1-darwin_aarch64"
source = repo / "Mathlib/Analysis/Normed/Module/FiniteDimension.lean"
out = here / ("root-review-" + datetime.datetime.now(datetime.timezone.utc).strftime("%Y%m%dT%H%M%SZ"))
out.mkdir(exist_ok=False)
objects = out / "objects"
obj = objects / "Mathlib/Analysis/Normed/Module/FiniteDimension.olean"
objects.mkdir()
env = os.environ.copy()
env.pop("LEAN_PATH", None)
env.pop("LEAN_SYSROOT", None)
env["PATH"] = str(toolchain / "bin") + os.pathsep + env.get("PATH", "")
lake = str(toolchain / "bin/lake")
lean = str(toolchain / "bin/lean")
base = subprocess.check_output(["git", "rev-parse", "HEAD"], cwd=repo, text=True).strip()
assert base == "4c71e7e7e5f99e938e520c4242aaf2522a594953", base
path = subprocess.check_output([lake, "env", "printenv", "LEAN_PATH"],
                               cwd=repo, env=env, text=True).strip()
library_paths = [str((repo / p).resolve()) for p in path.split(os.pathsep) if p]
# Lean resolves a module-root directory as a unit. A partial Mathlib directory
# would mask all other Mathlib modules, so overlay the unchanged siblings too.
target_parents = {Path("Mathlib"), Path("Mathlib/Analysis"),
    Path("Mathlib/Analysis/Normed"), Path("Mathlib/Analysis/Normed/Module")}
def overlay(src, dst, rel=Path()):
    for child in src.iterdir():
        dest = dst / child.name
        name = rel / child.name
        if name.parent == Path("Mathlib/Analysis/Normed/Module") and child.name.startswith("FiniteDimension."):
            continue
        if name in target_parents:
            dest.mkdir(exist_ok=True)
            overlay(child, dest, name)
        elif not dest.exists():
            dest.symlink_to(child, target_is_directory=child.is_dir())
for p in library_paths:
    if Path(p).is_dir():
        overlay(Path(p), objects)
env["LEAN_PATH"] = os.pathsep.join([str(objects)] + library_paths)
before = hashlib.sha256(source.read_bytes()).hexdigest()
runs = []

def run(label, argv, cwd=repo):
    result = subprocess.run(argv, cwd=cwd, env=env, capture_output=True, text=True)
    log = result.stdout + result.stderr
    (out / (label + ".log")).write_text(log)
    runs.append({"label": label, "command": argv, "exit_code": result.returncode,
                 "diagnostic_bytes": len(log.encode())})
    print(label, result.returncode, len(log.encode()), flush=True)
    assert result.returncode == 0, log
    return log

assert not run("source", [lean, str(source), "-o", str(obj)])
audit = out / "Audit.lean"
audit.write_text("import Mathlib.Analysis.Normed.Module.FiniteDimension\n"
                 "#print axioms IsCompact.exists_pos_le_norm_apply\n"
                 "#print axioms IsCompact.exists_pos_forall_injective_of_norm_sub_lt\n")
log = run("axioms", [lean, str(audit)], out)
import re
groups = re.findall(r"depends on axioms:\s*\[([^\]]*)\]", log, re.S)
assert len(groups) == 2, log
axioms = {x.strip() for g in groups for x in g.split(",") if x.strip()}
assert axioms <= {"propext", "Classical.choice", "Quot.sound"}, axioms
# Independently check the new generalized proofs and a real derivative consumer
# on the project's exact stable baseline, avoiding unrelated stale 4.36 objects.
stable_toolchain = root / "toolchains/lean-4.35.0-darwin_aarch64"
stable_lean = str(stable_toolchain / "bin/lean")
stable_objects = out / "stable435-objects"
stable_objects.mkdir()
stable_paths = json.loads((root / "research/mathlib_foundations/environment.json").read_text())["LEAN_PATH"]
stable_paths = [p for p in stable_paths.split(os.pathsep)
                if Path(p).exists() and "research/mathlib_foundations" not in p]
env["LEAN_PATH"] = os.pathsep.join([str(stable_objects)] + stable_paths)
env["PATH"] = str(stable_toolchain / "bin") + os.pathsep + os.environ.get("PATH", "")
new_text = source.read_text()
new_start = new_text.index("/-- A continuous family of injective linear maps")
new_end = new_text.index("\nopen ContinuousLinearMap", new_start)
generalized = out / "GeneralizedCompactBounds.lean"
generalized.write_text("module\npublic import Mathlib.Analysis.Normed.Module.FiniteDimension\n"
    "public section\nopen Asymptotics Filter Module Metric NNReal Set TopologicalSpace Topology\n"
    "universe u v w\n"
    "variable {𝕜 : Type u} [NontriviallyNormedField 𝕜] {E : Type v} [NormedAddCommGroup E]\n"
    "  [NormedSpace 𝕜 E] {F : Type w} [NormedAddCommGroup F] [NormedSpace 𝕜 F] [CompleteSpace 𝕜]\n"
    + new_text[new_start:new_end])
assert not run("generalized-435", [stable_lean, str(generalized), "-o",
                                    str(stable_objects / "GeneralizedCompactBounds.olean")], out)
original = root / "research/mathlib_foundations/CompactImmersion.lean"
text = original.read_text()
start = text.index("/-- A compact continuous family")
end = text.index("private theorem norm_sub_lower_bound_of_derivative_close")
consumer = out / "CompactImmersionConsumer.lean"
consumer.write_text((text[:start] + text[end:]).replace("module\n",
    "module\npublic import GeneralizedCompactBounds\n", 1))
assert not run("consumer-435", [stable_lean, str(consumer)], out)
assert before == hashlib.sha256(source.read_bytes()).hexdigest()
assert not run("diff-check", ["git", "diff", "--check"])
(out / "verification.json").write_text(json.dumps({
    "pass": True, "recorded_utc": datetime.datetime.now(datetime.timezone.utc).isoformat(),
    "mathlib_base": base, "source_sha256": before, "fresh_current_module_count": 1,
    "stable_baseline": "Lean 4.35.0 / Mathlib 56a005855ea17e0b0958f73ec801ae140b0a1679",
    "actual_downstream_consumer": "The unchanged final two theorems and derivative estimate helper from CompactImmersion.lean, consuming the generalized upstream lemmas instead of their old local definitions.",
    "consumer_original_sha256": hashlib.sha256(original.read_bytes()).hexdigest(),
    "consumer_sha256": hashlib.sha256(consumer.read_bytes()).hexdigest(),
    "axioms": sorted(axioms), "runs": runs, "library_paths": library_paths,
    "scope": "Fresh entire modified Mathlib module and two axiom queries on current 4.36 baseline. Additionally, the exact new proofs extracted under the same section hypotheses and real downstream derivative consumer compiled freshly on stable 4.35. Cached library dependencies reused; no whole-Mathlib rebuild.",
    "toolchain": subprocess.check_output([lean, "--version"], text=True).strip()
}, indent=2) + "\n")
print("PASS", before)
