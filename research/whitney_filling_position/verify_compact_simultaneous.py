"""Fresh source/all-public check; explicitly scoped to cached dependencies."""
from pathlib import Path
import datetime
import hashlib
import json
import os
import re
import subprocess

WORK = Path(__file__).resolve().parent
ROOT = WORK.parents[1]
SOURCE = WORK / "CompactSimultaneousPosition.lean"
EVIDENCE = WORK / "compact-simultaneous-evidence"
OBJECTS = EVIDENCE / "objects"
OBJECTS.mkdir(parents=True, exist_ok=True)
for item in OBJECTS.glob("Compact*Position.*"):
    item.unlink()
config = json.loads((WORK / "compact-self-environment.json").read_text())
paths = [p for p in config["LEAN_PATH"].split(os.pathsep) if p != str(WORK)]
env = os.environ.copy()
env["LEAN_PATH"] = os.pathsep.join([str(OBJECTS)] + paths)
lean = config["lean"]
queries = [
    "Poincare4D.CoreReembedding.CompactSimultaneousPosition.exists_relative_simultaneous_position",
    "Poincare4D.CoreReembedding.CompactSimultaneousPosition.exists_relative_simultaneous_filling",
]
audit = EVIDENCE / "AxiomAudit.lean"
audit.write_text("import CompactSimultaneousPosition\n\n" + "".join(
    "#print axioms " + name + "\n" for name in queries))
DEPENDENCY = WORK / "CompactWhitneySelfPosition.lean"
tracked = [SOURCE, DEPENDENCY, WORK / "compact-self-environment.json", Path(__file__).resolve(), audit,
    ROOT / "research/core_reembedding/SimultaneousWhitneyPosition.lean",
    ROOT / "research/core_reembedding/SimultaneousWhitneyPosition.olean",
    ROOT / "research/core_reembedding/RelativeWhitneyFilling.lean",
    ROOT / "research/core_reembedding/RelativeWhitneyFilling.olean",
    ROOT / "research/core_reembedding/WhitneySelfPosition.lean",
    ROOT / "research/core_reembedding/WhitneySelfPosition.olean",
    ROOT / "research/mathlib_foundations/CompactSelfIntersections.lean",
    ROOT / "research/mathlib_foundations/CompactSelfIntersections.olean",
    ROOT / "research/mathlib_foundations/RelativeSelfSeparation.lean",
    ROOT / "research/mathlib_foundations/relative-self-separation-435/objects/RelativeSelfSeparation.olean",
    ROOT / "research/mathlib_foundations/CompactImmersion.lean",
    ROOT / "research/mathlib_foundations/relative-self-separation-435/objects/CompactImmersion.olean",
    ROOT / "research/core_reembedding/mixed-triple-environment.json"]
sha = lambda p: hashlib.sha256(p.read_bytes()).hexdigest()
hashes = lambda: {str(p.relative_to(ROOT)): sha(p) for p in tracked}
before = hashes()
(EVIDENCE / "hashes-before.json").write_text(json.dumps(before, indent=2) + "\n")
body = SOURCE.read_text()
public = re.findall(r"^\s*(?:theorem|def|lemma|abbrev|instance)\s+([^\s({:]+)", body, re.M)
assert public == [name.rsplit(".", 1)[1] for name in queries]
forbidden = re.findall(r"\b(?:sorry|admit|axiom|sorryAx|unsafe)\b", body)
assert not forbidden
runs = []
for label, path in [("fresh-dependency", DEPENDENCY), ("whole-source", SOURCE), ("all-public-axioms", audit)]:
    command = [lean, "--root=" + str(path.parent), str(path)]
    if path in [SOURCE, DEPENDENCY]:
        command += ["-o", str(OBJECTS / (path.stem + ".olean"))]
    result = subprocess.run(command, cwd=ROOT / "stable435/formal", env=env,
                            capture_output=True, text=True)
    output = result.stdout + result.stderr
    (EVIDENCE / (label + ".log")).write_text(output)
    runs.append({"label": label, "command": command, "exit_code": result.returncode,
                 "diagnostic_bytes": len(output.encode()), "warning_count": output.count("warning:")})
    print(label, result.returncode, len(output.encode()), flush=True)
    if result.returncode:
        print(output, flush=True)
        break
after = hashes()
(EVIDENCE / "hashes-after.json").write_text(json.dumps(after, indent=2) + "\n")
log = (EVIDENCE / "all-public-axioms.log").read_text() if (EVIDENCE / "all-public-axioms.log").is_file() else ""
reported = re.findall(r"^'([^']+)' (?:depends on axioms:|does not depend on any axioms)", log, re.M)
axioms = sorted({a.strip() for group in re.findall(r"depends on axioms:\s*\[([^\]]*)\]", log)
                 for a in group.split(",") if a.strip()})
passed = (len(runs) == 3 and all(r["exit_code"] == r["warning_count"] == 0 for r in runs)
          and runs[0]["diagnostic_bytes"] == runs[1]["diagnostic_bytes"] == 0 and reported == queries
          and set(axioms) <= {"propext", "Classical.choice", "Quot.sound"} and before == after)
record = {"pass": passed, "sources": {str(SOURCE.relative_to(ROOT)): sha(SOURCE)},
    "source_count": 1, "fresh_dependency_count": 1, "public_count": len(queries), "all_public_queries": queries,
    "axioms": axioms, "runs": runs, "hashes_unchanged": before == after,
    "tracked_hash_count": len(before), "forbidden_tokens": forbidden,
    "official_toolchain": subprocess.check_output([lean, "--version"], text=True).strip(),
    "lean_path": env["LEAN_PATH"],
    "scope": "Fresh new source/all2 queries plus fresh CompactWhitneySelfPosition dependency. Cached historical dependencies reused and explicitly hashed, not a full transitive-closure rebuild.",
    "recorded_utc": datetime.datetime.now(datetime.timezone.utc).isoformat()}
(EVIDENCE / "verification.json").write_text(json.dumps(record, indent=2) + "\n")
print(json.dumps({k: record[k] for k in ["pass", "sources", "public_count", "axioms", "tracked_hash_count", "hashes_unchanged"]}, indent=2), flush=True)
raise SystemExit(0 if passed else 1)
