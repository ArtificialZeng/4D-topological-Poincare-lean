"""Independent 4.35 whole-source/all-public check; explicitly bounded dependency scope."""
from pathlib import Path
import datetime
import hashlib
import importlib.util
import json
import os
import re
import subprocess

WORK = Path(__file__).resolve().parent
ROOT = WORK.parents[1]
EVIDENCE = WORK / "evidence"
OBJECTS = WORK / "objects"
EVIDENCE.mkdir(exist_ok=True)
OBJECTS.mkdir(exist_ok=True)
for path in OBJECTS.glob("CorneredSmoothFilling.*"):
    path.unlink()
SOURCE = ROOT / "research/core_reembedding/CorneredSmoothFilling.lean"
ENVIRONMENT = ROOT / "research/core_reembedding/mixed-triple-environment.json"
AUTHOR_EVIDENCE = ROOT / "research/core_reembedding/corner-compatible-evidence/verification.json"
EXPECTED_SHA = "da7c0fee89d4a8b52ead2f3a88e6692141c1f87cc85382ab0ddf3993e39c4c4e"
sha = lambda p: hashlib.sha256(p.read_bytes()).hexdigest()
assert sha(SOURCE) == EXPECTED_SHA
author = json.loads(AUTHOR_EVIDENCE.read_text())
assert author["pass"] and author["sources_and_direct_prerequisite_hashes"][str(SOURCE.relative_to(ROOT))] == EXPECTED_SHA
spec = importlib.util.spec_from_file_location("headers", ROOT / "research/build435stable/verify-current.py")
headers = importlib.util.module_from_spec(spec)
spec.loader.exec_module(headers)
body = headers.without_comments(SOURCE.read_text())
public = re.findall(r"^\s*(?:theorem|def|abbrev|instance)\s+([^\s({:]+)", body, re.M)
assert public == ["exists_smooth_relative_filling_off_closed_set"]
queries = ["Poincare4D.CoreReembedding.CorneredSmoothFilling." + name for name in public]
forbidden = re.findall(r"\b(?:sorry|admit|axiom|sorryAx|unsafe)\b", body)
assert not forbidden
private = re.findall(r"^\s*private\s+(?:theorem|def)\s+([^\s({:]+)", body, re.M)
assert not private
paths = [str(OBJECTS)] + json.loads(ENVIRONMENT.read_text())["LEAN_PATH"].split(os.pathsep)
paths = list(dict.fromkeys(paths))
env = os.environ.copy()
env["LEAN_PATH"] = os.pathsep.join(paths)
tracked = [SOURCE, ENVIRONMENT, AUTHOR_EVIDENCE, Path(__file__).resolve(), ROOT / "research/build435stable/verify-current.py"]
cached = {}
for name in ["ContinuousWhitneyFilling", "RelativeWhitneyFilling"]:
    obj = next(Path(p) / (name + ".olean") for p in paths if (Path(p) / (name + ".olean")).is_file())
    cached[name] = str(obj.relative_to(ROOT))
    tracked.append(ROOT / "research/core_reembedding" / (name + ".lean"))
    for suffix in [".olean", ".olean.private", ".olean.server", ".ir", ".ir.sig"]:
        p = obj.with_name(name + suffix)
        if p.is_file():
            tracked.append(p)
audit = EVIDENCE / "AxiomAudit.lean"
audit.write_text("import CorneredSmoothFilling\n\n" + "".join("#print axioms " + q + "\n" for q in queries))
environment_record = EVIDENCE / "environment.json"
environment_record.write_text(json.dumps({"LEAN_PATH": env["LEAN_PATH"], "cached_dependencies": cached}, indent=2) + "\n")
tracked += [audit, environment_record]
tracked = list(dict.fromkeys(p.resolve() for p in tracked))
hashes = lambda: {str(p.relative_to(ROOT)): sha(p) for p in tracked}
before = hashes()
(EVIDENCE / "scope-hashes-before.json").write_text(json.dumps(before, indent=2) + "\n")
lean = ROOT / "toolchains/lean-4.35.0-darwin_aarch64/bin/lean"
runs = []
for stage, source in [("whole-source", SOURCE), ("all-public-axioms", audit)]:
    cmd = [str(lean), "--root=" + str(source.parent), str(source)]
    if source == SOURCE:
        cmd += ["-o", str(OBJECTS / "CorneredSmoothFilling.olean")]
    result = subprocess.run(cmd, cwd=ROOT / "stable435/formal", env=env, capture_output=True, text=True)
    log = result.stdout + result.stderr
    (EVIDENCE / (stage + ".log")).write_text(log)
    runs.append({"stage": stage, "command": cmd, "exit_code": result.returncode,
                 "diagnostic_bytes": len(log.encode()), "warnings": log.count("warning:")})
    print(stage, result.returncode, "bytes", len(log.encode()), flush=True)
    if result.returncode:
        print(log, flush=True)
        break
log = (EVIDENCE / "all-public-axioms.log").read_text() if (EVIDENCE / "all-public-axioms.log").is_file() else ""
reported = re.findall(r"^'([^']+)' (?:depends on axioms:|does not depend on any axioms)", log, re.M)
axioms = sorted({a.strip() for group in re.findall(r"depends on axioms:\s*\[([^\]]*)\]", log) for a in group.split(",") if a.strip()})
after = hashes()
(EVIDENCE / "scope-hashes-after.json").write_text(json.dumps(after, indent=2) + "\n")
passed = (len(runs) == 2 and all(r["exit_code"] == 0 and r["warnings"] == 0 for r in runs)
          and runs[0]["diagnostic_bytes"] == 0 and reported == queries
          and set(axioms) <= {"propext", "Classical.choice", "Quot.sound"}
          and before == after and sha(SOURCE) == EXPECTED_SHA)
verification = {
    "pass": passed, "reviewer": "cell_stretching, independent of author root",
    "source_count": 1, "sources": {str(SOURCE.relative_to(ROOT)): sha(SOURCE)},
    "all_public_queries": queries, "public_count": len(queries), "private_helpers": private,
    "axioms": axioms, "forbidden_tokens": forbidden, "scope_hash_count": len(tracked),
    "hashes_unchanged": before == after, "runs": runs, "cached_dependencies": cached,
    "scope": "Fresh whole reviewed source and every public declaration; explicit direct source/object/config hashes. Cached historical prerequisites reused, not a full closure rebuild. Author CorneredSmoothFilling objects excluded from import paths.",
    "official_toolchain": subprocess.check_output([str(lean), "--version"], text=True).strip(),
    "recorded_utc": datetime.datetime.now(datetime.timezone.utc).isoformat(),
}
(EVIDENCE / "verification.json").write_text(json.dumps(verification, indent=2) + "\n")
print(json.dumps({key: value for key, value in verification.items() if key not in ["runs", "all_public_queries"]}, indent=2), flush=True)
raise SystemExit(0 if passed else 1)
