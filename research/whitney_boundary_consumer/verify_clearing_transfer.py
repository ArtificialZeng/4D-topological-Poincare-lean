"""Small official-4.35 whole-source/all-public author gate for ClearedBoundaryTransfer."""
from pathlib import Path
import datetime, hashlib, importlib.util, json, os, re, subprocess

WORK = Path(__file__).resolve().parent
ROOT = WORK.parents[1]
EV = WORK / "clearing-transfer-evidence"
OBJ = EV / "objects"
EV.mkdir(exist_ok=True)
OBJ.mkdir(exist_ok=True)
for path in OBJ.glob("ClearedBoundaryTransfer.*"):
    path.unlink()
SOURCE = WORK / "ClearedBoundaryTransfer.lean"
ENV = WORK / "clearing-environment.json"
sha = lambda path: hashlib.sha256(path.read_bytes()).hexdigest()
spec = importlib.util.spec_from_file_location("headers", ROOT / "research/build435stable/verify-current.py")
headers = importlib.util.module_from_spec(spec)
spec.loader.exec_module(headers)
body = headers.without_comments(SOURCE.read_text())
public = re.findall(r"^\s*(?:def|theorem|abbrev|instance)\s+([^\s({:]+)", body, re.M)
assert public == ["exists_stationary_chart_of_boundary_agreement", "exists_boundaryData_and_move_of_family_clearing"]
queries = ["Poincare4D.WhitneyBoundaryConsumer." + name for name in public]
forbidden = re.findall(r"\b(?:sorry|admit|axiom|sorryAx|unsafe)\b", body)
assert not forbidden
paths = list(dict.fromkeys([str(OBJ)] + json.loads(ENV.read_text())["LEAN_PATH"].split(os.pathsep)))
env = os.environ.copy()
env["LEAN_PATH"] = os.pathsep.join(paths)
tracked = [SOURCE, ENV, Path(__file__).resolve(), ROOT / "research/build435stable/verify-current.py"]
cached = {}
for name, directory in [("ActualHalfDiskBoundaryData", "whitney_boundary_consumer"), ("FiniteFamilyDiskClearing", "core_reembedding")]:
    path = next(Path(p) / (name + ".olean") for p in paths if (Path(p) / (name + ".olean")).is_file())
    cached[name] = str(path.relative_to(ROOT))
    tracked.append(ROOT / "research" / directory / (name + ".lean"))
    for suffix in [".olean", ".olean.private", ".olean.server", ".ir", ".ir.sig"]:
        artifact = path.with_name(name + suffix)
        if artifact.is_file():
            tracked.append(artifact)
audit = EV / "AxiomAudit.lean"
audit.write_text("import ClearedBoundaryTransfer\n\n" + "".join("#print axioms " + q + "\n" for q in queries))
configuration = EV / "environment.json"
configuration.write_text(json.dumps({"LEAN_PATH": env["LEAN_PATH"], "cached_dependencies": cached}, indent=2) + "\n")
tracked += [audit, configuration]
tracked = list(dict.fromkeys(p.resolve() for p in tracked))
hashes = lambda: {str(p.relative_to(ROOT)): sha(p) for p in tracked}
before = hashes()
(EV / "scope-hashes-before.json").write_text(json.dumps(before, indent=2) + "\n")
lean = ROOT / "toolchains/lean-4.35.0-darwin_aarch64/bin/lean"
runs = []
for stage, source in [("whole-source", SOURCE), ("all-public-axioms", audit)]:
    command = [str(lean), "--root=" + str(source.parent), str(source)]
    if source == SOURCE:
        command += ["-o", str(OBJ / "ClearedBoundaryTransfer.olean")]
    result = subprocess.run(command, cwd=ROOT / "stable435/formal", env=env, capture_output=True, text=True)
    log = result.stdout + result.stderr
    (EV / (stage + ".log")).write_text(log)
    runs.append({"stage": stage, "command": command, "exit_code": result.returncode,
                 "diagnostic_bytes": len(log.encode()), "warnings": log.count("warning:")})
    print(stage, result.returncode, "bytes", len(log.encode()), flush=True)
    if result.returncode:
        print(log, flush=True)
        break
log = (EV / "all-public-axioms.log").read_text() if (EV / "all-public-axioms.log").is_file() else ""
reported = re.findall(r"^'([^']+)' (?:depends on axioms:|does not depend on any axioms)", log, re.M)
axioms = sorted({a.strip() for group in re.findall(r"depends on axioms:\s*\[([^\]]*)\]", log) for a in group.split(",") if a.strip()})
after = hashes()
(EV / "scope-hashes-after.json").write_text(json.dumps(after, indent=2) + "\n")
passed = (len(runs) == 2 and all(r["exit_code"] == 0 and r["warnings"] == 0 for r in runs)
          and runs[0]["diagnostic_bytes"] == 0 and reported == queries
          and set(axioms) <= {"propext", "Classical.choice", "Quot.sound"} and before == after)
verification = {
    "pass": passed, "sources": {str(SOURCE.relative_to(ROOT)): sha(SOURCE)}, "source_count": 1,
    "all_public_queries": queries, "public_count": len(queries), "forbidden_tokens": forbidden,
    "private_helpers": re.findall(r"^\s*private\s+(?:def|theorem)\s+([^\s({:]+)", body, re.M),
    "axioms": axioms, "scope_hash_count": len(tracked), "hashes_unchanged": before == after,
    "cached_dependencies": cached, "runs": runs,
    "scope": "Fresh full new source/all public queries; cached independently verified boundary assembly and existing finite-family clearing; explicit direct source/object/config/checker hashes, no transitive rebuild.",
    "official_toolchain": subprocess.check_output([str(lean), "--version"], text=True).strip(),
    "recorded_utc": datetime.datetime.now(datetime.timezone.utc).isoformat(),
}
(EV / "verification.json").write_text(json.dumps(verification, indent=2) + "\n")
if passed:
    (WORK / "ClearedBoundaryTransfer-source-freeze.json").write_text(json.dumps({"sources": verification["sources"], "all_public_queries": queries, "pass": True, "evidence": "clearing-transfer-evidence/verification.json"}, indent=2) + "\n")
print(json.dumps({key: value for key, value in verification.items() if key not in ["runs", "all_public_queries"]}, indent=2), flush=True)
raise SystemExit(0 if passed else 1)
