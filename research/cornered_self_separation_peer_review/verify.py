"""Independent fresh whole-source/all-public review; bounded direct prerequisite scope."""
from pathlib import Path
import datetime, hashlib, importlib.util, json, os, re, subprocess

WORK = Path(__file__).resolve().parent
ROOT = WORK.parents[1]
EV, OBJ = WORK / "evidence", WORK / "objects"
EV.mkdir(exist_ok=True)
OBJ.mkdir(exist_ok=True)
for name in ["CorneredCutoffPerturbation", "CorneredSelfSeparation"]:
    for path in OBJ.glob(name + ".*"):
        path.unlink()
SOURCE = ROOT / "research/core_reembedding/CorneredSelfSeparation.lean"
RAW = ROOT / "research/core_reembedding/CorneredCutoffPerturbation.lean"
ENV = ROOT / "research/core_reembedding/mixed-triple-environment.json"
AUTHOR = ROOT / "research/core_reembedding/corner-compatible-separated-evidence/verification.json"
EXPECTED = "1cd4f8f2836a5984d4584bb9a1aa0b1491df62783547d7538840965d225eab22"
sha = lambda path: hashlib.sha256(path.read_bytes()).hexdigest()
author = json.loads(AUTHOR.read_text())
assert author["pass"] and sha(SOURCE) == EXPECTED
assert author["sources_and_direct_prerequisite_hashes"][str(SOURCE.relative_to(ROOT))] == EXPECTED
assert author["sources_and_direct_prerequisite_hashes"][str(RAW.relative_to(ROOT))] == sha(RAW)
spec = importlib.util.spec_from_file_location("headers", ROOT / "research/build435stable/verify-current.py")
headers = importlib.util.module_from_spec(spec)
spec.loader.exec_module(headers)
body = headers.without_comments(SOURCE.read_text())
public = re.findall(r"^\s*(?:def|theorem|abbrev|instance)\s+([^\s({:]+)", body, re.M)
assert public == ["exists_small_separated_doublePerturbation"]
private = re.findall(r"^\s*private\s+(?:def|theorem)\s+([^\s({:]+)", body, re.M)
assert not private
forbidden = re.findall(r"\b(?:sorry|admit|axiom|sorryAx|unsafe)\b", body)
assert not forbidden
queries = ["Poincare4D.CoreReembedding.CorneredSelfSeparation." + name for name in public]
paths = [str(OBJ), str(ROOT / "research/mathlib_foundations/relative-self-separation-435/objects"),
         str(ROOT / "research/mathlib_foundations/verification-435-proper/objects")]
paths += json.loads(ENV.read_text())["LEAN_PATH"].split(os.pathsep)
paths = list(dict.fromkeys(paths))
env = os.environ.copy()
env["LEAN_PATH"] = os.pathsep.join(paths)
tracked = [SOURCE, RAW, ENV, AUTHOR, Path(__file__).resolve(), ROOT / "research/build435stable/verify-current.py"]
cached = {}
for name in ["RelativeSelfSeparation", "CompactImmersion", "DoubleCutoffPerturbation", "RelativeWhitneyFilling", "RelativeSmoothGerm"]:
    p = next(Path(p) / (name + ".olean") for p in paths if (Path(p) / (name + ".olean")).is_file())
    cached[name] = str(p.relative_to(ROOT))
    source = ROOT / "research/mathlib_foundations" / (name + ".lean")
    if not source.is_file():
        source = ROOT / "research/core_reembedding" / (name + ".lean")
    tracked.append(source)
    for suffix in [".olean", ".olean.private", ".olean.server", ".ir", ".ir.sig"]:
        artifact = p.with_name(name + suffix)
        if artifact.is_file():
            tracked.append(artifact)
audit = EV / "AxiomAudit.lean"
audit.write_text("import CorneredSelfSeparation\n\n" + "".join("#print axioms " + q + "\n" for q in queries))
configuration = EV / "environment.json"
configuration.write_text(json.dumps({"LEAN_PATH": env["LEAN_PATH"], "cached_dependencies": cached}, indent=2) + "\n")
tracked += [audit, configuration]
tracked = list(dict.fromkeys(p.resolve() for p in tracked))
hashes = lambda: {str(p.relative_to(ROOT)): sha(p) for p in tracked}
before = hashes()
(EV / "scope-hashes-before.json").write_text(json.dumps(before, indent=2) + "\n")
lean = ROOT / "toolchains/lean-4.35.0-darwin_aarch64/bin/lean"
runs = []
for stage, source in [("fresh-raw-CorneredCutoffPerturbation", RAW), ("whole-source", SOURCE), ("all-public-axioms", audit)]:
    command = [str(lean), "--root=" + str(source.parent), str(source)]
    if source in [RAW, SOURCE]:
        command += ["-o", str(OBJ / (source.stem + ".olean"))]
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
passed = (len(runs) == 3 and all(r["exit_code"] == 0 and r["warnings"] == 0 for r in runs)
          and all(r["diagnostic_bytes"] == 0 for r in runs[:-1]) and reported == queries
          and set(axioms) <= {"propext", "Classical.choice", "Quot.sound"}
          and before == after and sha(SOURCE) == EXPECTED)
verification = {
    "pass": passed, "reviewer": "cell_stretching, independent of author root",
    "sources": {str(SOURCE.relative_to(ROOT)): sha(SOURCE)}, "source_count": 1,
    "fresh_raw_dependencies": {str(RAW.relative_to(ROOT)): sha(RAW)}, "all_public_queries": queries,
    "public_count": len(queries), "private_helpers": private, "forbidden_tokens": forbidden,
    "axioms": axioms, "scope_hash_count": len(tracked), "hashes_unchanged": before == after,
    "cached_dependencies": cached, "runs": runs,
    "scope": "Fresh own whole source/all public queries and fresh one raw cutoff prerequisite. Explicit direct source/object/config/checker hashes; cached historical geometry and relative-self-separation foundations, not a recursive closure rebuild. No author target/cutoff object directories imported.",
    "official_toolchain": subprocess.check_output([str(lean), "--version"], text=True).strip(),
    "recorded_utc": datetime.datetime.now(datetime.timezone.utc).isoformat(),
}
(EV / "verification.json").write_text(json.dumps(verification, indent=2) + "\n")
print(json.dumps({key: value for key, value in verification.items() if key not in ["runs", "all_public_queries"]}, indent=2), flush=True)
raise SystemExit(0 if passed else 1)
