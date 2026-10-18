"""Same frozen Mathlib-only parameter map, independently fresh on 435/436."""
from pathlib import Path
import argparse, datetime, hashlib, importlib.util, json, os, re, subprocess

arguments = argparse.ArgumentParser()
arguments.add_argument("--version", choices=["435", "436"], default="435")
label = arguments.parse_args().version
WORK = Path(__file__).resolve().parent
ROOT = WORK.parents[1]
FOUNDATIONS = ROOT / "research/mathlib_foundations"
SOURCE = WORK / "HalfDiskParameterMap.lean"
EXPECTED_SHA = "67bdee89b20119fc9cbee0b97c855b89cd09b75f39309fd58c53495707d3a0ff"
sha = lambda path: hashlib.sha256(path.read_bytes()).hexdigest()
assert sha(SOURCE) == EXPECTED_SHA
tool = ROOT / ("toolchains/lean-4.35.0-darwin_aarch64" if label == "435" else "toolchains/lean-4.36.0-rc1-darwin_aarch64")
base_config = FOUNDATIONS / ("environment.json" if label == "435" else "verification-436/verification.json")
base_json = json.loads(base_config.read_text())
base = base_json["LEAN_PATH" if label == "435" else "lean_path"]
paths = [p for p in base.split(os.pathsep) if "/.lake/build/lib/lean" in p or p == str(tool / "lib/lean")]
assert not any("differential-geometry" in p or "Poincare" in p for p in paths)
assert not any(str(FOUNDATIONS) in p or str(WORK) in p for p in paths)
EV = WORK / ("parameter-map-" + label)
OBJ = EV / "objects"
OBJ.mkdir(parents=True, exist_ok=True)
for path in OBJ.glob("HalfDiskParameterMap.*"):
    path.unlink()
env = os.environ.copy()
env["LEAN_PATH"] = os.pathsep.join([str(OBJ)] + paths)
env["PATH"] = str(tool / "bin") + os.pathsep + env["PATH"]
spec = importlib.util.spec_from_file_location("comments", ROOT / "research/build435stable/verify-current.py")
parser = importlib.util.module_from_spec(spec)
spec.loader.exec_module(parser)
clean = parser.without_comments
body = clean(SOURCE.read_text())
names = re.findall(r"^\s*(?:def|theorem|lemma|abbrev|instance)\s+([^\s({:]+)", body, re.M)
assert not re.findall(r"^\s*private\s+", body, re.M)
queries = ["Poincare4D.WhitneyBoundaryConsumer.HalfDiskParameter." + n for n in names]
assert len(set(queries)) == len(queries)
forbidden = re.findall(r"\b(?:sorry|admit|axiom|sorryAx|unsafe)\b", body)
assert not forbidden
roots = list(dict.fromkeys([Path(p.split("/.lake/build/lib/lean")[0]) for p in paths if "/.lake/build/lib/lean" in p]
                          + [tool / "src/lean", tool / "src/lean/lake"]))
seen, unresolved = set(), set()
def visit(path):
    path = path.resolve()
    if path in seen:
        return
    seen.add(path)
    for line in clean(path.read_text()).splitlines():
        line = line.strip()
        if not line or line in ["module", "prelude"]:
            continue
        match = re.fullmatch(r"(?:(?:public|private|meta)\s+)*import\s+(?:all\s+)?([\w.\s]+)", line)
        if not match:
            break
        for name in match[1].split():
            relative = Path(*name.split(".")).with_suffix(".lean")
            found = next((root / relative for root in roots if (root / relative).is_file()), None)
            if found is None:
                unresolved.add(name)
            else:
                visit(found)
visit(SOURCE)
header_count = len(seen)
assert not unresolved, sorted(unresolved)
for root in roots:
    for name in ["lakefile.toml", "lakefile.lean", "lake-manifest.json", "lean-toolchain"]:
        if (root / name).is_file():
            seen.add((root / name).resolve())
audit = EV / "AxiomAudit.lean"
audit.write_text("import HalfDiskParameterMap\n\n" + "".join("#print axioms " + q + "\n" for q in queries))
configuration = EV / "environment.json"
configuration.write_text(json.dumps({"LEAN_PATH": env["LEAN_PATH"], "source_search_paths": list(map(str, roots)),
    "strict_mathlib_only": True, "all_author_research_objects_excluded": True}, indent=2) + "\n")
seen.update([base_config.resolve(), Path(__file__).resolve(), (ROOT / "research/build435stable/verify-current.py").resolve(),
             audit.resolve(), configuration.resolve()])
hashes = lambda: {str(path.relative_to(ROOT)): sha(path) for path in sorted(seen)}
before = hashes()
(EV / "source-hashes-before.json").write_text(json.dumps(before, indent=2) + "\n")
runs = []
for stage, path in [("whole-source", SOURCE), ("all-public-axioms", audit)]:
    command = [str(tool / "bin/lean"), "--root=" + str(path.parent), str(path)]
    if path == SOURCE:
        command += ["-o", str(OBJ / "HalfDiskParameterMap.olean")]
    result = subprocess.run(command, cwd=ROOT / "stable435/formal", env=env, capture_output=True, text=True)
    log = result.stdout + result.stderr
    (EV / (stage + ".log")).write_text(log)
    runs.append({"stage": stage, "command": command, "exit_code": result.returncode,
                 "diagnostic_bytes": len(log.encode()), "warnings": log.count("warning:")})
    print(label, stage, result.returncode, "bytes", len(log.encode()), flush=True)
    if result.returncode:
        print(log, flush=True)
        break
log = (EV / "all-public-axioms.log").read_text() if (EV / "all-public-axioms.log").is_file() else ""
reported = re.findall(r"^'([^']+)' (?:depends on axioms:|does not depend on any axioms)", log, re.M)
axioms = sorted({a.strip() for group in re.findall(r"depends on axioms:\s*\[([^\]]*)\]", log) for a in group.split(",") if a.strip()})
after = hashes()
(EV / "source-hashes-after.json").write_text(json.dumps(after, indent=2) + "\n")
passed = (len(runs) == 2 and all(r["exit_code"] == 0 and r["warnings"] == 0 for r in runs)
          and runs[0]["diagnostic_bytes"] == 0 and reported == queries
          and set(axioms) <= {"propext", "Classical.choice", "Quot.sound"}
          and before == after and sha(SOURCE) == EXPECTED_SHA and not unresolved)
record = {"pass": passed, "version_label": label, "source_count": 1,
    "sources": {str(SOURCE.relative_to(ROOT)): sha(SOURCE)}, "public_count": len(queries),
    "all_public_queries": queries, "axioms": axioms, "runs": runs,
    "official_toolchain": subprocess.check_output([str(tool / "bin/lean"), "--version"], text=True).strip(),
    "actual_import_header_source_count": header_count, "tracked_hash_count": len(before),
    "hashes_unchanged": before == after, "strict_mathlib_only_environment": True,
    "author_research_objects_excluded": True, "forbidden_tokens": forbidden, "unresolved_imports": sorted(unresolved),
    "scope": "Same frozen complete source rebuilt fresh and every explicit public declaration queried; cached Mathlib objects reused.",
    "recorded_utc": datetime.datetime.now(datetime.timezone.utc).isoformat()}
(EV / "verification.json").write_text(json.dumps(record, indent=2) + "\n")
print(json.dumps({key: record[key] for key in ["pass", "version_label", "public_count", "axioms", "actual_import_header_source_count", "tracked_hash_count", "hashes_unchanged"]}, indent=2), flush=True)
raise SystemExit(0 if passed else 1)
