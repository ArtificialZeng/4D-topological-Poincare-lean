"""Freshly rebuild the exact 22 frozen bands plus three actual consumers.

All explicit public declarations, including same-line attributes, are queried.
Historical prerequisites are cached: this is not a whole-repository rebuild.
"""
from pathlib import Path
import collections
import datetime
import hashlib
import importlib.util
import json
import os
import re
import subprocess
import time

WORK = Path(__file__).resolve().parent
ROOT = WORK.parents[1]
BAND = ROOT / "research/whitney_boundary_realization"
PROJECT = ROOT / "stable435/formal"
TOOL = ROOT / "toolchains/lean-4.35.0-darwin_aarch64/bin"
EV = WORK / "evidence_bundle"
OBJ = EV / "objects"
EV.mkdir(exist_ok=True)
OBJ.mkdir(exist_ok=True)
ENV = WORK / "environment.json"
PROGRESS = BAND / "PROGRESS.json"
sha = lambda p: hashlib.sha256(p.read_bytes()).hexdigest()
spec = importlib.util.spec_from_file_location("comments", ROOT / "research/build435stable/verify-current.py")
parser = importlib.util.module_from_spec(spec)
spec.loader.exec_module(parser)
clean = parser.without_comments
old = json.loads(PROGRESS.read_text())["whole_source_passed"]
assert len(old) == 22
modules = {Path(name).stem: BAND / name for name in old}
for name in ["HalfDiskCollarDomain", "MovingSourcePatch", "ActualHalfDiskBoundaryData"]:
    modules[name] = WORK / (name + ".lean")
assert len(modules) == 25
assert all(sha(BAND / name) == digest for name, digest in old.items())
for manifest in [WORK / "half-disk-collar-freeze.json", WORK / "MovingSourcePatch-source-freeze.json"]:
    assert all(sha(ROOT / name) == digest for name, digest in json.loads(manifest.read_text())["sources"].items())

def imports(path):
    found = []
    for line in clean(path.read_text()).splitlines():
        line = line.strip()
        if not line or line in ["module", "prelude"]:
            continue
        match = re.fullmatch(r"(?:(?:public|meta)\s+)*import\s+(?:all\s+)?([\w.\s]+)", line)
        if not match:
            break
        found.extend(match[1].split())
    return found

deps = {name: imports(path) for name, path in modules.items()}
ordered, visiting = [], set()
def topo(name):
    if name in ordered:
        return
    assert name not in visiting, ("cyclic bundle imports", name)
    visiting.add(name)
    for dep in deps[name]:
        if dep in modules:
            topo(dep)
    visiting.remove(name)
    ordered.append(name)
for name in modules:
    topo(name)
assert len(ordered) == 25
sources = [modules[name] for name in ordered]
source_snapshot = {str(path.relative_to(ROOT)): sha(path) for path in sources}

# Each source has one explicit namespace. Attribute-bearing declarations count,
# e.g. `@[simp] theorem ...`, as do declarations with indentation/modifiers.
declaration_pattern = re.compile(
    r"^[ \t]*(?:@\[[^\]]*\]\s*)*"
    r"(?P<modifiers>(?:(?:private|protected|noncomputable|public)\s+)*)"
    r"(?P<kind>theorem|lemma|def|abbrev|instance|structure|class|inductive)\s+"
    r"(?P<name>[^\s({:=]+)", re.M)
declarations, inventory, forbidden = [], [], []
for name in ordered:
    path = modules[name]
    body = clean(path.read_text())
    namespaces = re.findall(r"^\s*namespace\s+(\S+)", body, re.M)
    assert len(namespaces) == 1, (name, namespaces)
    namespace = namespaces[0]
    local, private = [], []
    for match in declaration_pattern.finditer(body):
        entry = {"name": namespace + "." + match["name"], "kind": match["kind"],
                 "line": body.count("\n", 0, match.start("kind")) + 1,
                 "source": str(path.relative_to(ROOT))}
        if "private" in match["modifiers"].split():
            private.append(entry)
        else:
            local.append(entry)
    # Independent keyword census after stripping attributes: no declaration is
    # silently lost because an attribute shares its line or an indent appears.
    census = re.sub(r"@\[[^\]]*\]", "", body)
    total = len(re.findall(r"^\s*(?:(?:private|protected|noncomputable|public)\s+)*(?:theorem|lemma|def|abbrev|instance|structure|class|inductive)\s+", census, re.M))
    assert total == len(local) + len(private), (name, total, local, private)
    declarations.extend(local)
    inventory.append({"module": name, "source": str(path.relative_to(ROOT)), "sha256": sha(path),
                      "imports": deps[name], "namespace": namespace, "public_count": len(local),
                      "public_declarations": local, "private_declarations": private})
    forbidden.extend({"source": str(path.relative_to(ROOT)), "token": m[0],
                      "line": body.count("\n", 0, m.start()) + 1}
                     for m in re.finditer(r"\b(?:sorry|admit|axiom|sorryAx|unsafe)\b", body))
queries = [entry["name"] for entry in declarations]
assert len(set(queries)) == len(queries) and not forbidden
(EV / "inventory.json").write_text(json.dumps(inventory, indent=2) + "\n")
(EV / "declarations.json").write_text(json.dumps(declarations, indent=2) + "\n")
(EV / "source-freeze-input.json").write_text(json.dumps(source_snapshot, indent=2) + "\n")
audit = EV / "AxiomAudit.lean"
audit.write_text("".join("import " + name + "\n" for name in ordered) + "\n" +
                 "".join("#print axioms " + name + "\n" for name in queries))

# Resolve real headers, not arbitrary textual import occurrences. The old band
# RelativeSmoothGerm wins over the different later Mathlib foundation module.
search = [WORK, BAND, ROOT / "research/clean_arc_realization", ROOT / "research/core_reembedding",
          ROOT / "research/core_whitney_framing", PROJECT, ROOT / "stable435/differential-geometry"]
packages = sorted(p for p in (PROJECT / ".lake/packages").iterdir() if p.is_dir() and not p.name.startswith("."))
search += packages + [TOOL.parent / "src/lean", TOOL.parent / "src/lean/lake"]
seen, unresolved = set(), set()
def visit(path):
    path = path.resolve()
    if path in seen:
        return
    seen.add(path)
    for name in imports(path):
        if name in modules:
            visit(modules[name])
            continue
        rel = Path(*name.split(".")).with_suffix(".lean")
        found = next((base / rel for base in search if (base / rel).is_file()), None)
        if found is None:
            unresolved.add(name)
        else:
            visit(found)
for path in sources:
    visit(path)
header_count = len(seen)
assert not unresolved, sorted(unresolved)
for directory in [PROJECT, ROOT / "stable435/differential-geometry"] + packages:
    for name in ["lakefile.toml", "lakefile.lean", "lake-manifest.json", "lean-toolchain"]:
        if (directory / name).is_file():
            seen.add((directory / name).resolve())

# No bundle author's object directory may be used as a fallback. All 25 are
# removed from the old path and genuinely recreated in the new flat prefix.
base_paths = json.loads(ENV.read_text())["LEAN_PATH"].split(os.pathsep)
base_paths = [path for path in base_paths if Path(path).resolve() not in [WORK, BAND]]
fallbacks = [{"module": name, "object": str(Path(path) / (name + ".olean"))}
             for path in base_paths for name in ordered if (Path(path) / (name + ".olean")).is_file()]
assert not fallbacks, fallbacks
for name in ordered:
    for path in OBJ.glob(name + ".*"):
        path.unlink()
env = os.environ.copy()
env["LEAN_PATH"] = os.pathsep.join([str(OBJ)] + base_paths)
external_objects = {}
for name in sorted({name for deps_ in deps.values() for name in deps_ if name not in modules}):
    rel = Path(*name.split(".")).with_suffix(".olean")
    found = next((Path(base) / rel for base in base_paths if (Path(base) / rel).is_file()), None)
    assert found is not None, ("missing cached external object", name)
    external_objects[name] = str(found.relative_to(ROOT))
    seen.add(found.resolve())
environment_record = EV / "environment.json"
environment_record.write_text(json.dumps({"LEAN_PATH": env["LEAN_PATH"], "cwd": str(PROJECT),
    "source_search_paths": list(map(str, search)), "cached_direct_external_objects": external_objects,
    "bundle_author_object_fallbacks": fallbacks}, indent=2) + "\n")
for path in [ENV, PROGRESS, Path(__file__).resolve(), ROOT / "research/build435stable/verify-current.py",
             WORK / "half-disk-collar-freeze.json", WORK / "MovingSourcePatch-source-freeze.json",
             environment_record, audit, EV / "inventory.json", EV / "declarations.json", EV / "source-freeze-input.json"]:
    seen.add(path.resolve())
def hashes():
    return {str(path.relative_to(ROOT)): sha(path) for path in sorted(seen)}
before = hashes()
(EV / "source-hashes-before.json").write_text(json.dumps(before, indent=2) + "\n")
print("preflight", len(sources), "sources", len(queries), "public", header_count, "actual headers", flush=True)
(EV / "status.json").write_text(json.dumps({"phase": "compiling", "source_order": ordered, "public_count": len(queries)}, indent=2) + "\n")
runs = []
for index, path in enumerate(sources + [audit], 1):
    stage = path.stem if path != audit else "all-public-axioms"
    command = [str(TOOL / "lean"), "--root=" + str(path.parent), str(path)]
    if path in sources:
        command += ["-o", str(OBJ / (path.stem + ".olean"))]
    started = time.monotonic()
    result = subprocess.run(command, cwd=PROJECT, env=env, capture_output=True, text=True)
    log = result.stdout + result.stderr
    (EV / (stage + ".log")).write_text(log)
    runs.append({"stage": stage, "command": command, "cwd": str(PROJECT), "exit_code": result.returncode,
                 "diagnostic_bytes": len(log.encode()), "warnings": log.count("warning:"),
                 "seconds": round(time.monotonic() - started, 3)})
    (EV / "status.json").write_text(json.dumps({"phase": "compiling" if result.returncode == 0 else "failed", "completed": index,
        "total_stages": len(sources) + 1, "last_run": runs[-1]}, indent=2) + "\n")
    print(index, stage, result.returncode, "bytes", len(log.encode()), flush=True)
    if result.returncode:
        print(log, flush=True)
        break
log = (EV / "all-public-axioms.log").read_text() if (EV / "all-public-axioms.log").is_file() else ""
reported = re.findall(r"^'([^']+)' (?:depends on axioms:|does not depend on any axioms)", log, re.M)
axioms = sorted({a.strip() for group in re.findall(r"depends on axioms:\s*\[([^\]]*)\]", log) for a in group.split(",") if a.strip()})
axiom_blocks = re.findall(r"^'([^']+)' (depends on axioms:\s*\[[^\]]*\]|does not depend on any axioms)", log, re.M)
axioms_by_declaration = {name: sorted(a.strip() for a in re.search(r"\[([^\]]*)\]", value)[1].split(",") if a.strip())
                         if "[" in value else [] for name, value in axiom_blocks}
(EV / "axioms-by-declaration.json").write_text(json.dumps(axioms_by_declaration, indent=2) + "\n")
after = hashes()
(EV / "source-hashes-after.json").write_text(json.dumps(after, indent=2) + "\n")
freeze_matches = all(sha(BAND / name) == digest for name, digest in old.items())
sources_unchanged = all(sha(ROOT / path) == digest for path, digest in source_snapshot.items())
passed = (len(runs) == 26 and all(run["exit_code"] == 0 and run["warnings"] == 0 for run in runs)
          and all(run["diagnostic_bytes"] == 0 for run in runs[:-1]) and reported == queries
          and set(axioms) <= {"propext", "Classical.choice", "Quot.sound"} and not forbidden
          and not unresolved and before == after and freeze_matches and sources_unchanged)
verification = {
    "pass": passed, "source_count": 25, "old_frozen_source_count": 22, "new_consumer_source_count": 3,
    "sources": source_snapshot, "old_freeze_matches": freeze_matches, "sources_unchanged": sources_unchanged,
    "source_order": ordered, "all_public_queries": queries, "public_query_count": len(reported),
    "expected_public_count": len(queries), "public_counts_by_file": {row["module"]: row["public_count"] for row in inventory},
    "axioms": axioms, "axiom_set_counts": dict(collections.Counter(", ".join(value) if value else "none" for value in axioms_by_declaration.values())),
    "forbidden_tokens": forbidden, "unresolved_imports": sorted(unresolved), "actual_import_header_source_count": header_count,
    "tracked_hash_count": len(before), "hashes_unchanged": before == after, "runs": runs,
    "official_toolchain": subprocess.check_output([str(TOOL / "lean"), "--version"], text=True).strip(),
    "scope": "All exact 25 bundle sources rebuilt into an empty independent object prefix and all explicit public declarations queried. All real header sources/configs tracked; cached external prerequisites reused, not a full repository/transitive-object rebuild.",
    "bundle_author_object_fallbacks": fallbacks, "cached_direct_external_objects": external_objects,
    "full_original_theorem_proved": False,
    "recorded_utc": datetime.datetime.now(datetime.timezone.utc).isoformat(),
}
(EV / "verification.json").write_text(json.dumps(verification, indent=2) + "\n")
(EV / "fresh-object-hashes.json").write_text(json.dumps({str(path.relative_to(ROOT)): sha(path) for path in sorted(OBJ.glob("*.olean"))}, indent=2) + "\n")
(EV / "status.json").write_text(json.dumps({"phase": "complete" if passed else "failed", "pass": passed,
    "completed": len(runs), "public_query_count": len(reported)}, indent=2) + "\n")
print(json.dumps({key: verification[key] for key in ["pass", "source_count", "public_query_count", "axioms", "actual_import_header_source_count", "tracked_hash_count", "hashes_unchanged"]}, indent=2), flush=True)
raise SystemExit(0 if passed else 1)
