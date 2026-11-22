#!/usr/bin/env python3
"""Bind the original H3 inputs, native tube suppliers and official local builds."""

import hashlib
import json
import subprocess
import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
TREE = ROOT.parents[2]
TREES = TREE.parent
CONFIG = ROOT / "environment/environment.json"
BASE = "2eab1c78282f6ce8affa141beabae28499f25d5d"
ORIENTATION = Path("research/git_codex/lead_whitney_h3_original_corner_orientation")
SUPPLIERS = (
    ("9e25a843c9536b83463b2ccf31842df757a1ab3f", "actual_native_whitney_disk_middle_tube",
     "NativeWhitneyDiskMiddleTubeCore", "002"),
    ("094ce45d4d91191187519d091642dd39fde6c016", "actual_native_whitney_middle_tube_chart",
     "NativeWhitneyMiddleTubeChartCore", "004"),
    ("62375e4dfc2aaaeb3042985b053d350c37de0ce9", "actual_native_whitney_middle_arc_data",
     "NativeWhitneyMiddleArcDataTarget", "001"),
)
CONFIG_DATA = json.loads(CONFIG.read_bytes())
LEAN = Path(CONFIG_DATA["lean"])
SEARCH = [Path(p) for p in CONFIG_DATA["LEAN_PATH"].split(":")] + [LEAN.parents[1] / "lib/lean"]


def require(condition, message):
    if not condition:
        raise SystemExit(message)


def digest(path):
    with path.open("rb") as stream:
        return hashlib.file_digest(stream, "sha256").hexdigest()


def git(*args):
    return subprocess.check_output(["git", "-C", str(TREE), *args])


def git_bytes(commit, path, live):
    require(git("show", f"{commit}:{path}") == live.read_bytes(),
            f"Different Git bytes: {commit}:{path}")


def resolve(module, verify_duplicates=True):
    parts = module.split(".")
    olean = Path(*parts).with_suffix(".olean")
    first = next((p for p in SEARCH if (p / parts[0]).is_dir() or
                  (p / parts[0]).with_suffix(".olean").is_file()), None)
    require(first is not None and (first / olean).is_file(), f"Unresolved {module}")
    options = [p / olean for p in SEARCH if (p / olean).is_file()]
    paths = {p.resolve() for p in options}
    if verify_duplicates and len(paths) > 1:
        require(len({digest(p) for p in paths}) == 1, f"Conflicting objects: {module} {options}")
    return first / olean


def receipt(path, source, obj, local=False):
    r = json.loads(path.read_bytes())
    require(r["exit_code"] == 0 and not (r.get("watchdog_kill") or r.get("watchdog_reason")),
            f"Failed receipt {path}")
    require(Path(r["command"][0]) == LEAN and "-DmaxHeartbeats=8000000" in r["command"],
            f"Different compiler or heartbeat cap: {path}")
    require(str(source) in r["command"] and Path(r["command"][-1]) == obj,
            f"Wrong build input or output path: {path}")
    require(digest(source) == r["source_sha256"] == r["source_sha256_after"] ==
            digest(Path(r["source_snapshot"])) == r["source_snapshot_sha256"], f"Source drift {source}")
    require(digest(obj) == r["olean_sha256"], f"Object drift {obj}")
    require(digest(Path(r["log_path"])) == r["log_sha256"], f"Log drift {path}")
    env = Path(r.get("environment_snapshot", r["environment"]))
    require(digest(env) == r["environment_sha256"], f"Environment drift {env}")
    peak = r.get("peak_rss_bytes", r.get("peak_rss_kb", 0) * 1024)
    require(0 < peak <= 8 * 1024**3, f"Invalid RSS measurement {path}")
    if local:
        require(r["environment_sha256"] == digest(CONFIG), f"Stale local environment: {path}")
    return {"receipt": str(path), "receipt_sha256": digest(path),
            "source_sha256": r["source_sha256"], "object_sha256": r["olean_sha256"],
            "peak_rss_bytes": peak, "resolved_olean": str(obj)}




require(git("rev-parse", "HEAD").decode().strip() == BASE, "Wrong author base")
old = TREE / ORIENTATION
git_bytes(BASE, ORIENTATION / "VERIFICATION.json", old / "VERIFICATION.json")
prior = json.loads((old / "VERIFICATION.json").read_bytes())
require(prior["status"] == "PASS", "Predecessor orientation gate failed")


def verify_old(module, binding, commits):
    build = Path(binding["receipt"])
    supplier = build.parents[1]
    worktree = next(p for p in supplier.parents if p.parent == TREES)
    source = supplier / "source" / f"{module}.lean"
    obj = supplier / "objects" / f"{module}.olean"
    for file in (source, build):
        for commit in commits:
            git_bytes(commit, file.relative_to(worktree), file)
    require(resolve(module).resolve() == obj.resolve(), f"Shadowed {module}")
    evidence = receipt(build, source, obj)
    for field in ("receipt_sha256", "source_sha256", "object_sha256"):
        require(evidence[field] == binding[field], f"Prior manifest mismatch {module}: {field}")
    return {**evidence, "commits": list(commits)}


inputs = {
    module: verify_old(module, binding, (BASE,))
    for module, binding in prior["local_builds"].items()
}
for module, binding in prior["input_bindings"].items():
    inputs[module] = verify_old(module, binding, binding["commits"])

for commit, scope, module, tag in SUPPLIERS:
    desk = TREES / "codex-desk"
    supplier = desk / "research/git_codex" / scope
    source = supplier / "source" / f"{module}.lean"
    obj = supplier / "objects" / f"{module}.olean"
    build = supplier / "build" / f"{module}-{tag}.json"
    for file in (source, build):
        git_bytes(commit, file.relative_to(desk), file)
    require(resolve(module).resolve() == obj.resolve(), f"Shadowed native supplier {module}")
    inputs[module] = {**receipt(build, source, obj), "commits": [commit]}

print(f"SOURCE PINS PASS — {len(inputs)} bound input modules")
if "--inputs-only" in sys.argv:
    raise SystemExit(0)

scope = (
    "H3MiddleRoomsRaw", "H3MiddleRooms", "H3OriginalMiddleEdges", "H3MiddleIntervals",
    "H3MiddleDiskAdmission", "H3MiddleSheetTubes", "H3MiddleCornerAlignment",
    "H3OriginalMiddleTubes", "H3MiddleTubeReadouts", "H3MiddleEdgeSafety",
)
local = {}
for module in scope:
    source = ROOT / "source" / f"{module}.lean"
    obj = ROOT / "objects" / f"{module}.olean"
    build = sorted((ROOT / "build").glob(f"{module}-*.json"))[-1]
    require(resolve(module) == obj, f"Shadowed local object {module}")
    local[module] = receipt(build, source, obj, local=True)

log = Path(local["H3MiddleEdgeSafety"]["receipt"]).with_suffix(".log").read_text().splitlines()
marks = [line for line in log if line.startswith("AUDIT PASS")]
require(len(marks) == 1, "Absent or ambiguous Lean audit result")
actual = {}
providers = set()
for line in log:
    if line.startswith("PROVIDER "):
        _, module, path = line.split(maxsplit=2)
        require(Path(path).resolve() == resolve(module).resolve() ==
                Path(inputs[module]["resolved_olean"]).resolve(), f"Different compiler provider: {module}")
        providers.add(module)
    if line.startswith("IMPORT_MODULE "):
        module = line.split()[1]
        actual[module] = str(resolve(module))

required = {"H3Target", "H3OriginalSheetPairRaw", "H3OriginalSheetPair",
            "H3OriginalCornersRaw", "H3ActualCornerOrientation"}
required.update(module for _, _, module, _ in SUPPLIERS)
require(required <= providers, "Missing compiler-resolved providers")
require(len(actual) > len(scope), "Missing compiler import inventory")
summary = {
    "status": "PASS", "base": BASE,
    "official_lean": subprocess.check_output([str(LEAN), "--version"], text=True).strip(),
    "environment_sha256": digest(CONFIG), "audit": marks[0],
    "input_bindings": inputs, "local_builds": local, "checked_imports": len(actual),
    "import_resolution_sha256": hashlib.sha256(
        json.dumps(actual, sort_keys=True).encode()).hexdigest(),
}
(ROOT / "VERIFICATION.json").write_text(json.dumps(summary, indent=2) + "\n")
print(f"BINDING PASS — {len(scope)} local modules, {len(actual)} verified imports")
