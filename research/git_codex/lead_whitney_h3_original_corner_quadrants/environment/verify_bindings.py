#!/usr/bin/env python3
"""Bind the original private input packets and the verified local Lean build."""

import hashlib
import json
import subprocess
import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
TREE = ROOT.parents[2]
TREES = TREE.parent
CONFIG = ROOT / "environment/environment.json"
BASE = "38c8e8213a759a21cc8f2260eb536ec7a38fa0f9"
PAIR = "4766ab8a7681ac1169ea78a26a7bc967bb76785f"
PAIR_REL = Path("research/git_codex/lead_whitney_h3_original_sheet_pair")
H3_REL = Path("research/git_claude/lead_h3_design")
H3_REV = "48262886cfb1dff0deef5fab647fa62983453414"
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
pair_root = TREE / PAIR_REL
for commit in (PAIR, BASE):
    git_bytes(commit, PAIR_REL / "VERIFICATION.json", pair_root / "VERIFICATION.json")
pair = json.loads((pair_root / "VERIFICATION.json").read_bytes())
require(pair["status"] == "PASS", "Original sheet-pair gate failed")

inputs = {}
for module, binding in pair["local_bindings"].items():
    source = pair_root / "source" / f"{module}.lean"
    obj = pair_root / "objects" / f"{module}.olean"
    build = Path(binding["receipt"])
    for live in (source, build):
        for commit in (PAIR, BASE):
            git_bytes(commit, PAIR_REL / live.relative_to(pair_root), live)
    if module != "H3SheetPairSafety":
        require(resolve(module).resolve() == obj.resolve(), f"Shadowed pair input {module}")
    evidence = receipt(build, source, obj)
    for tag in ("receipt_sha256", "source_sha256", "object_sha256"):
        require(evidence[tag] == binding[tag], f"Pair manifest mismatch for {module}: {tag}")
    inputs[module] = {**evidence, "commit": PAIR}

for module, binding in pair["supplier_bindings"].items():
    build = Path(binding["receipt"])
    supplier = build.parents[1]
    root = next(p for p in supplier.parents if p.parent == TREES)
    rel = supplier.relative_to(root)
    source = supplier / "source" / f"{module}.lean"
    obj = supplier / "objects" / f"{module}.olean"
    files = [source, build] + ([obj] if binding["object_in_commit"] else [])
    for live in files:
        git_bytes(binding["commit"], rel / live.relative_to(supplier), live)
    require(resolve(module).resolve() == obj.resolve(), f"Shadowed inherited input {module}")
    evidence = receipt(build, source, obj)
    for tag in ("receipt_sha256", "source_sha256", "object_sha256"):
        require(evidence[tag] == binding[tag], f"Inherited manifest mismatch for {module}: {tag}")
    inputs[module] = {**evidence, "commit": binding["commit"]}

r2_root = TREES / "claude-q" / H3_REL
r2_source = r2_root / "source/H3TargetR2.lean"
r2_obj = r2_root / "objects/H3TargetR2.olean"
r2_build = r2_root / "build/H3TargetR2-002.json"
for file in (r2_source, r2_obj, r2_build):
    git_bytes(H3_REV, H3_REL / file.relative_to(r2_root), file)
require(resolve("H3TargetR2").resolve() == r2_obj.resolve(), "Shadowed H3TargetR2")
inputs["H3TargetR2"] = {**receipt(r2_build, r2_source, r2_obj), "commit": H3_REV}

print(f"PRIVATE SOURCE PINS PASS — {len(inputs)} bound input modules")
if "--inputs-only" in sys.argv:
    raise SystemExit(0)

scope_modules = (
    "H3CornerSourceRaw", "H3CornerLocalInverse", "H3CornerSource", "H3CornerChartRaw",
    "H3CornerChart", "H3OriginalCornersRaw", "H3OriginalCorners", "H3CornerNeighborhood",
    "H3OriginalCornersLiteral", "H3CornerOrientedReads", "H3OriginalCornerJets", "H3CornerSafety",
)
local = {}
for module in scope_modules:
    source = ROOT / "source" / f"{module}.lean"
    obj = ROOT / "objects" / f"{module}.olean"
    build = sorted((ROOT / "build").glob(f"{module}-*.json"))[-1]
    require(resolve(module) == obj, f"Shadowed local object {module}")
    local[module] = receipt(build, source, obj, local=True)

log = Path(local["H3CornerSafety"]["receipt"]).with_suffix(".log").read_text().splitlines()
audit_pass = [line for line in log if line.startswith("AUDIT PASS")]
require(len(audit_pass) == 1, "Absent or ambiguous Lean audit result")
verified_imports = {}
for line in log:
    if line.startswith("PROVIDER "):
        _, module, path = line.split(maxsplit=2)
        require(Path(path).resolve() == resolve(module).resolve() ==
                Path(inputs[module]["resolved_olean"]).resolve(), f"Compiler selected different {module}")
    elif line.startswith("IMPORT_MODULE "):
        module = line.split()[1]
        verified_imports[module] = str(resolve(module))

require(len(verified_imports) > len(scope_modules), "Missing actual import inventory")
summary = {"status": "PASS", "base": BASE, "pair_commit": PAIR,
           "official_lean": subprocess.check_output([str(LEAN), "--version"], text=True).strip(),
           "environment_sha256": digest(CONFIG), "audit": audit_pass[0],
           "inputs": inputs, "local_builds": local, "checked_imports": len(verified_imports),
           "import_resolution_sha256": hashlib.sha256(
               json.dumps(verified_imports, sort_keys=True).encode()).hexdigest()}
(ROOT / "VERIFICATION.json").write_text(json.dumps(summary, indent=2) + "\n")
print(f"BINDING PASS — {len(scope_modules)} local modules, {len(verified_imports)} verified imports")
