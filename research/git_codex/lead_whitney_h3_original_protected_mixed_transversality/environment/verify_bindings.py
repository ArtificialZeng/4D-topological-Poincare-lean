#!/usr/bin/env python3
"""Bind the original no-triple lens and actual native fixed-sphere solver."""

import hashlib
from datetime import datetime
import json
import subprocess
import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
TREE = ROOT.parents[2]
TREES = TREE.parent
CONFIG = ROOT / "environment/environment.json"
BASE = "d13fbfca8356eb81f4a8ae184aed2ac65568fcd3"
NO_TRIPLES = "9ff7fcab711444ecd9b2cb237a8c55c89b30432a"
CONTACT = "34239ac7792134567488d5fb28186f7b3f3fb9fd"
FILLING = "8dadf7041f5c405353415c528b0aaa5db7d42284"
NO_TRIPLES_SCOPE = Path("research/git_codex/lead_whitney_h3_original_protected_no_self_triples")
CONTACT_SCOPE = Path("research/git_codex/lead_whitney_h3_original_pasted_selected_sheet_reads")
PUNCTURE_SCOPE = Path("research/git_codex/actual_native_sphere_puncture_chart")
PUNCTURE = "7d69231c31042f24b9f6a08039c44be9ec95009f"
CANONICAL = "5cd80475b99cba34b08b7b1ea4b92894ac3bbfc6"
CROSS = "8f6ce703223a1ee41661ad2972dbd35af1411222"
SUPPLIERS = (
    (CROSS, "codex-4", "actual_cross_finite_open_controls", "CrossFiniteOpenFamily", "001"),
    (CROSS, "codex-4", "actual_cross_finite_open_controls", "CrossFiniteOpenStep", "001"),
    ("6dcc429ce437cdf7c6c2e49c679c974c5305a2ee", "codex-4",
     "actual_cross_finite_open_controls", "CrossFiniteOpenTarget", "001"),
    ("c22282f5b2f9a32520db44a55e9125d5ee4912a4", "codex-desk",
     "actual_generic_master_stability", "GenericMasterStability", "002"),
    ("377f6255421490f63837de65e4644be9e23de37b", "codex-desk",
     "actual_mixed_master_stability", "MixedMasterStability", "001"),
    ("377f6255421490f63837de65e4644be9e23de37b", "codex-desk",
     "actual_mixed_master_stability", "MixedMasterStabilityConsumer", "001"),
    ("c2c54e4d6e3143ad5d7ddaac73b3513a1f25795c", "codex-desk",
     "actual_fixed_sheet_transverse_step", "MixedDerivativeAlgebra", "002"),
    ("034f4284bf30d375cb48ff53a0efe9040d9d2159", "codex-2",
     "actual_immersion_self_pairs", "ActualSelfPairsFinal", "001"),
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
    duration = datetime.fromisoformat(r["finished_at"]) - datetime.fromisoformat(r["started_at"])
    require(0 < duration.total_seconds() <= 241, f"Missing 240-second bound: {path}")
    if local:
        require(json.loads(env.read_bytes())["watchdog"]["timeout_seconds"] == 240 and
                json.loads(env.read_bytes())["watchdog"]["rss_limit_bytes"] == 8 * 1024**3,
                f"Different watchdog: {path}")
        require(r["environment_sha256"] == digest(CONFIG), f"Stale local environment: {path}")
    return {"receipt": str(path), "receipt_sha256": digest(path),
            "source_sha256": r["source_sha256"], "object_sha256": r["olean_sha256"],
            "peak_rss_bytes": peak, "resolved_olean": str(obj)}




require(git("rev-parse", "HEAD").decode().strip() == BASE, "Wrong author base")
old = TREE / NO_TRIPLES_SCOPE
git_bytes(NO_TRIPLES, NO_TRIPLES_SCOPE / "VERIFICATION.json", old / "VERIFICATION.json")
prior = json.loads((old / "VERIFICATION.json").read_bytes())
require(prior["status"] == "PASS" and prior["base"] == BASE and
        prior["filling_source_pin"] == FILLING and prior["contact_source_pin"] == CONTACT,
        "Different accepted no-triples packet")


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
    module: verify_old(module, binding, (NO_TRIPLES,))
    for module, binding in prior["local_builds"].items()
}
for module, binding in prior["input_bindings"].items():
    if module not in {"CanonicalCellSphere", "H3OriginalInteriorLensFillingRaw",
                       "H3OriginalInteriorLensFilling", "H3OriginalLensFillingRaw", "H3OriginalLensFilling",
                      "H3PastedContactGeometry", "H3PastedSelectedSheetReads"}:
        inputs[module] = verify_old(module, binding, binding["commits"])

for commit, worktree, scope, module, tag in SUPPLIERS:
    desk = TREES / worktree
    supplier = desk / "research/git_codex" / scope
    source = supplier / "source" / f"{module}.lean"
    obj = supplier / "objects" / f"{module}.olean"
    build = supplier / "build" / f"{module}-{tag}.json"
    for file in (source, build):
        git_bytes(commit, file.relative_to(desk), file)
    require(resolve(module).resolve() == obj.resolve(), f"Shadowed native supplier {module}")
    inputs[module] = {**receipt(build, source, obj), "commits": [commit]}

# The historical canonical sphere build provides a stable source hash.
# The audited puncture manifest pins its resolved object separately.
puncture_manifest = TREE / PUNCTURE_SCOPE / "VERIFICATION.json"
git_bytes(PUNCTURE, PUNCTURE_SCOPE / "VERIFICATION.json", puncture_manifest)
canonical = next(x for x in json.loads(puncture_manifest.read_bytes())["selected_providers"]
                 if x["module"] == "CanonicalCellSphere")
legacy_tree = TREES / "codex"
canonical_source = Path(canonical["source"])
canonical_receipt = Path(canonical["receipt"])
canonical_object = Path(canonical["first_object"])
for file in (canonical_source, canonical_receipt):
    git_bytes(CANONICAL, file.relative_to(legacy_tree), file)
legacy = json.loads(canonical_receipt.read_bytes())
require(legacy["exit_code"] == 0 and legacy["source_stable"] and
        Path(legacy["command"][0]) == LEAN and
        str(canonical_source) in legacy["command"] and
        Path(legacy["command"][-1]) == canonical_object,
        "Different historical CanonicalCellSphere build")
require(resolve("CanonicalCellSphere").resolve() == canonical_object and
        digest(canonical_source) == legacy["source_sha256"] == legacy["source_sha256_after"] ==
        canonical["source_sha256"] and digest(canonical_receipt) == canonical["receipt_sha256"] and
        digest(canonical_object) == canonical["object_sha256"] and
        digest(Path(canonical["log"])) == canonical["log_sha256"],
        "CanonicalCellSphere source or object drift")
inputs["CanonicalCellSphere"] = {
    "commits": [CANONICAL, PUNCTURE], "source_sha256": canonical["source_sha256"],
    "object_sha256": canonical["object_sha256"], "receipt": str(canonical_receipt),
    "receipt_sha256": canonical["receipt_sha256"], "resolved_olean": str(canonical_object),
    "legacy_limits": canonical["legacy_limits"],
}

# The pinned integrated fill builds used the earlier scoped watchdog receipt format.
integration = TREES / "integration"
fill_specs = (
    ("H3OriginalInteriorLensFillingRaw", "001", "lead_whitney_h3_original_interior_lens_filling", FILLING),
    ("H3OriginalInteriorLensFilling", "002", "lead_whitney_h3_original_interior_lens_filling", FILLING),
    ("H3OriginalLensFillingRaw", "002", "lead_whitney_h3_original_lens_filling", "f01b048d77"),
    ("H3OriginalLensFilling", "002", "lead_whitney_h3_original_lens_filling", "f01b048d77"),
)
for module, tag, scope_name, commit in fill_specs:
    supplier = integration / "research/git_codex" / scope_name
    build = supplier / "build" / f"{module}-{tag}.json"
    source = supplier / "source" / f"{module}.lean"
    obj = supplier / "objects" / f"{module}.olean"
    log = build.with_suffix(".log")
    snapshot = build.with_suffix(".source.lean.txt")
    conf = supplier / "environment/environment.json"
    for path in (source, build, log, snapshot, conf):
        git_bytes(commit, path.relative_to(integration), path)
    r = json.loads(build.read_bytes())
    require(r["mode"] == "official" and r["exit_code"] == 0 and r["guard"] is None and
            r["elapsed_seconds"] <= 240 and 0 < r["peak_rss_bytes"] <= 8 * 1024**3 and
            r["live_rss_samples"] > 0 and Path(r["command"][0]) == LEAN and
            "-DmaxHeartbeats=8000000" in r["command"] and str(source) in r["command"] and
            Path(r["command"][-1]) == obj, f"Different successful fill command {build}")
    require(resolve(module).resolve() == obj.resolve() and
            r["source_sha256"] == r["source_sha256_after"] == digest(source) == digest(snapshot) and
            r["olean_sha256"] == digest(obj) and r["log_sha256"] == digest(log) and
            r["environment_sha256"] == digest(conf), f"Filling source/object drift {build}")
    inputs[module] = {"commits": [commit], "source_sha256": digest(source), "object_sha256": digest(obj),
                      "receipt": str(build), "receipt_sha256": digest(build), "resolved_olean": str(obj)}

contact_scope = integration / CONTACT_SCOPE
contact_manifest = contact_scope / "VERIFICATION.json"
git_bytes(CONTACT, CONTACT_SCOPE / "VERIFICATION.json", contact_manifest)
contact_bindings = json.loads(contact_manifest.read_bytes())["local"]
for module in ("H3PastedContactGeometry", "H3PastedSelectedSheetReads"):
    pin = contact_bindings[module]
    source = contact_scope / "source" / f"{module}.lean"
    build = Path(pin["receipt"])
    obj = Path(pin["effective_olean"])
    log = build.with_suffix(".log")
    snapshot = build.with_suffix(".source.lean.txt")
    conf = contact_scope / "environment/environment.json"
    for path in (source, build, log, snapshot, conf):
        git_bytes(CONTACT, path.relative_to(integration), path)
    r = json.loads(build.read_bytes())
    require(r["mode"] == "official" and r["exit_code"] == 0 and r["guard"] is None and
            r["elapsed_seconds"] <= 240 and 0 < r["peak_rss_bytes"] <= 8 * 1024**3 and
            r["live_rss_samples"] > 0 and Path(r["command"][0]) == LEAN and
            "-DmaxHeartbeats=8000000" in r["command"] and str(source) in r["command"] and
            Path(r["command"][-1]) == obj, f"Different contact build {build}")
    require(resolve(module).resolve() == obj.resolve() and digest(build) == pin["receipt_sha256"] and
            digest(source) == r["source_sha256"] == r["source_sha256_after"] ==
            pin["source_sha256"] == digest(snapshot) and
            r["olean_sha256"] == digest(obj) == pin["olean_sha256"] and
            r["log_sha256"] == digest(log) == pin["log_sha256"] and
            r["environment_sha256"] == digest(conf), f"Contact source/object drift {module}")
    inputs[module] = {"commits": [CONTACT], "source_sha256": digest(source), "object_sha256": digest(obj),
                      "receipt": str(build), "receipt_sha256": digest(build), "resolved_olean": str(obj)}

print(f"SOURCE PINS PASS — {len(inputs)} bound input modules")
if "--inputs-only" in sys.argv:
    raise SystemExit(0)

scope = (
    "H3OriginalMixedRaw", "H3OriginalMixedSphereTransport", "H3OriginalMixedInteriorStep",
    "H3OriginalProtectedMixed", "H3OriginalProtectedMixedAudit",
)
local = {}
for module in scope:
    source = ROOT / "source" / f"{module}.lean"
    obj = ROOT / "objects" / f"{module}.olean"
    build = sorted((ROOT / "build").glob(f"{module}-*.json"))[-1]
    require(resolve(module) == obj, f"Shadowed local object {module}")
    local[module] = receipt(build, source, obj, local=True)

log = Path(local["H3OriginalProtectedMixedAudit"]["receipt"]).with_suffix(".log").read_text().splitlines()
marks = ["AUDIT PASS" + line.split("AUDIT PASS", 1)[1] for line in log if "AUDIT PASS owned=" in line]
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

required = {"H3Target", "H3OriginalProtectedNoSelfTriples", "H3OriginalNoTriplesRaw",
            "H3OriginalTripleLensHomotopy", "H3PastedContactGeometry", "H3PastedSelectedSheetReads",
            "CanonicalCellSphere", "RelativeReplacementComposition"}
required.update(module for _, _, _, module, _ in SUPPLIERS)
require(required <= providers, "Missing compiler-resolved providers")
require(len(actual) > len(scope), "Missing compiler import inventory")
summary = {
    "status": "PASS", "base": BASE, "no_triples_source_pin": NO_TRIPLES, "contact_source_pin": CONTACT,
    "mixed_source_pin": CROSS,
    "filling_source_pin": FILLING,
    "official_lean": subprocess.check_output([str(LEAN), "--version"], text=True).strip(),
    "environment_sha256": digest(CONFIG), "audit": marks[0],
    "input_bindings": inputs, "local_builds": local, "checked_imports": len(actual),
    "import_resolution_sha256": hashlib.sha256(
        json.dumps(actual, sort_keys=True).encode()).hexdigest(),
}
(ROOT / "VERIFICATION.json").write_text(json.dumps(summary, indent=2) + "\n")
print(f"BINDING PASS — {len(scope)} local modules, {len(actual)} verified imports")
