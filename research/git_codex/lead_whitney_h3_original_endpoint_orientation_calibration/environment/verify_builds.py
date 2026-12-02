#!/usr/bin/env python3
"""Verify original H3 original endpoint orientation calibration suppliers and bounded official builds."""
import hashlib
import json
import os
from pathlib import Path
import subprocess

ROOT = Path(__file__).resolve().parents[1]
INTEGRATION = ROOT.parents[2]
TREES = INTEGRATION.parent
CONFIG = ROOT / "environment/environment.json"
CONFIG_DATA = json.loads(CONFIG.read_text())
SUPPLIERS = (
    ("integration", "research/git_codex/lead_whitney_h3_original_upper_seam_sign",
     "H3UpperChartGauge", 1, "922281e42d"),
    ("integration", "research/git_codex/lead_whitney_h3_original_upper_seam_sign",
     "H3OriginalUpperSeamSign", 1, "922281e42d"),
    ("codex-whitney-sheet-pair", "research/git_codex/lead_whitney_h3_original_corner_quadrants",
     "H3CornerChartRaw", 1, "b676a3dccb"),
    ("codex-whitney-sheet-pair", "research/git_codex/lead_whitney_h3_original_corner_orientation",
     "H3AdmittedCharts", 1, "4b22e22432"),
    ("codex-whitney-sheet-pair", "research/git_codex/lead_whitney_h3_original_corner_orientation",
     "H3LiteralReadChanges", 2, "4b22e22432"),
    ("codex-whitney-sheet-pair", "research/git_codex/lead_whitney_h3_original_sheet_pair",
     "H3OriginalSheetPairRaw", 3, "4766ab8a76"),
    ("claude-q", "research/git_claude/lead_h3_design",
     "H3TargetR2", 2, "1cca3d4883"),
    ("codex-2", "research/git_codex/lead_thm51_rows34_r2",
     "R34IntersectionDefs", 1, "359776b58d"),
    ("integration", "research/git_codex/lead_whitney_h3_original_collar_tangent_quotient",
     "H3OriginalCollarTangentQuotient", 1, "7aa8d2d4ed"),
    ("integration", "research/git_codex/lead_whitney_h3_original_collar_tangent_quotient",
     "H3CollarEdgeQuotient", 1, "7aa8d2d4ed"),
    ("integration", "research/git_codex/lead_whitney_h3_original_lower_seam_sign",
     "H3ActualLowerAxis", 1, "19c24d3c4c"),
    ("integration", "research/git_codex/lead_whitney_h3_original_lower_seam_sign",
     "H3LowerSourceTransition", 1, "19c24d3c4c"),
    ("integration", "research/git_codex/lead_whitney_h3_original_lower_seam_sign",
     "H3LowerCornerColumn", 1, "19c24d3c4c"),
    ("codex-desk", "research/git_codex/actual_native_whitney_upper_gauge_block",
     "NativeWhitneyUpperGaugeBlockAlgebra", 4, "9f0d9d2328"),
    ("codex-desk", "research/git_codex/actual_native_whitney_upper_gauge_block",
     "NativeWhitneyUpperGaugeBlockGeometry", 2, "9f0d9d2328"),
    ("codex-desk", "research/git_codex/actual_native_chart_global_sign_bridge",
     "NativeChartGlobalSignBridgeGauge", 2, "9d5728b352"),
    ("codex-desk", "research/git_codex/actual_native_whitney_original_pair_collar_jets",
     "NativeWhitneyOriginalPairCollarJetsTarget", 1, "86beab36cc"),
    ("codex-whitney-sheet-pair", "research/git_codex/lead_whitney_h3_original_corner_orientation",
     "H3ActualCornerOrientation", 1, "4b22e22432"),
    ("integration", "research/git_codex/lead_whitney_h3_original_collar_tangent_quotient",
     "H3CollarTangentCoordinates", 1, "7aa8d2d4ed"),
    ("codex-desk", "research/git_codex/actual_framing_coordinate_naturality",
     "RealLinearNormalForm", 2, "27fcc3452a"),
    ("codex-desk", "research/git_codex/actual_native_whitney_original_corner_column",
     "NativeWhitneyOriginalCornerColumnCore", 2, "194bfec2e4"),
    ("codex-desk", "research/git_codex/actual_native_whitney_original_corner_column",
     "NativeWhitneyOriginalCornerColumnTarget", 1, "467f1eed20"),
    ("codex-desk", "research/git_codex/actual_native_whitney_pure_corner_disk_germ",
     "NativeWhitneyPureCornerDiskGermTarget", 1, "4af2de64b2"),
    ("codex-desk", "research/git_codex/actual_native_whitney_lens_seam_coordinates",
     "NativeWhitneyLensSeamCoordinatesCore", 3, "e7928d4779"),
    ("codex-whitney-sheet-pair", "research/git_codex/lead_whitney_h3_original_corner_quadrants",
     "H3CornerSourceRaw", 1, "b676a3dccb"),
    ("codex-whitney-sheet-pair", "research/git_codex/lead_whitney_h3_original_corner_quadrants",
     "H3CornerSource", 3, "b676a3dccb"),
    ("codex-whitney-sheet-pair", "research/git_codex/lead_whitney_h3_original_corner_orientation",
     "H3CornerDeterminants", 2, "4b22e22432"),
    ("codex-whitney-sheet-pair", "research/git_codex/lead_whitney_h3_original_middle_edge_room",
     "H3OriginalMiddleEdges", 3, "f9f61cf385"),
    ("codex-whitney-sheet-pair", "research/git_codex/lead_whitney_h3_original_native_corner_lens_charts",
     "H3NativeLensCornerPair", 2, "ee5ceda732"),
    ("codex-whitney-sheet-pair", "research/git_codex/lead_whitney_h3_original_native_upper_edge_jet",
     "H3NativeFourPatch", 3, "2331bce9eb"),
)
MODULES = (
    "H3EndpointCornerGauge",
    "H3R2GaugeTransport",
    "H3OriginalR2EndpointCalibration",
    "H3R2SourceSignTransport",
    "H3OriginalPairedUpperOrientation",
    "H3OriginalEndpointCalibrationAudit",
)


def digest(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


def require(condition, message):
    if not condition:
        raise SystemExit(message)


def git_bytes(commit, relative):
    return subprocess.check_output(["git", "-C", str(INTEGRATION), "show", f"{commit}:{relative}"])


def verify(package, module, receipt_path):
    receipt = json.loads(receipt_path.read_bytes())
    source = package / "source" / f"{module}.lean"
    snapshot = receipt_path.with_suffix(".source.lean.txt")
    log = receipt_path.with_suffix(".log")
    obj = package / "objects" / f"{module}.olean"
    require(receipt["exit_code"] == 0 and not receipt.get("guard") and not receipt.get("watchdog_reason"), str(receipt_path))
    require(receipt["command"][0] == CONFIG_DATA["lean"] and str(source) in receipt["command"]
            and receipt["command"][-1] == str(obj), f"Unexpected invocation at {receipt_path}")
    require(digest(source) == digest(snapshot) == receipt["source_sha256"] == receipt["source_sha256_after"],
            f"Source mismatch at {receipt_path}")
    require(digest(obj) == receipt["olean_sha256"], f"Object mismatch at {receipt_path}")
    require(digest(log) == receipt["log_sha256"], f"Log mismatch at {receipt_path}")
    candidates = [
        entry for directory in CONFIG_DATA["LEAN_PATH"].split(":")
        if (entry := Path(directory) / f"{module}.olean").is_file()
    ]
    require(candidates and candidates[0].resolve() == obj.resolve(), f"Wrong loaded object for {module}")
    require(all(digest(path) == receipt["olean_sha256"] for path in candidates), f"Shadowed {module}")
    return {
        "receipt": str(receipt_path),
        "receipt_sha256": digest(receipt_path),
        "source_sha256": receipt["source_sha256"],
        "log_sha256": receipt["log_sha256"],
        "olean_sha256": receipt["olean_sha256"],
        "effective_olean": str(candidates[0]),
    }


suppliers = {}
for tree, scope, module, attempt, commit in SUPPLIERS:
    package = TREES / tree / scope
    receipt_path = package / "build" / f"{module}-{attempt:03d}.json"
    for path in (package / "source" / f"{module}.lean", receipt_path):
        relative = Path(scope) / path.relative_to(package)
        require(path.read_bytes() == git_bytes(commit, relative), f"Commit mismatch {commit}:{relative}")
    suppliers[module] = {"integration_commit": commit, **verify(package, module, receipt_path)}

local = {}
for module in MODULES:
    receipt_path = sorted((ROOT / "build").glob(f"{module}-*.json"))[-1]
    receipt = json.loads(receipt_path.read_bytes())
    require(
        receipt["mode"] == "official" and receipt["live_rss_samples"] > 0
        and 0 < receipt["elapsed_seconds"] <= CONFIG_DATA["max_seconds"]
        and 0 < receipt["peak_rss_bytes"] <= CONFIG_DATA["max_rss_bytes"]
        and f"-DmaxHeartbeats={CONFIG_DATA['max_heartbeats']}" in receipt["command"]
        and receipt["environment_sha256"] == digest(CONFIG),
        f"Bounded invocation mismatch {receipt_path}",
    )
    require("warning:" not in receipt_path.with_suffix(".log").read_text(), f"Warning at {receipt_path}")
    local[module] = verify(ROOT, module, receipt_path)

audit_log = Path(local[MODULES[-1]]["receipt"]).with_suffix(".log").read_text()
audit = [line for line in audit_log.splitlines() if line.startswith("AUDIT PASS")]
require(len(audit) == 1, "Missing final audit pass")
environment = {**os.environ, "LEAN_PATH": CONFIG_DATA["LEAN_PATH"]}
for key in ("LEAN_SRC_PATH", "LEAN_SYSROOT"):
    environment.pop(key, None)
bindings = {}
for module in MODULES:
    source = ROOT / "source" / f"{module}.lean"
    result = subprocess.check_output(
        [CONFIG_DATA["lean"], "--deps", str(source)], env=environment, text=True
    )
    bindings[module] = dict.fromkeys(result.splitlines())
    for name, build in (suppliers | local).items():
        paths = [path for path in bindings[module] if Path(path).name == f"{name}.olean"]
        if paths:
            require(all(Path(path).resolve() == Path(build["effective_olean"]).resolve()
                        for path in paths), f"Compiler binding mismatch for {name} in {module}")
    bindings[module] = {path: digest(Path(path)) for path in bindings[module]}

verification = {
    "environment_sha256": digest(CONFIG),
    "guard_script_sha256": digest(ROOT / "environment/build.py"),
    "suppliers": suppliers,
    "local": local,
    "direct_compiler_bindings": bindings,
    "audit": audit[0],
}
(ROOT / "VERIFICATION.json").write_text(json.dumps(verification, indent=2) + "\n")
print(f"Source binding PASS for {len(suppliers)} suppliers and {len(local)} local builds")
