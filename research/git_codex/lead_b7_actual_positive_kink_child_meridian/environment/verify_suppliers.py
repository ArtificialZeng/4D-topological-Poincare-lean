#!/usr/bin/env python3
"""Verify the resolved original suppliers against official receipts and accepted snapshots."""

import hashlib
import json
from pathlib import Path
import subprocess

scope = Path(__file__).resolve().parent.parent
env = json.loads((scope / "environment/environment.json").read_text())
worktrees = scope.parents[2]
other = worktrees.parent / "codex-4/research/git_codex"
dirs = [Path(p) for p in env["LEAN_PATH"].split(":")]

suppliers = [
    (worktrees.parent / "claude-q/research/git_claude/actual_stage_negative_corner", None, [
        "StageNegativeCorner-001"]),
    (scope.parent / "lead_b7_actual_child_root_core_inclusion", "5dfd589c14", [
        "B7ChildRootCoreGeometry-001", "B7ChildCoreRay-001", "B7ChildMarkedMeridian-001",
        "B7ChildRootCoreExactTypes-001", "B7ChildRootCoreAudit-002"]),
    (worktrees.parent / "claude-q/research/git_claude/actual_low_spine_complement_pi1", "a20ff8a92a", [
        "LowSpineCollar-001"]),
    (worktrees.parent / "codex-3/research/git_codex/lead_row4_b7a", "1cca3d4883", [
        "B7ATree-001", "B7AMap-001", "B7ASpines-001"]),
    (worktrees.parent / "codex-desk/research/git_codex/lead_b7_topological_subtower", "ae9997fc01", [
        "B7TopologicalSubTower-002"]),
    (worktrees.parent / "claude-q/research/git_claude/lead_thm51_rows34", "359776b58d", [
        "R34Instances-002"]),
    (scope.parent / "lead_b7_actual_restricted_roof_port_persistence", "1cbd78b7f1", [
        "B7RestrictedRightComparison-001", "B7RestrictedPersistenceAudit-001",
        "B7RestrictedPortPersistence-001", "B7AnnularLongitudeLift-001"]),
    (scope.parent / "lead_b7_actual_restricted_roof_port_pushout", "d231fb0625", [
        "B7PortPathTransport-001", "B7RestrictedPortAudit-001", "B7RestrictedPortCompare-001",
        "B7RestrictedPortConnected-001", "B7RestrictedPortMarked-001", "B7RestrictedPortOld-001",
        "B7RestrictedPortStep-001", "B7RestrictedPortWhisker-001"]),
    (other / "lead_b7_roof_actual_left_port_longitude", "ce2ec4149e", [
        "B7ActualLeftLongitudeStep-001", "B7ActualParentLongitude-001", "B7ActualParentLongitudeRead-001"]),
    (other / "lead_b7_roof_actual_child_torus_null", "98a59b7a8a", [
        "B7ActualChildTorusStep-001", "B7ActualChildTorusNull-001", "B7ActualStepQuotient-001"]),
    (scope.parent / "lead_b7_actual_restricted_roof_annular_access", "feb7fd0eaf", [
        "B7AnnularPathDetour-001", "B7AnnularCornerFree-001", "B7AnnularRooms-001",
        "B7AnnularRootPaths-001", "B7AnnularLegs-001", "B7AnnularOldRadial-001",
        "B7AnnularRoofComparison-001", "B7AnnularAccessAudit-001"]),
    (scope.parent / "lead_b7_actual_restricted_roof_open_cover", "fcf187d69f", [
        "B7RestrictedRoofData-001", "B7RestrictedRoofTrace-001", "B7RestrictedRoofCover-001",
        "B7RestrictedRoofMotion-001", "B7RestrictedRoofRetractions-001", "B7RestrictedRoofPhase-001",
        "B7RestrictedRoofWhiskers-001", "B7RestrictedRoofRelative-001", "B7RestrictedRoofAudit-001"]),
    (worktrees.parent / "integration/research/git_codex/lead_b7_actual_outside_rim_paths", "6d8af1eaa5", [
        "B7OutsideMarkedPaths-002", "B7OutsidePuncturedDisk-003", "B7OutsideRadialPush-002",
        "AuditB7OutsideRimPaths-001"]),
    (other / "lead_b7_actual_positive_root_face_adjunction", "a134b0dcbc", [
        "B7PositiveBoundaryAdjunction-002", "B7RoofPositiveFaceAdjunction-001",
        "B7SignedRimCylinder-002"]),
    (scope.parent / "lead_b7_actual_whole_exterior_roof", "6c114ce8f5", [
        "B7WholeExteriorRay-001", "B7WholeExteriorOverlap-001", "B7WholeExteriorRoof-001",
        "B7WholeExteriorPieces-001", "B7WholeExteriorAudit-001"]),
    (other / "lead_b7_roof_vankampen_cover", "9b27dbec55", [
        "B7RoofCoverTarget-001", "B7RoofCoverGeometry-001", "B7RoofOpenCover-001",
        "B7RoofCoverPasting-001", "B7RoofStripMotion-001", "B7RoofPatchMotion-001",
        "B7RoofCoverRetractions-001", "B7RoofCoverConnected-001", "B7RoofVanKampen-001"]),
    (scope.parent / "lead_b7_theorem42_actual_topological_placement", "68a2a7787e", [
        "B7Theorem42ActualPieces-001", "B7Theorem42ActualPlacement-001"]),
    (scope.parent / "lead_b7_root_block_thinning", "9750ee5c06", [
        "B7CylinderMotion-001", "B7RootBoundary-001", "B7RootMotion-002",
        "B7RootThinning-002", "B7RootOverlap-002"]),
    (other / "lead_b7_root_complement_roof", "5bea4b68bf", [
        "B7RoofTarget-001", "B7RoofDeformation-001", "B7ActualRoofRead-001"]),
    (scope.parent / "lead_b7_actual_compressed_child_exterior", "c134da166e", [
        "B7ExteriorCharts-001", "B7ExteriorShell-001", "B7ExteriorRadial-001",
        "B7ExteriorVanKampen-001", "B7ExteriorComparison-001", "B7ExteriorRetractionAudit-002"]),
    (other / "lead_b7_adjusted_child_family", "255a3539e9", [
        "B7AdjustedChild-001", "B7AdjustedChildFamily-001"]),
    (other / "lead_b7_actual_upper_access", None, ["B7UpperAccessTarget-001", "B7UpperGeometry-001", "B7ActualUpperAccess-001"]),
    (scope.parent / "lead_b7_parent_boundary_collars", "a5e840d428", ["B7ParentPatches-001"]),
]

def digest(data):
    return hashlib.sha256(data).hexdigest()

def file_hash(path):
    return digest(path.read_bytes())

bindings = []
for directory, integration, attempts in suppliers:
    for attempt in attempts:
        receipt_path = directory / "build" / (attempt + ".json")
        snapshot = directory / "build" / (attempt + ".source.lean.txt")
        receipt = json.loads(receipt_path.read_text())
        module = receipt["module"]
        source = directory / "source" / (module + ".lean")
        obj = next(d / (module + ".olean") for d in dirs if (d / (module + ".olean")).is_file())
        assert receipt["exit_code"] == 0, attempt
        if "watchdog_kill" in receipt:
            assert receipt["watchdog_kill"] is None, attempt
        else:
            assert receipt["watchdog_reason"] is None and not receipt["timed_out"], attempt
        assert Path(receipt["olean_path"]).resolve() == obj.resolve(), attempt
        assert file_hash(obj) == receipt["olean_sha256"], attempt
        assert file_hash(source) == file_hash(snapshot) == receipt["source_sha256"], attempt
        assert receipt["source_sha256_after"] == receipt["source_sha256"], attempt
        if integration is not None:
            git_dir = directory.relative_to(directory.parents[2])
            accepted = subprocess.check_output(
                ["git", "show", f"{integration}:{git_dir}/build/{snapshot.name}"], cwd=scope)
            assert digest(accepted) == receipt["source_sha256"], attempt
        bindings.append(dict(module=module, integration=integration, receipt=str(receipt_path),
            source=str(source), source_sha256=file_hash(source), olean=str(obj),
            olean_sha256=file_hash(obj)))
# The zero-kink calibration predates the receipt format above.
obj = next(d / "ZeroKinkCoreComplement.olean" for d in dirs
           if (d / "ZeroKinkCoreComplement.olean").is_file())
source = obj.with_suffix(".lean")
audit = obj.parent / "evidence/verification.json"
record = json.loads(audit.read_text())
freeze = json.loads((obj.parent / "source-freeze.json").read_text())
path = "research/parallel_codex/reembedding_44/ZeroKinkCoreComplement.lean"
assert record["pass"] and record["hashes_unchanged"]
assert file_hash(source) == freeze["sources"][path] == record["sources"][path]
assert record["toolchain"].startswith("Lean (version 4.35.0,")
fresh = Path(record["runs"][0]["command"][-1])
assert record["runs"][0]["exit_code"] == 0 and file_hash(fresh) == file_hash(obj)
bindings.append(dict(module="ZeroKinkCoreComplement", receipt=str(audit),
    source=str(source), source_sha256=file_hash(source), olean=str(obj),
    olean_sha256=file_hash(obj)))
(scope / "environment/supplier-bindings.json").write_text(json.dumps(bindings, indent=2) + "\n")
print(f"Verified {len(bindings)} supplier bindings")
