#!/usr/bin/env python3
"""Rehash this scope's official receipts and reused actual supplier bindings."""
from pathlib import Path
import datetime, hashlib, json, re, subprocess

scope = Path(__file__).resolve().parents[1]
base = scope.parent
repo = base.parents[1]
def digest(p):
    return hashlib.sha256(Path(p).read_bytes()).hexdigest()
def read(p):
    return json.loads(Path(p).read_text())
config = read(scope / "environment/environment.json")
additions = read(scope / "environment/dependency_additions.json")
parent = scope / "environment/parent_environment.json"
assert digest(parent) == additions["parent_sha256"]
assert digest(additions["parent"]) == digest(parent)
pconfig = read(parent)
assert config["LEAN_PATH"].split(":") == additions["unique_prefixes_added"] + pconfig["LEAN_PATH"].split(":")
assert config["explicit_module_aliases"] == pconfig["explicit_module_aliases"]
assert digest(scope / "environment/build.py") == digest(Path(additions["parent"]).parent / "build.py")
version = subprocess.check_output([config["lean"], "--version"], text=True).strip()
assert "version 4.35.0," in version

final_names = ["SupportedSourceCoreTarget-001", "SourceCoreGeometryCore-002", "SupportedSourceCoreMain-001", "AuditSupportedSourceCore-001"]
def verify_receipt(receipt, own=False):
    d = read(receipt)
    assert d["exit_code"] == 0 and not d.get("timed_out") and not d.get("watchdog_reason") and not d.get("error")
    module = d["module"]
    target_scope = Path(d["cwd"])
    source = target_scope / "source" / (module + ".lean")
    current_env = target_scope / "environment/environment.json"
    checks = {
        "source_current": digest(source) == d["source_sha256"] == d["source_sha256_after"],
        "snapshot": digest(d["source_snapshot"]) == d["source_sha256"] == d["source_snapshot_sha256"],
        "environment_current": digest(current_env) == d["environment_sha256"] == d["environment_sha256_after"],
        "environment_archive": digest(d["environment_snapshot"]) == d["environment_sha256"],
        "wrapper": digest(target_scope / "environment/build.py") == d["wrapper_sha256"],
        "log": digest(d["log_path"]) == d["log_sha256"],
        "object": digest(d["olean_path"]) == d["olean_sha256"],
        "no_errors_warnings": not re.search(r"(?:warning:|error:)", Path(d["log_path"]).read_text()),
        "no_placeholder_or_forbidden_source": not re.search(r"\b(?:sorry|admit|sorryAx|axiom|unsafe|partial|implementedBy)\b", source.read_text()),
    }
    if not all(checks.values()):
        raise AssertionError((str(receipt), checks))
    if own:
        assert target_scope == scope
    loaded = next((Path(p) / (module + ".olean") for p in config["LEAN_PATH"].split(":") if (Path(p) / (module + ".olean")).is_file()), None)
    assert loaded is not None and loaded.resolve() == Path(d["olean_path"]).resolve()
    return {"module": module, "scope": target_scope.name, "receipt": str(receipt), "receipt_sha256": digest(receipt), "source_sha256": digest(source), "loaded_object_sha256": digest(loaded), "checks": checks}

final = [verify_receipt(scope / "build" / (n + ".json"), own=True) for n in final_names]
raw_name = "research/git_codex/actual_supported_source_core_control/source/SupportedSourceCoreTarget.lean"
raw = subprocess.check_output(["git", "show", "a68e5f101:" + raw_name], cwd=repo)
assert raw == (scope / "source/SupportedSourceCoreTarget.lean").read_bytes()
audit = (scope / "build/AuditSupportedSourceCore-001.log").read_text()
m = re.search(r"ALL (\d+) private (\d+) generated (\d+) CLOSURE (\d+) STD3", audit)
assert m and len(re.findall(r"^SUPPLIED ", audit, re.M)) == 1
assert "STD3 #[propext, Classical.choice, Quot.sound]" in audit
supplier_specs = [
    ("actual_original_open_plumbing_neighborhood", "JointCellInteriorCore"),
    ("actual_original_open_plumbing_neighborhood", "JointInteriorSourceCore"),
    ("actual_original_finite_disjoint_attaching_collars", "OriginalBranchGeometryCore"),
    ("actual_original_attaching_two_sided_collar", "CollarRadialParameterCore"),
    ("actual_original_foot_cell_intersection", "FootCircleParameterCore"),
    ("actual_original_supported_overlap_localization", "SupportedOverlapTarget"),
    ("actual_supported_cross_overlap_scaling", "SupportedCrossOverlapScalingTarget"),
]
suppliers = []
for s, mod in supplier_specs:
    candidates = sorted((base / s / "build").glob(mod + "-*.json"), reverse=True)
    receipt = next(p for p in candidates if read(p)["exit_code"] == 0)
    suppliers.append(verify_receipt(receipt))

result = {
    "task": "CX-SUPPORTED-SOURCE-CORE-CONTROL",
    "status": "AUTHOR_VERIFIED_ACTUAL_ORIGINAL_CORE_COVER_AND_OVERLAP_SOURCE_INTERIOR",
    "verified_at": datetime.datetime.now(datetime.timezone.utc).isoformat(),
    "lean_version": version,
    "raw_freeze_commit": "a68e5f101",
    "raw_unchanged_since_freeze": True,
    "raw_sha256": hashlib.sha256(raw).hexdigest(),
    "owned_declarations": int(m[1]), "private_declarations": int(m[2]), "generated_declarations": int(m[3]),
    "actual_consumer_proof_closure": int(m[4]),
    "allowed_axioms": ["propext", "Classical.choice", "Quot.sound"],
    "literal_raw_types": 1,
    "required_actual_suppliers": len(re.findall(r"^USES ", audit, re.M)),
    "final_builds": final,
    "source_bound_actual_suppliers": suppliers,
    "environment_additions": additions,
    "inherited_provider_order_and_aliases_preserved": True,
    "inputs": "SAME actual D/B/H/Lold/Cx/Q/P/RC/RO/E/Cs plus old WholeSourceRecognition J ONLY",
    "original_core_literal": "cap image S union g image C",
    "literal_original_core_cover_by_actual_residual_images_or_joint_cell_INTERIORS": True,
    "actual_original_source_open_feet_and_preimages_reused": True,
    "actual_supported_endpoint_residual_ZERO_image_cover": True,
    "actual_residual_zero_sources_in_Cs_NEW_common_min_domain": True,
    "actual_zero_values_on_correct_original_S_or_C": True,
    "every_true_Cs_tube_CLOSED_cell_overlap_first_source_in_INTERIOR_original_S_or_C": True,
    "actual_overlap_source_proof": "Cs.localization.recovered q; branch_cell_eq; actual recovered cell iff cut<=0; room.radial_pos and Circle norm; original closed branch foot; J.cap/opposing_feet_interior ALL6",
    "correct_branch_family_tags_all_six": True,
    "empty_families_supported": True,
    "local_self_f_equals_g_whole_source_substitution_used": False,
    "successful_cover_or_original_membership_premise_assumed": False,
    "full_normal_zero_preimage_characterization_claimed": False,
    "whole_U_homotopy_or_SDR_claimed": False,
    "independent_semantic_review": "pending",
    "root_next": "Separate H1 gluing and actual outer-only source clip application; original adapter/full global SDR and ledger remain parent-owned.",
    "original_freedman4d_theorem_proved": False,

}
assert result["required_actual_suppliers"] == 46
(scope / "VERIFICATION.json").write_text(json.dumps(result, indent=2) + "\n")
print("VERIFIED", result["owned_declarations"], "owned", result["generated_declarations"], "generated", result["actual_consumer_proof_closure"], "closure", result["required_actual_suppliers"], "suppliers", len(final), "clean receipts", len(suppliers), "reused source-bound modules")
