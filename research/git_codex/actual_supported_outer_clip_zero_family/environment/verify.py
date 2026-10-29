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

final_names = ["SupportedOuterZeroTarget-001", "OuterZeroGeometryCore-002", "SupportedOuterZeroMain-001", "AuditSupportedOuterZero-001"]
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
raw_name = "research/git_codex/actual_supported_outer_clip_zero_family/source/SupportedOuterZeroTarget.lean"
raw = subprocess.check_output(["git", "show", "2d37db490:" + raw_name], cwd=repo)
assert raw == (scope / "source/SupportedOuterZeroTarget.lean").read_bytes()
audit = (scope / "build/AuditSupportedOuterZero-001.log").read_text()
m = re.search(r"ALL (\d+) private (\d+) generated (\d+) CLOSURE (\d+) STD3", audit)
assert m and len(re.findall(r"^SUPPLIED ", audit, re.M)) == 1
assert "STD3 #[propext, Classical.choice, Quot.sound]" in audit
supplier_specs = [
    ("actual_outer_only_source_clip", "OuterOnlyInvariantRoomMain"),
    ("actual_outer_only_source_clip", "OuterOnlyRadialCore"),
    ("actual_supported_source_core_control", "SupportedSourceCoreMain"),
    ("actual_supported_source_core_control", "SourceCoreGeometryCore"),
    ("actual_supported_open_union_homotopy", "SupportedOpenUnionTarget"),
    ("actual_supported_cross_overlap_scaling", "SupportedCrossOverlapScalingTarget"),
    ("actual_residual_family_physical_room", "ResidualFamilyPhysicalTarget"),
]
suppliers = []
for s, mod in supplier_specs:
    candidates = sorted((base / s / "build").glob(mod + "-*.json"), reverse=True)
    receipt = next(p for p in candidates if read(p)["exit_code"] == 0)
    suppliers.append(verify_receipt(receipt))

result = {
    "task": "CX-SUPPORTED-OUTER-CLIP-ZERO-FAMILY",
    "status": "AUTHOR_VERIFIED_ACTUAL_INVARIANT_CALLERS_AND_LOCAL_SECOND_STAGE_ZERO_CLIP",
    "verified_at": datetime.datetime.now(datetime.timezone.utc).isoformat(),
    "lean_version": version,
    "raw_freeze_commit": "2d37db490",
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
    "inputs": "LITERAL positive-radius original closed disks; SAME actual D/B/H/Lold/Cx/Q/P/RC/RO/E/Cs plus old ResidualEmbedded J and WholeSourceRecognition J",
    "source_sets_literal": "S=closedBall0 rc,C=closedBall0 rg; both radii strictly positive",
    "old_outer_invariant_room_producer_actually_applied_to_actual_compact_residuals_and_Cs_bases": True,
    "actual_open_callers_contain_residuals_are_in_parent_bases_and_clip_invariant": True,
    "full_original_disk_in_caller_assumed": False,
    "rho_actual": "half the actual Cs common min radius, positive and bounded above by it",
    "canonical_H1_definitions_reused": ["callerSourceDomain", "callerTubeImage", "supportedOpenUnion"],
    "literal_local_second_stage": "Z(tag,s,p)=Etag(outerOnlyHomotopy familyRadius(tag) (s,p.1),0)",
    "jointly_continuous_on_time_times_actual_caller_product": True,
    "source_clip_stays_in_same_caller_product": True,
    "physical_image_in_same_actual_canonical_tube_and_union": True,
    "start_exact_vertical_endpoint": True,
    "finish_in_literal_original_core_cap_image_S_union_g_image_C": True,
    "actual_same_room_physical_zero_and_physical_native_smooth_used": True,
    "every_zero_original_disk_source_fixed": True,
    "all_stage_times_true_tube_CLOSED_cell_overlap_equal_same_Cx_cell_endpoint_at_one": True,
    "actual_overlap_agreement_proof": "Internal actual source-core factory; overlap_source gives correct original disk; old outer clip fixes disk; SAME Cs.cell_agreement at1",
    "successful_room_invariance_or_source_membership_or_agreement_premise_assumed": False,
    "empty_residuals_supported": True,
    "full_normal_zero_preimage_characterization_claimed": False,
    "global_H2_or_whole_image_SDR_claimed": False,
    "independent_semantic_review": "pending",
    "root_next": "Global H2 open-cover gluing/concatenation and original-only full ledger adapter; H1 author owns global first map.",
    "original_freedman4d_theorem_proved": False,

}
assert result["required_actual_suppliers"] == 45
(scope / "VERIFICATION.json").write_text(json.dumps(result, indent=2) + "\n")
print("VERIFIED", result["owned_declarations"], "owned", result["generated_declarations"], "generated", result["actual_consumer_proof_closure"], "closure", result["required_actual_suppliers"], "suppliers", len(final), "clean receipts", len(suppliers), "reused source-bound modules")
