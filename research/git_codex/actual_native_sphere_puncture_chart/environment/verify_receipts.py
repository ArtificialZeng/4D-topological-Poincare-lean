#!/usr/bin/env python3
"""Bind the existing native stereographic puncture chart build without invoking Lean."""
import datetime
import hashlib
import json
import pathlib
import re
from collections import Counter

root = pathlib.Path(__file__).resolve().parent.parent
config_path = root / "environment/verification_config.json"
environment_path = root / "environment/environment.json"
driver = root / "environment/build.py"

def digest(path):
    return hashlib.sha256(pathlib.Path(path).read_bytes()).hexdigest()

def read(path):
    return json.loads(pathlib.Path(path).read_text())

def path_for(module, extension):
    return pathlib.Path(module.replace(".", "/") + extension)

cfg = read(config_path)
env = read(environment_path)
parent_path = pathlib.Path(cfg["parent_environment"])
parent = read(parent_path)
paths = list(map(pathlib.Path, env["LEAN_PATH"].split(":")))
parent_paths = list(map(pathlib.Path, parent["LEAN_PATH"].split(":")))
builtin_path = pathlib.Path(env["lean"]).parent.parent / "lib/lean"
assert digest(environment_path) == cfg["environment_sha256"] and env["task_id"] == cfg["task"]
assert digest(parent_path) == cfg["parent_environment_sha256"]
assert env["parent_environment"] == {"path": str(parent_path), "sha256": digest(parent_path)}
assert paths == [root / "objects", root / "source", *parent_paths]
assert env["entire_parent_preserved"] and env["absent_module_preflight"] and not env["explicit_after_parent_paths"]
assert env["lean"] == parent["lean"] and digest(env["lean"]) == cfg["lean_binary_sha256"]
assert env["watchdog"] == parent["watchdog"]
assert env["watchdog"]["timeout_seconds"] == 240 and env["watchdog"]["rss_limit_bytes"] == 8589934592
assert env["explicit_module_aliases"] == parent["explicit_module_aliases"]
assert env["compatibility_overlay_sha256"] == parent["compatibility_overlay_sha256"]
assert digest(driver) == cfg["driver_sha256"]

def first_object(module, search=paths):
    relative = path_for(module, ".olean")
    return next(p / relative for p in [*search, builtin_path] if (p / relative).is_file())

for alias, record in env["explicit_module_aliases"].items():
    obj = first_object(alias)
    assert obj == first_object(alias, parent_paths)
    assert digest(obj) == record["sha256"] == digest(record["original_object"])

def read_attempt(receipt):
    d = read(receipt)
    module = d["module"]
    s = root / "source" / path_for(module, ".lean")
    o = root / "objects" / path_for(module, ".olean")
    assert d["cwd"] == str(root) and pathlib.Path(d["environment"]) == environment_path
    assert d["command"] == [env["lean"], "-DautoImplicit=false", "-DmaxHeartbeats=8000000",
                            "--root=" + str(root / "source"), str(s), "-o", str(o)]
    assert d["wrapper_sha256"] == cfg["driver_sha256"]
    snap = pathlib.Path(d["source_snapshot"])
    log_path = pathlib.Path(d["log_path"])
    env_snap = pathlib.Path(d["environment_snapshot"])
    assert snap.parent == log_path.parent == root / "build"
    assert env_snap.parent == root / "environment/archive"
    assert digest(snap) == d["source_snapshot_sha256"] == d["source_sha256"]
    assert digest(log_path) == d["log_sha256"]
    assert digest(env_snap) == d["environment_sha256"] == d["environment_sha256_after"] == cfg["environment_sha256"]
    log = log_path.read_text()
    return {
        "module": module, "receipt": str(receipt), "receipt_sha256": digest(receipt),
        "source": str(s), "source_sha256": d["source_sha256"], "source_sha256_after": d["source_sha256_after"],
        "source_snapshot": str(snap), "source_snapshot_sha256": d["source_snapshot_sha256"],
        "log": str(log_path), "log_sha256": d["log_sha256"],
        "warnings": len(re.findall(r"^(?:.*:\d+:\d+:\s*)?warning:", log, re.M)),
        "environment_snapshot": str(env_snap), "historical_environment_sha256": digest(env_snap),
        "wrapper_sha256": d["wrapper_sha256"],
        "exit_code": d["exit_code"], "raw_exit_code": d["raw_exit_code"],
        "watchdog_reason": d["watchdog_reason"], "timed_out": d["timed_out"],
        "peak_rss_bytes": d["peak_rss_bytes"], "started_at": d["started_at"], "finished_at": d["finished_at"],
        "source_changed_during_build": d["source_sha256"] != d["source_sha256_after"],
        "first_object": str(o), "object_sha256": d.get("olean_sha256"),
        "receipt_object_path": d.get("olean_path"), "error": d.get("error"),
    }

def require_terminal_current(row):
    module = row["module"]
    assert row["exit_code"] == row["raw_exit_code"] == 0
    assert row["error"] is None and not row["watchdog_reason"] and not row["timed_out"]
    assert row["peak_rss_bytes"] < env["watchdog"]["rss_limit_bytes"]
    assert digest(row["source"]) == row["source_sha256"] == row["source_sha256_after"]
    assert str(first_object(module)) == row["first_object"] == row["receipt_object_path"]
    assert digest(row["first_object"]) == row["object_sha256"]
    assert row["warnings"] == 0
    assert not re.search(r"^.*(?:error:|sorryAx)", pathlib.Path(row["log"]).read_text(), re.M)
    return row

attempt_map = {}
for q in sorted((root / "build").glob("*.json")):
    if re.fullmatch(r"[A-Za-z][A-Za-z0-9_]*-\d{3,}\.json", q.name):
        row = read_attempt(q)
        assert q.stem.startswith(row["module"] + "-")
        attempt_map[q.stem] = row
expected_math = {stem + suffix for stem in cfg["contracts"] for suffix in ("Target", "Literal", "Core")}
owned = [*cfg["owned_final_attempts"]]
assert set(owned) == expected_math | {cfg["gate"]} and len(owned) == 4
assert {p.stem for p in (root / "source").glob("*.lean")} == set(owned)
assert {a["module"] for a in attempt_map.values()} == set(owned)
for m in owned:
    assert all(not (p / path_for(m, ext)).is_file() for p in [*parent_paths, builtin_path]
               for ext in (".lean", ".olean", ".olean.private", ".olean.server"))
accepted = {m: require_terminal_current(attempt_map[f"{m}-{attempt}"])
            for m, attempt in cfg["owned_final_attempts"].items()}
assert set(cfg["raw_freezes"]) == {stem + suffix for stem in cfg["contracts"] for suffix in ("Target", "Literal")}
for m, pin in cfg["raw_freezes"].items():
    assert all(accepted[m][k] == pin[k] for k in ("source_sha256", "object_sha256", "receipt", "receipt_sha256")), m

def source(module):
    return pathlib.Path(accepted[module]["source"]).read_text()

def split_after(code, needle):
    assert code.count(needle) == 1, needle
    return code.split(needle, 1)[1]

def compact(code):
    return re.sub(r"\s+", "", code)

literal_checks = {}
for stem, contract in cfg["contracts"].items():
    raw, literal, iff = (contract[k] for k in ("target", "literal", "iff"))
    raw_body = split_after(source(stem + "Target"), f"def {raw} : Prop :=").split("\nend ", 1)[0]
    literal_body = split_after(source(stem + "Literal"), f"def {literal} : Prop :=")
    body, proof = literal_body.split(f"\ntheorem {iff} :", 1)
    assert compact(raw_body) == compact(body), stem
    assert compact(proof).startswith(f"{raw}↔{literal}:=Iff.rfl"), stem
    literal_checks[stem] = {
        "target": raw, "literal": literal, "compiled_iff": iff,
        "raw_and_full_literal_body_sha256_whitespace_removed": hashlib.sha256(compact(body).encode()).hexdigest(),
        "frozen_literal_receipt": accepted[stem + "Literal"]["receipt"],
    }

direct_imports = {}
for module in owned:
    code = source(module)
    imports = re.findall(r"^(?:public )?import ([A-Za-z0-9_.]+)$", code, re.M)
    assert imports, module
    direct_imports[module] = {i: str(first_object(i)) for i in imports}
    for i in imports:
        if i not in accepted:
            assert first_object(i) == first_object(i, parent_paths)
    code = re.sub(r"/-.*?-/", "", code, flags=re.S)
    code = re.sub(r"--[^\n]*|#print axioms[^\n]*|\x22[^\x22]*\x22", "", code)
    assert not re.search(r"\b(?:sorry|admit|sorryAx|axiom|unsafe|partial|implemented_by)\b", code), module

preflight_path = root / "environment/preflight.json"
assert digest(preflight_path) == cfg["preflight_sha256"]
preflight = read(preflight_path)
assert preflight["entire_parent_preserved"] and preflight["original_guards_preserved"]
assert preflight["new_module_absence_check_required_before_first_compile"]

parent_vpath = pathlib.Path(cfg["parent_verification"])
assert parent_vpath == parent_path.parent.parent / "VERIFICATION.json"
assert digest(parent_vpath) == cfg["parent_verification_sha256"] == preflight["parent_verification_sha256"]
pv = read(parent_vpath)
assert pv["environment_sha256"] == cfg["parent_environment_sha256"]
assert pv["original_full_whiskered_labels_or_group_ring_sum_proved"] and not pv["original_theorem_complete"]
assert len(pv["accepted"]) == 24

def check_inherited(row):
    m = row["module"]
    receipt = read(row["receipt"])
    assert digest(row["receipt"]) == row["receipt_sha256"]
    assert receipt["module"] == m and receipt["exit_code"] == receipt["raw_exit_code"] == 0
    assert not receipt["watchdog_reason"] and not receipt["timed_out"]
    assert digest(row["source"]) == row["source_sha256"] == receipt["source_sha256"] == receipt["source_sha256_after"]
    obj = first_object(m)
    assert obj == first_object(m, parent_paths) == pathlib.Path(row["first_object"])
    assert str(obj) == receipt["olean_path"]
    assert digest(obj) == row["object_sha256"] == receipt["olean_sha256"]
    assert digest(receipt["source_snapshot"]) == receipt["source_snapshot_sha256"] == row["source_sha256"]
    assert digest(receipt["log_path"]) == receipt["log_sha256"]
    assert digest(receipt["environment_snapshot"]) == receipt["environment_sha256"] == receipt["environment_sha256_after"]
    return {**row, "source_snapshot": receipt["source_snapshot"], "log": receipt["log_path"],
            "log_sha256": receipt["log_sha256"], "environment_snapshot": receipt["environment_snapshot"],
            "historical_environment_sha256": receipt["environment_sha256"],
            "historical_driver_sha256": receipt["wrapper_sha256"],
            "rebuilt_in_this_scope": False}

parent_rows = {a["module"]: check_inherited(a) for a in pv["accepted"]}
parent_history = {
    "verification": str(parent_vpath), "verification_sha256": digest(parent_vpath),
    "status": pv["status"], "accepted_current_source_object_log_receipt_checks": len(parent_rows),
    "official_compiler_calls": pv["official_compiler_calls"],
    "official_mathematical_and_gate_calls": pv["official_mathematical_and_gate_calls"],
    "official_diagnostic_calls": pv["official_diagnostic_calls"], "failed_attempts": pv["failed_attempts"],
    "guard_hits": pv["guard_hits"], "historical_warnings": pv["historical_warnings"],
    "diagnostic_remains_excluded": pv["diagnostic_only"]["excluded_from_mathematical_imports_and_counts"],
    "not_new_compiler_calls": True,
}
assert (parent_history["official_compiler_calls"], parent_history["failed_attempts"], parent_history["guard_hits"]) == (
    preflight["parent_official_calls"], preflight["parent_failed_calls"], 0)
libraries = {}
for m, row in cfg["selected_library_pins"].items():
    assert first_object(m) == first_object(m, parent_paths) == pathlib.Path(row["first_object"])
    assert digest(row["first_object"]) == row["object_sha256"] and digest(row["source"]) == row["source_sha256"]
    libraries[m] = {"module": m, **row}

legacy = cfg["legacy_atlas_pin"]
assert first_object(legacy["module"]) == first_object(legacy["module"], parent_paths) == pathlib.Path(legacy["first_object"])
for field, hash_field in (("source", "source_sha256"), ("first_object", "object_sha256"),
                          ("receipt", "receipt_sha256"), ("log", "log_sha256")):
    assert digest(legacy[field]) == legacy[hash_field]
legacy_receipt = read(legacy["receipt"])
assert legacy_receipt["exit_code"] == 0 and legacy_receipt["source_stable"]
assert legacy_receipt["source_sha256"] == legacy_receipt["source_sha256_after"] == legacy["source_sha256"]
assert legacy_receipt["command"][-3:] == [legacy["source"], "-o", legacy["first_object"]]
assert not any(k in legacy_receipt for k in ("olean_sha256", "object_sha256", "source_snapshot",
                                               "log_sha256", "environment_snapshot", "wrapper_sha256"))
legacy = {**legacy, "rebuilt_in_this_scope": False, "legacy_limits": [
    "Historical 004 successful receipt has exact source digest and command source/object paths.",
    "No historical object digest, immutable source/environment snapshot, log digest or driver digest.",
    "Current actual first object and retained old log are pinned independently without claiming historical equivalence."]}

gate = accepted[cfg["gate"]]
log = pathlib.Path(gate["log"]).read_text()
std = ["propext", "Classical.choice", "Quot.sound"]
gate_code = source(cfg["gate"])
assert "unless seen.contains n do throwError" in gate_code
assert "ci.isAxiom || ci.isUnsafe || ci.isPartial" in gate_code
assert "Lean.Compiler.getImplementedBy? env n" in gate_code
assert "let mut stack := if phase == 0 then" in gate_code
assert "if phase == 0 then #[producer]" in gate_code

summary = re.findall(r"^ALL (\d+) private (\d+) generated (\d+) CLOSURE (\d+) SUPPLIERS (\d+) EXACT_TARGETS (\d+) LITERALS (\d+) STD3 #\[propext, Classical.choice, Quot.sound\]$", log, re.M)
assert len(summary) == 1
num, private, generated, closure, suppliers_count, targets, literals = map(int, summary[0])
assert (suppliers_count, targets, literals) == (10, 1, 1)
main_closures = re.findall(r"^MAIN_CLOSURE (\d+)$", log, re.M)
assert len(main_closures) == 1 and 0 < int(main_closures[0]) <= closure
audit_rows = re.findall(r"^AUDIT (\S+) (\S+) #\[(.*?)\]$", log, re.M)
assert len(audit_rows) == len({n for _, n, _ in audit_rows}) == num
assert set(Counter(m for m, _, _ in audit_rows)) == set(owned)
assert sum(n.startswith("_private.") for _, n, _ in audit_rows) == private
assert all(set(a.split(", ") if a else []).issubset(std) for _, _, a in audit_rows)
assert log.splitlines().count("ACTUAL_NATIVE_SPHERE_PUNCTURE_EXACT_POLE_WHOLE_COMPLEX_PLANE_SMOOTH_INVERSE_NATIVE_RANK") == 1
overrides = re.findall(r"^INHERITED_CORE_IMPLEMENTATION (\S+) (\S+)$", log, re.M)
allowed_overrides = {"Lean.Name.anonymous", "Lean.Name.str", "Nat.repr", "List.attachWith", "Array.foldlM"}
assert len(overrides) == len({n for n, _ in overrides}) and {n for n, _ in overrides} <= allowed_overrides

ns = "Poincare4D.ActualNativeSpherePunctureChart."
for tag, fields in (("SUPPLIED", ("supplier", "target")),
                    ("LITERAL", ("literal_supplier", "literal")),
                    ("CONTRACT", ("iff", "target", "literal"))):
    rows = [tuple(line.split()[1:]) for line in log.splitlines() if line.startswith(tag + " ")]
    assert len(rows) == len(set(rows)) == 1
    assert set(rows) == {tuple(ns + c[k] for k in fields) for c in cfg["contracts"].values()}, tag

uses = re.findall(r"^USES (\S+)$", log, re.M)
provider_rows = re.findall(r"^PROVIDER (\S+) (\S+)$", log, re.M)
assert len(provider_rows) == len(uses) == len(set(uses)) == suppliers_count
assert {name for _, name in provider_rows} == set(uses)
assert set(provider_rows) == {
    (m, name) for m, names in cfg["expected_main_suppliers"].items() for name in names}
assert {m for m, _ in provider_rows} == {legacy["module"], *libraries}
assert "OriginalGroupLabelMain" not in dict(provider_rows)

attempts = [{**row, "accepted_current": row is accepted[row["module"]]} for row in attempt_map.values()]
v = {
    "status": "AUTHOR_COMPILED_SOURCE_BOUND_STD3_NATIVE_SPHERE_PUNCTURE_CHART_LEAF_ONLY",
    "task": cfg["task"], "at": datetime.datetime.now(datetime.timezone.utc).isoformat(),
    "accepted": list(accepted.values()), "accepted_mathematical_modules": len(expected_math), "accepted_gate_modules": 1,
    "owned": num, "private": private, "generated": generated, "actual_closure": closure,
    "actual_main_producer_closure": int(main_closures[0]), "suppliers": uses, "exact_targets": targets,
    "full_literals": literals, "standard_axioms": std,
    "all_owned_declarations_by_module": dict(Counter(m for m, _, _ in audit_rows)),
    "actual_supplier_providers": [{"module": m, "declaration": n, "first_object": str(first_object(m))}
                                 for m, n in provider_rows],
    "inherited_core_runtime_implemented_by": dict(overrides),
    "selected_providers": [legacy, parent_rows["OriginalGroupLabelMain"]], "selected_library_context_pins": list(libraries.values()),
    "actual_direct_import_first_objects": direct_imports, "inherited_context_packets": [parent_history],
    "parent_environment": str(parent_path), "parent_environment_sha256": digest(parent_path),
    "parent_verification_sha256": digest(parent_vpath),
    "parent_proof": cfg["parent_proof"], "parent_source_integration": cfg["parent_source_integration"],
    "environment_sha256": digest(environment_path),
    "own_two_plus_entire_parent_only": True, "authorized_after_paths": [],
    "parent_absence_checked_for_all_owned": True, "preflight_sha256": digest(preflight_path),
    "aliases_unchanged": True, "watchdog": env["watchdog"], "max_heartbeats": 8000000,
    "driver_sha256": digest(driver), "lean_binary_sha256": digest(env["lean"]),
    "raw_freeze_and_source_integration_pins": cfg["raw_freezes"],
    "complete_literal_and_raw_body_checks": literal_checks,
    "attempts_preserved": attempts, "official_compiler_calls": len(attempts),
    "failed_attempts": sum(a["exit_code"] != 0 for a in attempts),
    "guard_hits": sum(bool(a["watchdog_reason"] or a["timed_out"]) for a in attempts),
    "historical_warnings": sum(a["warnings"] for a in attempts),
    "native_sphere_exact_puncture_smooth_inverse_and_native_rank_proved": True,
    "controlled_self_pullback_gluing_or_original_application_proved_by_this_scope": False,
    "relative_sphere_general_position_or_clean_Whitney_arcs_proved": False,
    "prescribed_Whitney_framing_zero_or_DET_proved": False,
    "Casson_standardness_proved_by_this_scope": False,
    "original_theorem_complete": False, "independent_review_claimed": False, "whole_library_rebuilt": False,
    "Git_operations": False, "network_or_new_models": False,
    "binder_sha256": digest(__file__), "verification_config_sha256": digest(config_path),
}
verification = root / "VERIFICATION.json"
verification.write_text(json.dumps(v, indent=2) + "\n")
print("PASS SOURCE OBJECT OFFICIAL RECEIPTS SNAPSHOTS ONE TARGET ONE FULL LITERAL ACTUAL MAIN CLOSURE")
print("FINAL", len(accepted), "CALLS", v["official_compiler_calls"], "FAILED", v["failed_attempts"],
      "GUARDS", v["guard_hits"], "WARNINGS", v["historical_warnings"])
print("VERIFICATION", digest(verification))
