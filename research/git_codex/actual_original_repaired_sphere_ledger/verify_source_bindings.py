#!/usr/bin/env python3
"""Bind the existing original repaired sphere ledger proof without invoking Lean."""
import datetime
import hashlib
import json
import pathlib
import re
from collections import Counter

root = pathlib.Path(__file__).resolve().parent
config_path = root / "verification_config.json"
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
assert env["parent_verification"] == cfg["parent_verification"]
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
    assert snap == root / "build" / (receipt.stem + ".source.lean.txt")
    assert log_path == root / "build" / (receipt.stem + ".log")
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
expected_math = set(cfg["raw_freezes"]) | {
    "RepairedSphereIncidenceCore", "RepairedWhiskerCore", "RepairedNativeUnitCore", "RepairedSphereSupplierCore",
    "OriginalRepairedSphereFamilyAdapter", "OriginalRepairedSphereNormalization", "OriginalRepairedSphereCore",
    "OriginalRepairedSphereMain",
}
owned = [*cfg["owned_final_attempts"]]
assert set(owned) == expected_math | {cfg["gate"]} and len(expected_math) == 20 and len(owned) == 21
assert {p.stem for p in (root / "source").glob("*.lean")} == set(owned)
assert {a["module"] for a in attempt_map.values()} == set(owned)
for m in owned:
    assert all(not (p / path_for(m, ext)).is_file() for p in [*parent_paths, builtin_path]
               for ext in (".lean", ".olean", ".ilean", ".ir", ".olean.private", ".olean.server"))
    final = int(cfg["owned_final_attempts"][m])
    assert sorted(int(k.rsplit("-", 1)[1]) for k, v in attempt_map.items() if v["module"] == m) == list(range(1, final + 1))
accepted = {m: require_terminal_current(attempt_map[f"{m}-{attempt}"])
            for m, attempt in cfg["owned_final_attempts"].items()}
assert len(cfg["raw_freezes"]) == 12
assert set(Counter(row["group"] for row in cfg["raw_freezes"].values()).values()) == {2}
assert len({row["group"] for row in cfg["raw_freezes"].values()}) == 6
for m, pin in cfg["raw_freezes"].items():
    assert all(accepted[m][k] == pin[k] for k in ("source_sha256", "object_sha256", "receipt", "receipt_sha256")), m

def source(module):
    return pathlib.Path(accepted[module]["source"]).read_text()

def split_after(code, needle):
    assert code.count(needle) == 1, needle
    return code.split(needle, 1)[1]

def declaration_body(code, header):
    return split_after(code, header).split("\n\n", 1)[0].strip()

def compact(code):
    return re.sub(r"\s+", "", code)

literal_checks = {}
for stem, contract in cfg["contracts"].items():
    raw, literal, iff = (contract[k] for k in ("target", "literal", "iff"))
    raw_code, literal_code = source(stem + "Target"), source(stem + "Literal")
    raw_body = declaration_body(raw_code, f"def {raw} : Prop :=\n")
    literal_body = declaration_body(literal_code, f"def {literal} : Prop :=\n")
    assert literal_body.startswith("∀ "), stem
    iff_body = split_after(literal_code, f"theorem {iff} :").split("\nend ", 1)[0].strip()
    if stem == "OriginalRepairedSphere":
        main = source("OriginalRepairedSphereMain")
        public = contract["literal_supplier"]
        public_body = split_after(main, f"theorem {public} :\n")
        public_body = public_body.split(f" :=\n  {iff}.mp", 1)[0].strip()
        assert public_body == literal_body
        assert compact(iff_body).startswith(f"{raw}↔{literal}:=byunfold")
        assert iff_body.endswith("rfl")
        equivalence = "Exact compiled raw/literal iff and byte-identical full inline Main body."
    else:
        level = ".{u,v,w,j}" if stem == "RepairedWhisker" else ""
        assert compact(iff_body) == f"{raw}{level}↔{literal}{level}:=Iff.rfl", stem
        expanded = raw_body
        if stem == "RepairedNativeUnit":
            pin = cfg["selected_inherited_receipts"]["FixedSheetTarget"]
            assert digest(pin["source"]) == pin["source_sha256"]
            native_source = pathlib.Path(pin["source"]).read_text()
            mixed = declaration_body(native_source, "(g : CellBoundary 3 → X) (V : Set MixedSpace) : Prop :=\n")
            for sheet in ("S", "S'"):
                old = f"NativeMixedSurjectiveOn g {sheet} ({{(y,p)}} : Set MixedSpace)"
                table = {"V": "({(y,p)} : Set MixedSpace)", "d": "g", "g": sheet}
                written = re.sub(r"\b(?:V|d|g)\b", lambda m: table[m.group()], mixed)
                expanded = expanded.replace(old, f"({written})" if sheet == "S" else written)
        if stem == "RepairedSphereSupplier":
            start = "∃ S' : C(CellBoundary 3,X)"
            at = start + declaration_body(source("RepairedSphereAtTarget"), "\n  " + start)
            old = "repairedSphereAtProperty S g R hg E qUnit y0 hu oX mu sigmaUnit"
            assert expanded.count(old) == 1
            expanded = expanded.replace(old, at)
        assert compact(expanded) == compact(literal_body), stem
        equivalence = "Textual expansion and exact compiled Iff.rfl."
    literal_checks[stem] = {
        "target": raw, "literal": literal, "compiled_iff": iff, "public_supplier": contract["supplier"],
        "literal_supplier": contract["literal_supplier"], "equivalence": equivalence,
        "full_literal_body_sha256_trimmed": hashlib.sha256(literal_body.encode()).hexdigest(),
        "frozen_literal_receipt": accepted[stem + "Literal"]["receipt"],
    }

direct_imports = {}
direct_import_hashes = {}
for module in owned:
    code = source(module)
    imports = re.findall(r"^(?:public )?import ([A-Za-z0-9_.]+)$", code, re.M)
    assert imports, module
    direct_imports[module] = {i: str(first_object(i)) for i in imports}
    direct_import_hashes[module] = {i: digest(first_object(i)) for i in imports}
    for i in imports:
        if i not in accepted:
            assert first_object(i) == first_object(i, parent_paths)
    code = re.sub(r"/-.*?-/", "", code, flags=re.S)
    code = re.sub(r"--[^\n]*|#print axioms[^\n]*|\x22[^\x22]*\x22", "", code)
    assert not re.search(r"\b(?:sorry|admit|sorryAx|axiom|unsafe|partial|implemented_by)\b", code), module

preflight_path = root / "environment/preflight.json"
root_preflight_path = root / "root_module_preflight.json"
assert digest(preflight_path) == cfg["preflight_sha256"]
assert digest(root_preflight_path) == cfg["root_preflight_sha256"]
preflight = read(preflight_path)
root_preflight = read(root_preflight_path)
assert preflight["all_absent_from_parent"] and preflight["all_parent_paths_preserved"]
assert preflight["parent_environment_sha256"] == cfg["parent_environment_sha256"]
assert preflight["same_driver_sha256"] == cfg["driver_sha256"]
assert set(preflight["new_names"]) < set(owned)
assert root_preflight["all_absent"] and root_preflight["inherited_paths"] == len(parent_paths)
assert set(root_preflight["module_names"]) == {
    "OriginalRepairedSphereFamilyAdapter", "OriginalRepairedSphereNormalization",
    "OriginalRepairedSphereCore", "OriginalRepairedSphereMain", cfg["gate"],
}
assert cfg["inherited_packets"]["selected_sphere"]["verification"] == cfg["parent_verification"]["path"]
assert cfg["inherited_packets"]["selected_sphere"]["sha256"] == cfg["parent_verification"]["sha256"]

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
    historical_driver = pathlib.Path(receipt["cwd"]) / "environment/build.py"
    assert digest(historical_driver) == receipt["wrapper_sha256"]
    return {**row, "source_snapshot": receipt["source_snapshot"], "log": receipt["log_path"],
            "log_sha256": receipt["log_sha256"], "environment_snapshot": receipt["environment_snapshot"],
            "historical_environment_sha256": receipt["environment_sha256"],
            "historical_driver": str(historical_driver), "historical_driver_sha256": receipt["wrapper_sha256"],
            "rebuilt_in_this_scope": False}

def check_legacy(row):
    m = row["module"]
    receipt = read(row["receipt"])
    assert digest(row["receipt"]) == row["receipt_sha256"]
    assert receipt["module"] == m and receipt["exit_code"] == 0 and not receipt["watchdog_kill"]
    assert digest(row["source"]) == row["source_sha256"] == receipt["source_sha256"] == receipt["source_sha256_after"]
    obj = first_object(m)
    assert obj == first_object(m, parent_paths) == pathlib.Path(row["first_object"])
    assert str(obj) == receipt["olean_path"]
    assert digest(obj) == row["object_sha256"] == receipt["olean_sha256"]
    assert digest(receipt["source_snapshot"]) == receipt["source_snapshot_sha256"] == row["source_sha256"]
    assert digest(receipt["log_path"]) == receipt["log_sha256"]
    assert digest(receipt["environment"]) == receipt["environment_sha256"]
    assert "environment_snapshot" not in receipt and "wrapper_sha256" not in receipt
    return {
        **row, "source_snapshot": receipt["source_snapshot"], "log": receipt["log_path"],
        "log_sha256": receipt["log_sha256"], "current_historical_environment_file": receipt["environment"],
        "matching_environment_digest": receipt["environment_sha256"], "rebuilt_in_this_scope": False,
        "limit": "Older receipt binds the source snapshot, current first object and log. The current old environment file matches the recorded digest. No archived environment snapshot, historical compiler driver hash or separate raw exit code was recorded.",
    }

packets = []
packet_rows = {}
for name, packet in cfg["inherited_packets"].items():
    path = pathlib.Path(packet["verification"])
    packet_environment = pathlib.Path(packet["environment"])
    assert digest(path) == packet["sha256"]
    assert digest(packet_environment) == packet["environment_sha256"]
    pv = read(path)
    assert pv["environment_sha256"] == packet["environment_sha256"]
    assert pv[packet["milestone_flag"]] and not pv["original_theorem_complete"]
    assert not pv["independent_review_claimed"] and not pv["whole_library_rebuilt"]
    assert len(pv["accepted"]) == packet["accepted_modules"]
    rows = {a["module"]: check_inherited(a) for a in pv["accepted"]}
    assert len(rows) == len(pv["accepted"]) and not set(rows).intersection(packet_rows)
    if name == "selected_sphere":
        assert packet_environment == parent_path
    packets.append({
        **packet, "role": name, "status": pv["status"], "current_accepted_modules_rechecked": len(rows),
        "accepted_receipts": list(rows.values()),
        "official_compiler_calls": pv["official_compiler_calls"],
        "failed_attempts": pv["failed_attempts"], "guard_hits": pv["guard_hits"],
        "historical_warnings": pv["historical_warnings"], "not_new_compiler_calls": True,
        "recorded_inherited_context": pv["inherited_context_packets"],
    })
    if name == "group_labels":
        diagnostic = pv["diagnostic_only"]
        assert diagnostic["excluded_from_mathematical_imports_and_counts"]
        assert pv["official_compiler_calls"] == pv["official_mathematical_and_gate_calls"] + pv["official_diagnostic_calls"]
        packets[-1].update({
            "official_mathematical_and_gate_calls": pv["official_mathematical_and_gate_calls"],
            "official_diagnostic_calls": pv["official_diagnostic_calls"],
            "recorded_diagnostic_boundary": diagnostic,
        })
    packet_rows.update(rows)
selected = {m: check_inherited({"module": m, **row}) for m, row in cfg["selected_inherited_receipts"].items()}
legacy = {m: check_legacy({"module": m, **row}) for m, row in cfg["selected_legacy_receipts"].items()}

old_target = pathlib.Path(packet_rows["OriginalGroupLabelTarget"]["source"]).read_text()
old_family = pathlib.Path(packet_rows["OriginalGroupLabelFamilyTarget"]["source"]).read_text()
new_target = source("OriginalRepairedSphereTarget")
new_family = source("OriginalRepairedSphereFamilyTarget")
rename = {
    "NormalizedRealizedWithRepairedSphereLedger": "NormalizedRealizedWithGroupLabelLedger",
    "OriginalRepairedSphereReady": "OriginalGroupLabelReady",
    "originalRepairedSpherePairTarget": "originalGroupLabelPairTarget",
    "protectedRepairedSphereFamilyProperty": "protectedGroupLabelSphereFamilyProperty",
    "selectedRepairedSphereProperty": "selectedGroupLabelProperty",
}
retention = {}
for name, new_code, old_code in (
    ("NormalizedRealizedWithRepairedSphereLedger", new_target, old_target),
    ("OriginalRepairedSphereReady", new_target, old_target),
    ("originalRepairedSpherePairTarget", new_target, old_target),
    ("protectedRepairedSphereFamilyProperty", new_family, old_family),
):
    new = declaration_body(new_code, f"def {name}")
    old = declaration_body(old_code, f"def {rename[name]}")
    for new_name, old_name in rename.items():
        new = new.replace(new_name, old_name)
    assert new == old, name
    retention[name] = hashlib.sha256(old.encode()).hexdigest()
old = declaration_body(old_family, "def selectedGroupLabelProperty")
new = declaration_body(new_family, "def selectedRepairedSphereProperty")
start = compact("""∃ nu : ℝ, 0 < nu ∧ nu < etaSign ∧
  (∀ v ∈ ball (0:ℂ) nu, ∀ p, JFour.IsInteriorPoint (S v p)) ∧""")
end = compact("""∧ (v.val ∈ ball (0:ℂ) nu → v.val ≠ 0 →
  repairedSphereAtProperty ⟨S v.val,hS⟩ g R hG (E vi) qUnit y0 hUnitHit oX mu sigmaUnit)""")
new = compact(new)
assert new.count(start) == 1 and new.endswith(end)
assert new[:-len(end)].replace(start, "", 1) == compact(old)
retention["selectedRepairedSphereProperty_old_body_whitespace_removed"] = hashlib.sha256(compact(old).encode()).hexdigest()

libraries = {}
for m, row in cfg["selected_library_pins"].items():
    assert first_object(m) == first_object(m, parent_paths) == pathlib.Path(row["first_object"])
    assert digest(row["first_object"]) == row["object_sha256"] and digest(row["source"]) == row["source_sha256"]
    libraries[m] = {"module": m, **row}

gate = accepted[cfg["gate"]]
log = pathlib.Path(gate["log"]).read_text()
std = ["propext", "Classical.choice", "Quot.sound"]
gate_code = source(cfg["gate"])
assert "unless seen.contains n do throwError" in gate_code
assert "ci.isAxiom || ci.isUnsafe || ci.isPartial" in gate_code
assert "Lean.Compiler.getImplementedBy? env n" in gate_code
assert "let mut stack := if phase == 0 then #[main]" in gate_code
assert "let main := `Poincare4D.ActualOriginalRepairedSphereLedger.actual_original_repaired_sphere_ledger" in gate_code

summary = re.findall(r"^ALL (\d+) private (\d+) generated (\d+) CLOSURE (\d+) SUPPLIERS (\d+) EXACT_TARGETS (\d+) LITERALS (\d+) STD3 #\[propext, Classical.choice, Quot.sound\]$", log, re.M)
assert len(summary) == 1
num, private, generated, closure, suppliers_count, targets, literals = map(int, summary[0])
assert (suppliers_count, targets, literals) == (20, 8, 5)
main_closures = re.findall(r"^MAIN_CLOSURE (\d+)$", log, re.M)
original_closures = re.findall(r"^ORIGINAL_CLOSURE (\d+)$", log, re.M)
assert len(main_closures) == len(original_closures) == 1
assert 0 < int(main_closures[0]) <= int(original_closures[0]) <= closure
audit_rows = re.findall(r"^AUDIT (\S+) (\S+) #\[(.*?)\]$", log, re.M)
assert len(audit_rows) == len({n for _, n, _ in audit_rows}) == num
assert set(Counter(m for m, _, _ in audit_rows)) == set(owned)
assert sum(n.startswith("_private.") for _, n, _ in audit_rows) == private
assert all(set(a.split(", ") if a else []).issubset(std) for _, _, a in audit_rows)
assert all(log.splitlines().count(mark) == 1 for mark in cfg["expected_gate_scope_markers"])
overrides = re.findall(r"^INHERITED_CORE_IMPLEMENTATION (\S+) (\S+)$", log, re.M)
allowed_overrides = {"Lean.Name.anonymous", "Lean.Name.str", "Nat.repr", "List.attachWith", "Array.foldlM"}
assert len(overrides) == len({n for n, _ in overrides}) and {n for n, _ in overrides} <= allowed_overrides

ns = "Poincare4D.ActualOriginalRepairedSphereLedger."
expected = {
    "SUPPLIED": {tuple(ns + name for name in row) for row in cfg["raw_declarations"]},
    "LITERAL": {(ns + c["literal_supplier"], ns + c["literal"]) for c in cfg["contracts"].values()},
    "CONTRACT": {(ns + c["iff"], ns + c["target"], ns + c["literal"]) for c in cfg["contracts"].values()},
    "AS_LITERAL": {(ns + "actual_original_repaired_sphere_ledger_as_literal", ns + "originalRepairedSpherePairLiteralTarget")},
    "OLD_PAIR": {(ns + "actual_original_repaired_sphere_ledger_old_pair",
                  "Poincare4D.ActualOriginalResidualGroupLabels.originalGroupLabelPairTarget")},
}
for tag, wanted in expected.items():
    rows = [tuple(line.split()[1:]) for line in log.splitlines() if line.startswith(tag + " ")]
    assert len(rows) == len(wanted) and set(rows) == wanted, tag

uses = re.findall(r"^USES (\S+)$", log, re.M)
provider_rows = re.findall(r"^PROVIDER (\S+) (\S+)$", log, re.M)
assert len(provider_rows) == len(uses) == len(set(uses)) == suppliers_count
assert [n for _, n in provider_rows] == uses
split = log.index("MAIN_CLOSURE ")
main_provider_rows = re.findall(r"^PROVIDER (\S+) (\S+)$", log[:split], re.M)
original_provider_rows = re.findall(r"^PROVIDER (\S+) (\S+)$", log[split:], re.M)
assert set(main_provider_rows) == {tuple(p) for p in cfg["expected_main_suppliers"]}
assert set(original_provider_rows) == {tuple(p) for p in cfg["expected_additional_original_suppliers"]}
provider_evidence = {**packet_rows, **selected, **legacy, **libraries, **accepted}
external_imports = {m for imports in direct_imports.values() for m in imports} - set(owned)
assert external_imports <= set(provider_evidence)
for m, _ in provider_rows:
    assert m in provider_evidence
    assert str(first_object(m)) == provider_evidence[m]["first_object"]

attempts = [{**row, "accepted_current": row is accepted[row["module"]]} for row in attempt_map.values()]
assert len(attempts) >= len(owned)
assert not any(a["source_changed_during_build"] for a in attempts)
counts = {
    "calls": len(attempts),
    "failed": sum(a["exit_code"] != 0 for a in attempts),
    "guards": sum(bool(a["watchdog_reason"] or a["timed_out"]) for a in attempts),
    "warnings": sum(a["warnings"] for a in attempts),
}
assert counts == cfg["actual_official_attempt_counts"]
v = {
    "status": "AUTHOR_COMPILED_SOURCE_BOUND_STD3_ORIGINAL_REPAIRED_SPHERE_LEDGER_ONLY",
    "task": cfg["task"], "at": datetime.datetime.now(datetime.timezone.utc).isoformat(),
    "accepted": list(accepted.values()), "accepted_mathematical_modules": len(expected_math), "accepted_gate_modules": 1,
    "owned": num, "private": private, "generated": generated, "actual_closure": closure,
    "actual_main_producer_closure": int(main_closures[0]), "actual_original_wrappers_closure": int(original_closures[0]),
    "suppliers": uses, "exact_targets": targets,
    "full_literals": literals, "standard_axioms": std,
    "all_owned_declarations_by_module": dict(Counter(m for m, _, _ in audit_rows)),
    "actual_supplier_providers": [{"module": m, "declaration": n, "first_object": str(first_object(m)),
                                   "object_sha256": provider_evidence[m]["object_sha256"]}
                                 for m, n in provider_rows],
    "inherited_core_runtime_implemented_by": dict(overrides),
    "selected_providers": list(selected.values()), "selected_legacy_providers": list(legacy.values()),
    "selected_library_context_pins": list(libraries.values()),
    "actual_direct_import_first_objects": direct_imports, "actual_direct_import_first_object_sha256": direct_import_hashes,
    "inherited_context_packets": packets, "upstream_scope_limit": cfg["upstream_scope_limit"],
    "parent_environment": str(parent_path), "parent_environment_sha256": digest(parent_path),
    "parent_verification": cfg["parent_verification"],
    "environment_sha256": digest(environment_path),
    "own_two_plus_entire_parent_only": True, "authorized_after_paths": [],
    "parent_absence_checked_for_all_owned": True, "preflight_sha256": digest(preflight_path),
    "root_module_preflight_sha256": digest(root_preflight_path),
    "aliases_unchanged": True, "watchdog": env["watchdog"], "max_heartbeats": 8000000,
    "driver_sha256": digest(driver), "lean_binary_sha256": digest(env["lean"]),
    "raw_freeze_and_source_integration_pins": cfg["raw_freezes"],
    "complete_literal_and_raw_body_checks": literal_checks, "old_witness_retention_checks": retention,
    "attempts_preserved": attempts, "official_compiler_calls": counts["calls"],
    "failed_attempts": counts["failed"], "guard_hits": counts["guards"],
    "historical_warnings": counts["warnings"],
    "full_original_T_hT_w_repaired_sphere_application_proved_by_this_scope": True,
    "old_F_g_witness_family_and_whiskered_label_function_retained": True,
    "same_source_pairs_and_coefficients_at_nonzero_parameters_proved": True,
    "clean_Whitney_arcs_or_Whitney_disks_proved": False,
    "prescribed_Whitney_framing_zero_or_DET_proved": False,
    "Casson_standardness_proved_by_this_scope": False,
    "original_theorem_complete": False, "independent_review_claimed": False, "whole_library_rebuilt": False,
    "Git_operations": False, "network_or_new_models": False,
    "binder_sha256": digest(__file__), "verification_config_sha256": digest(config_path),
}
verification = root / "VERIFICATION.json"
verification.write_text(json.dumps(v, indent=2) + "\n")
print("PASS SOURCE OBJECT OFFICIAL RECEIPTS SNAPSHOTS EIGHT TARGETS FIVE FULL LITERALS ACTUAL MAIN CLOSURE")
print("FINAL", len(accepted), "CALLS", v["official_compiler_calls"], "FAILED", v["failed_attempts"],
      "GUARDS", v["guard_hits"], "WARNINGS", v["historical_warnings"])
print("VERIFICATION", digest(verification))
