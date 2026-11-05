#!/usr/bin/env python3
"""Bind the existing original group-label build. No compiler or repository writes."""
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

def require_terminal_current(row, diagnostic=False):
    module = row["module"]
    assert row["exit_code"] == row["raw_exit_code"] == 0
    assert row["error"] is None and not row["watchdog_reason"] and not row["timed_out"]
    assert row["peak_rss_bytes"] < env["watchdog"]["rss_limit_bytes"]
    assert digest(row["source"]) == row["source_sha256"] == row["source_sha256_after"]
    assert str(first_object(module)) == row["first_object"] == row["receipt_object_path"]
    assert digest(row["first_object"]) == row["object_sha256"]
    if not diagnostic:
        assert row["warnings"] == 0
        assert not re.search(r"^.*(?:error:|sorryAx)", pathlib.Path(row["log"]).read_text(), re.M)
    return row

attempt_map = {}
for q in sorted((root / "build").glob("*.json")):
    if re.fullmatch(r"[A-Za-z][A-Za-z0-9_]*-\d{3,}\.json", q.name):
        row = read_attempt(q)
        assert q.stem.startswith(row["module"] + "-")
        attempt_map[q.stem] = row
owned = list(cfg["owned_final_attempts"])
diagnostic_cfg = cfg["diagnostic"]
diagnostic_name = diagnostic_cfg["module"]
assert len(owned) == 24 and diagnostic_name not in owned
assert {p.stem for p in (root / "source").glob("*.lean")} == {*owned, diagnostic_name}
assert {a["module"] for a in attempt_map.values()} == {*owned, diagnostic_name}
for m in [*owned, diagnostic_name]:
    assert all(not (p / path_for(m, ext)).is_file() for p in [*parent_paths, builtin_path]
               for ext in (".lean", ".olean", ".olean.private", ".olean.server"))
accepted = {m: require_terminal_current(attempt_map[f"{m}-{attempt}"])
            for m, attempt in cfg["owned_final_attempts"].items()}
diagnostic = require_terminal_current(attempt_map[f"{diagnostic_name}-{diagnostic_cfg['attempt']}"], diagnostic=True)
assert all(diagnostic[k] == diagnostic_cfg[k] for k in ("source_sha256", "object_sha256"))
for m, pin in cfg["raw_freezes"].items():
    assert all(accepted[m][k] == pin[k] for k in ("source_sha256", "object_sha256", "receipt", "receipt_sha256")), m

gate = accepted[cfg["gate"]]
gate_code = pathlib.Path(gate["source"]).read_text()
log = pathlib.Path(gate["log"]).read_text()
assert f"env.header.moduleNames.contains `{diagnostic_name}" in gate_code
assert "unless seen.contains n do throwError" in gate_code
assert "if ci.isUnsafe || ci.isPartial" in gate_code and "Lean.Compiler.getImplementedBy? env n" in gate_code
std = ["propext", "Classical.choice", "Quot.sound"]
summary = re.findall(r"^ALL (\d+) private (\d+) generated (\d+) CLOSURE (\d+) SUPPLIERS (\d+) EXACT_TARGETS (\d+) LITERALS (\d+) STD3 #\[propext, Classical.choice, Quot.sound\]$", log, re.M)
assert len(summary) == 1
num, private, generated, closure, suppliers_count, targets, literals = map(int, summary[0])
assert (suppliers_count, targets, literals) == (cfg["expected_suppliers"], cfg["expected_targets"], cfg["expected_literals"])
original_closures = re.findall(r"^ORIGINAL_CLOSURE (\d+)$", log, re.M)
assert len(original_closures) == 1 and 0 < int(original_closures[0]) <= closure
audit_rows = re.findall(r"^AUDIT (\S+) (\S+) #\[(.*?)\]$", log, re.M)
assert len(audit_rows) == len({n for _, n, _ in audit_rows}) == num
assert set(Counter(m for m, _, _ in audit_rows)) == set(owned)
assert sum(n.startswith("_private.") for _, n, _ in audit_rows) == private
assert all(set(a.split(", ") if a else []).issubset(std) for _, _, a in audit_rows)
assert all(log.splitlines().count(marker) == 1 for marker in cfg["boundary_markers"])
overrides = re.findall(r"^INHERITED_CORE_IMPLEMENTATION (\S+) (\S+)$", log, re.M)
allowed_overrides = {"Lean.Name.anonymous", "Lean.Name.str", "Nat.repr", "List.attachWith", "Array.foldlM"}
assert len(overrides) == len({n for n, _ in overrides}) and {n for n, _ in overrides} <= allowed_overrides

def short(name):
    return name.rsplit(".", 1)[-1]

def logged_pairs(tag):
    pairs = re.findall(r"^" + tag + r" (\S+) (\S+)$", log, re.M)
    assert len(pairs) == len(set(pairs))
    return {(short(a), short(b)) for a, b in pairs}

expected_targets = dict(cfg["originals"])
expected_targets.update((producer, target) for target, _, producer, _ in cfg["helpers"].values())
assert logged_pairs("SUPPLIED") == set(expected_targets.items())
original_producer = "actual_original_group_label_ledger"
expected_literals = {(p + "_literal", t) for t, _, p, _ in cfg["helpers"].values()}
expected_literals.add((original_producer + "_literal", cfg["originals"][original_producer]))
assert logged_pairs("LITERAL") == expected_literals
ns = "Poincare4D.ActualOriginalResidualGroupLabels."
original_iff = "originalGroupLabelPair_contract_iff"
original_inline = "originalGroupLabelPairLiteralTarget"
assert re.findall(r"^CONTRACT (\S+) (\S+) (\S+)$", log, re.M) == [
    (ns + original_iff, ns + cfg["originals"][original_producer], ns + original_inline)]
uses = re.findall(r"^USES (\S+)$", log, re.M)
provider_rows = re.findall(r"^PROVIDER (\S+) (\S+)$", log, re.M)
assert len(provider_rows) == len(uses) == len(set(uses)) == suppliers_count
assert {name for _, name in provider_rows} == set(uses)
assert {(m, short(n)) for m, n in provider_rows} == {
    (m, name) for m, names in cfg["expected_suppliers_by_module"].items() for name in names}

def source(module):
    return pathlib.Path(accepted[module]["source"]).read_text()

def body_after(code, header):
    assert code.count(header) == 1, header
    return code.split(header, 1)[1]

def compact(code):
    return re.sub(r"\s+", "", code)

def body_hash(code):
    return hashlib.sha256(compact(code).encode()).hexdigest()

def definition_body(module, name):
    return body_after(source(module), "def " + name + " : Prop :=").split("\nend ", 1)[0].split("\n#print ", 1)[0]

def public_literal_body(module, name, proof):
    section = body_after(source(module), "theorem " + name + "_literal :")
    prefix, matched, _ = section.partition(proof)
    assert matched, (module, name, proof)
    return prefix

literal_checks = {}
for module, (target, iff, producer, supplier_module) in cfg["helpers"].items():
    frozen = body_after(source(module + "Literal"), "theorem " + iff + " :")
    left, arrow, rhs = frozen.partition("↔")
    assert arrow and re.fullmatch(re.escape(target) + r"(?:\.\{[\w, ]+\})?", left.strip())
    inline, kernel, _ = rhs.partition(":= Iff.rfl")
    assert kernel
    inline = inline.strip()
    if module != "OriginalZeroWhisker":
        assert inline.startswith("(") and inline.endswith(")")
        inline = inline[1:-1]
    raw = definition_body(module + "Target", target)
    if module == "ResidualGroupClause":
        leaf = "selectedResidualWhiskerClause S f E qUnit y0 hu mu sigmaUnit"
        clause = body_after(source(module + "Target"), "(mu : J → ℤ) (sigmaUnit : ℤ) : Prop :=")
        clause = clause.split("/-- The generic bookkeeping consumer.", 1)[0]
        assert raw.count(leaf) == 1
        raw = raw.replace(leaf, clause)
    assert compact(raw) == compact(inline), ("frozen helper literal", module)
    section = body_after(source(supplier_module), "theorem " + producer + "_literal :")
    proof = (r":=\s*" + re.escape(producer) + r"\b" if module == "OriginalZeroWhisker" else
             r":=\s*(?:by\s+exact\s+)?" + re.escape(iff) + r"\.mp\b")
    public = re.split(proof, section, maxsplit=1)
    assert len(public) == 2 and compact(public[0]) == compact(inline), ("public helper literal", module)
    literal_checks[module] = {"complete_body_sha256_whitespace_removed": body_hash(inline),
                              "frozen_Iff_rfl_receipt": accepted[module + "Literal"]["receipt"]}

inline = body_after(source("OriginalGroupLabelLiteral"), "def " + original_inline + " : Prop :=")
inline = inline.split("\ntheorem " + original_iff, 1)[0]
public = public_literal_body("OriginalGroupLabelMain", original_producer, ":= by\n  exact " + original_iff + ".mp")
assert compact(inline) == compact(public), "complete original inline public literal differs"
literal_checks["OriginalGroupLabel"] = {
    "complete_body_sha256_whitespace_removed": body_hash(inline),
    "frozen_compiled_raw_literal_iff_receipt": accepted["OriginalGroupLabelLiteral"]["receipt"],
    "actual_kernel_audit_iff_and_public_type_bound": True,
}

preflight_path = root / "environment/PREFLIGHT.json"
preflight = read(preflight_path)
assert digest(preflight_path) == cfg["preflight_sha256"]
assert preflight["parent_proof"] == cfg["parent_proof"] and preflight["no_suffix"]
assert preflight["parent_verification_sha256"] == cfg["parent_verification_sha256"]
assert set(preflight["new_modules_absent"]) <= set(owned)
direct_imports = {}
for module in owned:
    code = source(module)
    imports = re.findall(r"^(?:public )?import ([A-Za-z0-9_.]+)$", code, re.M)
    assert diagnostic_name not in imports and imports
    direct_imports[module] = {i: str(first_object(i)) for i in imports}
    for i in imports:
        if i not in accepted:
            assert first_object(i) == first_object(i, parent_paths)
    code = re.sub(r"/-.*?-/", "", code, flags=re.S)
    code = re.sub(r"--[^\n]*|#print axioms[^\n]*|\x22[^\x22]*\x22", "", code)
    assert not re.search(r"\b(?:sorry|admit|sorryAx|axiom|unsafe|partial|implemented_by)\b", code), module

parent_vpath = pathlib.Path(cfg["parent_verification"])
assert parent_vpath == parent_path.parent.parent / "VERIFICATION.json"
assert digest(parent_vpath) == cfg["parent_verification_sha256"]
pv = read(parent_vpath)
assert pv["environment_sha256"] == cfg["parent_environment_sha256"]
assert pv["actual_original_same_incoming_space_central_phase_based_nullity_proved"]
assert not pv["original_full_whiskered_labels_or_group_ring_sum_proved"] and not pv["original_theorem_complete"]
assert len(pv["accepted"]) == 20

def check_inherited(a):
    receipt = read(a["receipt"])
    assert digest(a["source"]) == a["source_sha256"] == receipt["source_sha256"]
    assert digest(a["receipt"]) == a["receipt_sha256"] and receipt["exit_code"] == 0
    obj = first_object(a["module"])
    assert obj == first_object(a["module"], parent_paths) == pathlib.Path(a["first_object"])
    assert digest(obj) == a["object_sha256"]
    assert receipt.get("olean_sha256", receipt.get("object_sha256")) == a["object_sha256"]
    if a.get("source_snapshot"):
        assert digest(a["source_snapshot"]) == a["source_sha256"]
    if a.get("log"):
        assert digest(a["log"]) == a["log_sha256"]

parent_rows = {a["module"]: a for a in pv["accepted"]}
for a in parent_rows.values():
    check_inherited(a)
contexts = [{"role": "whole immediate parent", "verification": str(parent_vpath), "sha256": digest(parent_vpath),
             "accepted_current_bytes_checked": True, "inherited_not_independent_rebuild": True}]
ancestors = {}
for context in pv["inherited_context_packets"]:
    q = pathlib.Path(context["verification"])
    assert digest(q) == context["sha256"]
    ancestors[q.parent.name] = read(q)
    contexts.append({**context, "role": "pinned inherited context", "accepted_current_bytes_checked": False,
                     "inherited_not_independent_rebuild": True})
common = next(a for a in ancestors["actual_original_common_unit_ledger"]["accepted"]
              if a["module"] == "OriginalCommonUnitMain")
check_inherited(common)
providers = [parent_rows["OriginalResidualWhiskerMain"], common]
library_name = "DifferentialGeometry.Topology.Homotopy.SquareBoundary"
library = next(a for a in pv["selected_library_context_pins"] if a["module"] == library_name)
assert first_object(library_name) == first_object(library_name, parent_paths) == pathlib.Path(library["actual_first_object"])
assert digest(library["actual_first_object"]) == library["object_sha256"]
assert digest(library["current_primary_source"]) == library["source_sha256"]
assert {m for m, _ in provider_rows} - set(owned) == {a["module"] for a in providers} | {library_name}

attempts = []
for row in attempt_map.values():
    m = row["module"]
    attempts.append({**row, "diagnostic_only": m == diagnostic_name,
                     "accepted_current": m in accepted and row is accepted[m]})
v = {
    "status": "AUTHOR_COMPILED_SOURCE_BOUND_STD3_ORIGINAL_RESIDUAL_GROUP_LABEL_LEDGER_ONLY",
    "task": cfg["task"], "at": datetime.datetime.now(datetime.timezone.utc).isoformat(),
    "accepted": list(accepted.values()), "accepted_mathematical_modules": len(owned) - 1,
    "accepted_gate_modules": 1, "diagnostic_only": {**diagnostic, "excluded_from_mathematical_imports_and_counts": True},
    "owned": num, "private": private, "generated": generated, "actual_closure": closure,
    "actual_original_producer_closure": int(original_closures[0]), "suppliers": uses,
    "exact_targets": targets, "full_literals": literals, "standard_axioms": std,
    "all_owned_declarations_by_module": dict(Counter(m for m, _, _ in audit_rows)),
    "actual_supplier_providers": [{"module": m, "declaration": n, "first_object": str(first_object(m))}
                                 for m, n in provider_rows],
    "inherited_core_runtime_implemented_by": dict(overrides),
    "selected_providers": providers, "selected_library_context_pins": [library],
    "actual_direct_import_first_objects": direct_imports, "inherited_context_packets": contexts,
    "parent_environment": str(parent_path), "parent_environment_sha256": digest(parent_path),
    "parent_verification_sha256": digest(parent_vpath), "environment_sha256": digest(environment_path),
    "own_two_plus_entire_parent_only": True, "authorized_after_paths": [],
    "parent_absence_checked_for_all_owned_and_diagnostic": True, "preflight_sha256": digest(preflight_path),
    "aliases_unchanged": True, "watchdog": env["watchdog"], "max_heartbeats": 8000000,
    "driver_sha256": digest(driver), "lean_binary_sha256": digest(env["lean"]),
    "raw_freeze_and_source_integration_pins": cfg["raw_freezes"],
    "complete_literal_and_raw_body_checks": literal_checks,
    "attempts_preserved": attempts, "official_compiler_calls": len(attempts),
    "official_mathematical_and_gate_calls": sum(not a["diagnostic_only"] for a in attempts),
    "official_diagnostic_calls": sum(a["diagnostic_only"] for a in attempts),
    "failed_attempts": sum(a["exit_code"] != 0 for a in attempts),
    "guard_hits": sum(bool(a["watchdog_reason"] or a["timed_out"]) for a in attempts),
    "historical_warnings": sum(a["warnings"] for a in attempts),
    "actual_original_same_incoming_space_central_phase_based_nullity_proved": True,
    "original_full_whiskered_labels_or_group_ring_sum_proved": True,
    "clean_Whitney_arcs_or_prescribed_framing_zero_or_DET_proved": False,
    "Casson_or_original_theorem_complete": False,
    "whole_library_rebuilt": False, "independent_review_claimed": False,
    "original_theorem_complete": False, "Git_operations": False, "network_or_new_models": False,
    "binder_sha256": digest(__file__), "verification_config_sha256": digest(config_path),
}
verification = root / "VERIFICATION.json"
verification.write_text(json.dumps(v, indent=2) + "\n")
print("PASS SOURCE OBJECT OFFICIAL RECEIPTS SNAPSHOTS NINE TARGETS SIX FULL LITERALS ORIGINAL CLOSURE")
print("FINAL", len(accepted), "CALLS", v["official_compiler_calls"], "FAILED", v["failed_attempts"],
      "GUARDS", v["guard_hits"], "WARNINGS", v["historical_warnings"])
print("VERIFICATION", digest(verification))
