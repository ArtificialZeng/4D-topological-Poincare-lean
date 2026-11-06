#!/usr/bin/env python3
"""Bind the original Qt-safe matched window and the actual Lean supply chain."""
import datetime
import hashlib
import json
from pathlib import Path
import re
import subprocess

root = Path(__file__).resolve().parent
base = root.parents[2]
integration = base.parent / "integration"
config = root / "environment/environment.json"
driver = root / "environment/build.py"
archive = root / "environment/archive"
stem = "OriginalQtSafeMatchedWindow"
target, literal, core, main = (stem + s for s in ("Target", "Literal", "Core", "Main"))
audit = "Audit" + stem
modules = (target, literal, core, main, audit)
task_id = "CX-ORIGINAL-QT-SAFE-MATCHED-WINDOW-20261107"
std3 = ["propext", "Classical.choice", "Quot.sound"]
old_sha = "bcaf00d650f8228f2ce2c2c4957a047a66c59b64c6a1db6bdf3b7e3a8fd8a69a"
env_sha = "55e7b81a6f8b192f7247c767a51a810e46a1635685725fd4f2b2574a705c7cfb"
parent_sha = "8dbb5d33b635f67d835a78e4110ddb97c827c291ac0484f92a688d98b46c21f6"
parent_scope = root.parent / "actual_original_relative_lens_detour"
parent_pin = "eeeef18e62dcb747f866e9ddfd035fb5a778f254"
parent_proof_pin = "89ba446c218c57a5d572fb4be8b810d28359e952"
coord_pin = "d038cd0ce4d6dab6b25b347f6231322a85db459b"


def read(path):
    return json.loads(Path(path).read_text())


def digest(path):
    return hashlib.sha256(Path(path).read_bytes()).hexdigest()


def git_blob(repo, commit, path):
    return subprocess.check_output(["git", "-C", str(repo), "show", commit + ":" + path])


def paths_of(cfg):
    return tuple(map(Path, cfg["LEAN_PATH"].split(":")))


def imports(source):
    return re.findall(r"^import ([A-Za-z0-9_.]+)$", Path(source).read_text(), re.M)


def clean_log(path):
    return not re.search(r"\bwarning:|\berror:|sorryAx", Path(path).read_text())


env = read(config)
assert digest(config) == env_sha and env["task"] == env["task_id"] == task_id
assert Path(env["scope"]) == root
archives = {sha: archive / (sha + ".json") for sha in (old_sha, env_sha)}
for sha, path in archives.items():
    assert digest(path) == sha
assert archives[env_sha].read_bytes() == config.read_bytes()
old = read(archives[old_sha])
change = env["metadata_correction"]
assert change["previous_environment_sha256"] == old_sha
assert all(old[k] == v for k, v in change["previous_descriptive_fields"].items())
changes = {key for key in env.keys() | old.keys() if env.get(key) != old.get(key)}
assert changes == {"added_dependency_paths", "metadata_correction", "parent_environment",
                   "parent_environment_sha256", "post_raw_dependency_append", "purpose", "scope", "task_id"}
parent_cfg = parent_scope / "environment/environment.json"
assert Path(env["parent_environment"]["path"]) == parent_cfg
assert digest(parent_cfg) == env["parent_environment"]["sha256"] == parent_sha
assert git_blob(integration, parent_pin, parent_cfg.relative_to(base).as_posix()) == parent_cfg.read_bytes()
parent = read(parent_cfg)
paths, parent_paths = paths_of(env), paths_of(parent)
assert len(paths) == 1700 and len(parent_paths) == 1698
assert paths == paths_of(old) == (root / "objects", root / "source", *parent_paths)
assert not env.get("added_dependency_paths") and env["entire_parent_preserved"]
assert digest(driver) == digest(parent_cfg.with_name("build.py"))
for field in ("lean", "watchdog", "explicit_module_aliases", "compatibility_overlay_sha256"):
    assert env[field] == old[field] == parent[field]
assert env["watchdog"]["timeout_seconds"] == 240
assert env["watchdog"]["rss_limit_bytes"] == 8589934592
lean_lib = Path(env["lean"]).parent.parent / "lib/lean"


def first_object(module, search=paths):
    rel = Path(module.replace(".", "/") + ".olean")
    return next(p / rel for p in (*search, lean_lib) if (p / rel).is_file())


parent_verification = parent_scope / "VERIFICATION.json"
assert git_blob(integration, parent_pin, parent_verification.relative_to(base).as_posix()) == parent_verification.read_bytes()
assert digest(parent_verification) == "f7ca74ef5f4d8d07c8d4eafd46bd99b4a2e21ae821f6b2d5377ea075e1954c48"
pv = read(parent_verification)
assert pv["standard_axioms"] == std3 and pv["whole_original_arc_qt_free_at_terminal_time"]
assert pv["compact_interior_source_support_actual_lens_pasting_proved"]
aliases = {}
for m in ["SmoothInverse", *env["explicit_module_aliases"], "NativeProtectedPerturbationCompat"]:
    obj = first_object(m)
    assert obj == first_object(m, parent_paths)
    if m in env["explicit_module_aliases"]:
        a = env["explicit_module_aliases"][m]
        assert digest(obj) == a["sha256"] == digest(a["original_object"])
    else:
        assert digest(obj) == pv["first_object_aliases"][m]["sha256"]
    aliases[m] = dict(object=str(obj), sha256=digest(obj))


def bind_receipt(receipt, row):
    assert digest(row["source_snapshot"]) == row["source_sha256"] == row["source_snapshot_sha256"]
    assert row["source_sha256_after"] == row["source_sha256"]
    assert digest(row["log_path"]) == row["log_sha256"]
    assert digest(row["environment_snapshot"]) == row["environment_sha256"] == row["environment_sha256_after"]
    return dict(receipt=str(receipt), receipt_sha256=digest(receipt), log=row["log_path"],
                warnings=len(re.findall(r"\bwarning:", Path(row["log_path"]).read_text())))


def verify_success(row, source, obj):
    assert row["exit_code"] == row["raw_exit_code"] == 0
    assert not row["watchdog_reason"] and not row["timed_out"]
    assert Path(row["olean_path"]) == obj and digest(obj) == row["olean_sha256"]
    assert digest(source) == row["source_sha256"] and clean_log(row["log_path"])


supplier_records = {
    row["module"]: (integration, parent_pin, row)
    for row in pv["accepted"] if row["module"] in ("OriginalRelativeLensDetourTarget", "OriginalRelativeLensDetourCore")
}
for m, row in pv["bound_project_suppliers"].items():
    supplier_records[m] = (Path(row["source_repository"]), row["source_commit"], row)
project_bound = {}
for m, (repo, pin, accepted_parent) in supplier_records.items():
    obj = first_object(m)
    assert obj == first_object(m, parent_paths)
    scope = obj.parents[1]
    worktree = scope.parents[2]
    source = scope / "source" / (m + ".lean")
    receipt = Path(accepted_parent["receipt"])
    row = read(receipt)
    evidence = bind_receipt(receipt, row)
    verify_success(row, source, obj)
    for f in (source, receipt, Path(row["source_snapshot"]), Path(row["log_path"])):
        assert git_blob(repo, pin, f.relative_to(worktree).as_posix()) == f.read_bytes(), (m, f)
    if m.startswith("OriginalRelativeLensDetour"):
        assert git_blob(base, parent_proof_pin, source.relative_to(base).as_posix()) == source.read_bytes()
    assert accepted_parent["receipt_sha256"] == evidence["receipt_sha256"]
    assert accepted_parent["object_sha256"] == digest(obj)
    original_paths = paths_of(read(row["environment_snapshot"]))
    assert first_object(m, original_paths) == obj
    for dep in imports(source):
        actual = first_object(dep)
        compiled = first_object(dep, original_paths)
        assert actual == compiled or digest(actual) == digest(compiled), (m, dep)
    project_bound[m] = dict(source=str(source), source_sha256=digest(source), source_commit=pin,
        source_repository=str(repo), object=str(obj), object_sha256=digest(obj),
        environment_snapshot=row["environment_snapshot"], environment_sha256=row["environment_sha256"],
        source_snapshot=row["source_snapshot"], **evidence)

whole_name = "ManifoldArcWholeMove"
whole_obj = first_object(whole_name)
whole_source = whole_obj.with_suffix(".lean")
whole_log = whole_obj.with_name(whole_name + "-all.log")
whole_record = whole_obj.with_name("verification-whole-move.json")
whole_verification = read(whole_record)
whole_pin = "611ef5cffea2c42b666ac9d690cf3b0d47e70126"
whole_path = "research/manifold_arc_realization/ManifoldArcWholeMove.lean"
whole_decl = "Poincare4D.ManifoldArcRealization.manifoldAmbientWindow"
assert whole_obj == first_object(whole_name, parent_paths)
assert git_blob(integration, whole_pin, whole_path) == whole_source.read_bytes()
assert git_blob(integration, whole_pin, str(Path(whole_path).with_name(whole_record.name))) == whole_record.read_bytes()
assert digest(whole_record) == "fb485ddb376fb060a4f31dca3b88987113e6644f09c7739871688bda5b5276a7"
assert digest(whole_source) == whole_verification["sources"][whole_path]
assert digest(whole_source) == "ca4de41deb2968f8952277b31f58c4dfe94b8bb392351421daf9296062e4ca95"
assert digest(whole_obj) == "dcbbfcc9b733c2ee3ee912e1fc953d88c5536da81e7de62dd454c3de8d234cec"
assert whole_verification["pass"] and whole_verification["axioms_standard_only"]
assert whole_decl in whole_verification["public_declarations"]
assert any(r["source"] == whole_path and r["exit_code"] == 0 and r["log_bytes"] == 0
           for r in whole_verification["runs"])
assert not whole_log.read_bytes()
historic_window = dict(source=str(whole_source), source_sha256=digest(whole_source), source_commit=whole_pin,
    object=str(whole_obj), object_sha256=digest(whole_obj), historic_log=str(whole_log),
    historic_log_sha256=digest(whole_log), historic_verification=str(whole_record),
    historic_verification_sha256=digest(whole_record), declaration=whole_decl)

sard_name = "DifferentialGeometry.Analysis.Calculus.Sard"
sard = pv["bound_inherited_sard"]
sard_obj = first_object(sard_name)
assert sard_obj == first_object(sard_name, parent_paths) == Path(sard["object"])
assert digest(sard_obj) == sard["object_sha256"] and digest(sard["source"]) == sard["source_sha256"]
assert digest(sard["inherited_verification"]) == sard["inherited_verification_sha256"]
sard_evidence = Path(sard["inherited_verification"]).parent
project = Path(env["lean"]).parents[3]
assert read(sard_evidence / "source-freeze-snapshot.json")[
    Path(sard["source"]).relative_to(project).as_posix()] == sard["source_sha256"]
assert read(sard_evidence / "fresh-object-hashes.json")[
    sard_obj.resolve().relative_to(project).as_posix()] == sard["object_sha256"]

assert {f.stem for f in (root / "source").glob("*.lean")} == set(modules)
task_path = (Path("coord/lead/tasks") / task_id / "task.json").as_posix()
task = json.loads(git_blob(integration, coord_pin, task_path))
assert task["raw_frozen"] and not task["producer_proved"]
pins = {"proof": task["raw_freeze_commit"], "source": task["raw_source_commit"], "coord": coord_pin}
assert pins == {"proof": "2d15fa8ea9442fa2592031c69d9210d54efd8f51",
                "source": "f1c3def3fd05ba58822824aedcbd3c17cfd2d07c", "coord": coord_pin}
attempts, accepted = [], {}
for receipt in sorted((root / "build").glob("*.json")):
    if not re.fullmatch(r"[A-Za-z][A-Za-z0-9_]*-\d{3,}\.json", receipt.name):
        continue
    row = read(receipt)
    m = row["module"]
    assert m in modules
    source = root / "source" / (m + ".lean")
    obj = root / "objects" / (m + ".olean")
    assert row["command"] == [env["lean"], "-DautoImplicit=false", "-DmaxHeartbeats=8000000",
                               "--root=" + str(root / "source"), str(source), "-o", str(obj)]
    assert row["cwd"] == str(root) and row["wrapper_sha256"] == digest(driver)
    expected_env = old_sha if receipt.name == target + "-001.json" else env_sha
    assert row["environment_sha256"] == expected_env and Path(row["environment_snapshot"]) == archives[expected_env]
    row.update(source=str(source), **bind_receipt(receipt, row))
    attempts.append(row)
    if row["exit_code"] == 0 and row["source_sha256"] == digest(source):
        assert row["warnings"] == 0 and m not in accepted
        verify_success(row, source, obj)
        assert first_object(m) == obj
        row.update(first_object=str(obj), object_sha256=digest(obj), accepted=True)
        accepted[m] = row
    else:
        row["accepted"] = False
assert set(accepted) == set(modules)
assert accepted[target]["environment_sha256"] == old_sha
assert accepted[literal]["source_sha256"] == task["raw_source_sha256"]
for repo, pin in ((base, pins["proof"]), (integration, pins["source"])):
    frozen_evidence = [Path(accepted[m][field]) for m in (target, literal)
                       for field in ("source", "source_snapshot", "receipt", "log")]
    for f in (config, driver, *archives.values(), *frozen_evidence):
        assert git_blob(repo, pin, f.relative_to(base).as_posix()) == f.read_bytes(), f
for earlier, later in zip(modules, modules[1:]):
    assert accepted[earlier]["finished_at"] <= accepted[later]["started_at"]
assert datetime.datetime.fromisoformat(accepted[core]["started_at"]) >= datetime.datetime.fromisoformat(task["last_checked_at"])
for m in (target, literal, core, main):
    log = Path(accepted[m]["log"]).read_text()
    ax, = re.findall(r"depends on axioms: \[([^\]]*)\]", log)
    assert [a.strip() for a in ax.split(",")] == std3

direct_imports = {}
for m, row in accepted.items():
    assert not any((p / (m + suffix)).is_file() for p in (*parent_paths, lean_lib)
                   for suffix in (".lean", ".olean"))
    source = Path(row["source"])
    direct_imports[m] = {}
    for dep in imports(source):
        obj = first_object(dep)
        if dep not in modules:
            assert first_object(dep, parent_paths) == obj
        direct_imports[m][dep] = dict(first_object=str(obj), sha256=digest(obj))
    code = re.sub(r"/-.*?-/", "", source.read_text(), flags=re.S)
    code = re.sub(r'--[^\n]*|#print axioms[^\n]*|"[^"]*"', "", code)
    assert not re.search(r"\b(sorry|admit|sorryAx|axiom|unsafe|partial|implemented_by)\b", code)

gate = Path(accepted[audit]["log"]).read_text()
summary, = re.findall(
    r"^ALL (\d+) private (\d+) generated (\d+) CLOSURE (\d+) SUPPLIERS (\d+) EXACT_TARGETS (\d+) LITERALS (\d+) STD3 #\[propext, Classical.choice, Quot.sound\]$",
    gate, re.M)
owned, private, generated, closure, suppliers, exact, literals = map(int, summary)
assert (exact, literals) == (1, 1) and closure > 0
assert len(re.findall(r"^AUDIT ", gate, re.M)) == owned
namespace = "Poincare4D.ActualOriginalQtSafeMatchedWindow."
proof = namespace + "originalQtSafeMatchedWindowTarget_holds"
raw = namespace + "originalQtSafeMatchedWindowTarget"
inline = namespace + "originalQtSafeMatchedWindowTarget_literal"
consumer = namespace + "exact_raw_original_qt_safe_matched_window"
assert f"SUPPLIED {proof} {raw} LITERAL {inline}" in gate.splitlines()
assert f"EXACT_LITERAL_CONSUMER {consumer} {proof} {inline}" in gate.splitlines()
assert len(re.findall(r"^SUPPLIED ", gate, re.M)) == exact
assert len(re.findall(r"^EXACT_LITERAL_CONSUMER ", gate, re.M)) == 1
audit_code = (root / "source" / (audit + ".lean")).read_text()
declared, = re.findall(r"let required : Array Name := #\[(.*?)\]", audit_code, re.S)
required = set(re.findall(r"`([A-Za-z0-9_.]+)", declared))
provider_rows = re.findall(r"^PROVIDER (\S+) (\S+)$", gate, re.M)
actual = {name: m for m, name in provider_rows}
assert len(provider_rows) == suppliers == len(actual) == 12 and set(actual) == required
assert actual[whole_decl] == whole_name
assert actual["Poincare4D.ActualOriginalRelativeLensDetour.originalRelativeLensDetourTarget_holds"] == "OriginalRelativeLensDetourCore"
providers = []
for m, name in provider_rows:
    obj = first_object(m)
    assert obj == first_object(m, parent_paths)
    if m == whole_name:
        binding = historic_window
    elif m == sard_name:
        binding = sard
    else:
        binding = project_bound.get(m)
    if binding is None:
        assert m.startswith("Mathlib."), (m, name)
    else:
        assert str(obj) == binding["object"] and digest(obj) == binding["object_sha256"]
    providers.append(dict(module=m, name=name, object=str(obj), sha256=digest(obj)))

report = dict(
    status="AUTHOR_COMPILED_SOURCE_BOUND_STD3_ACTUAL_ORIGINAL_QT_SAFE_MATCHED_WINDOW",
    author="root desktop Codex", verification_author="/root/native_pairs_gate", task=task_id,
    at=datetime.datetime.now(datetime.timezone.utc).isoformat(),
    accepted=[accepted[m] for m in modules], accepted_mathematical_modules=4, accepted_gate_modules=1,
    owned=owned, private=private, generated=generated, actual_closure=closure,
    exact_targets=exact, full_literals=literals, standard_axioms=std3, suppliers=providers,
    exact_raw_pins=pins, direct_imports=direct_imports, first_object_aliases=aliases,
    bound_project_suppliers=project_bound, bound_inherited_sard=sard, bound_historic_window=historic_window,
    parent_verification=dict(path=str(parent_verification), commit=parent_pin, sha256=digest(parent_verification)),
    parent_environment=dict(path=str(parent_cfg), sha256=parent_sha, paths=len(parent_paths)),
    target_environment=dict(path=str(archives[old_sha]), sha256=old_sha, paths=len(paths)),
    proof_environment=dict(path=str(config), sha256=env_sha, paths=len(paths)),
    descriptive_environment_correction=change, effective_environment_unchanged=True,
    attempts_preserved=attempts, official_compiler_calls=len(attempts),
    failed_attempts=sum(row["exit_code"] != 0 for row in attempts),
    guard_hits=sum(bool(row["watchdog_reason"]) for row in attempts),
    exact_same_relative_lens_and_original_witness_retained=True,
    same_chart_composed_with_h1_and_restricted_off_Q_union_Qt=True,
    entire_closed_axis_pointwise_forward_and_inverse=True,
    compact_Q_explicit_input=True, additional_original_cap_finger_or_witness_proved=False,
    original_theorem_complete=False, independent_source_semantic_review="PASS",
    independent_recompile_performed=False,
)
output = root / "VERIFICATION.json"
output.write_text(json.dumps(report, indent=2) + "\n")
print("PASS", len(accepted), "modules; closure", closure, "VERIFICATION", digest(output))
