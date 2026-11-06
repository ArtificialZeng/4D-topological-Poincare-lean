#!/usr/bin/env python3
"""Bind the same terminal relative lens and its exact Lean supply chain."""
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
stem = "OriginalRelativeLensGeometry"
target, literal, core, main = (stem + s for s in ("Target", "Literal", "Core", "Main"))
audit = "Audit" + stem
modules = (target, literal, core, main, audit)
task_id = "CX-ORIGINAL-RELATIVE-LENS-GEOMETRY-20261107"
std3 = ["propext", "Classical.choice", "Quot.sound"]
env_sha = "80f5a09cfc9716dd53a84ba34cfecd39e3db7e528a7c03c95374cdd37f8e7efe"
parent_sha = "55e7b81a6f8b192f7247c767a51a810e46a1635685725fd4f2b2574a705c7cfb"
parent_scope = root.parent / "actual_original_qt_safe_matched_window"
parent_pin = "d38f7be9c2bb36421b6497a5ec2f5cbf89d429ed"
parent_proof_pin = "f1ad9dfed9751db78893df56833dd9b457a28dc6"
coord_pin = "9cd55849f73a2dccb3c442cec56189d5dda742d0"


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
env_archive = archive / (env_sha + ".json")
assert digest(env_archive) == env_sha and env_archive.read_bytes() == config.read_bytes()
parent_cfg = parent_scope / "environment/environment.json"
assert Path(env["parent_environment"]["path"]) == parent_cfg
assert digest(parent_cfg) == env["parent_environment"]["sha256"] == parent_sha
assert git_blob(integration, parent_pin, parent_cfg.relative_to(base).as_posix()) == parent_cfg.read_bytes()
parent = read(parent_cfg)
paths, parent_paths = paths_of(env), paths_of(parent)
assert len(paths) == 1702 and len(parent_paths) == 1700
assert paths == (root / "objects", root / "source", *parent_paths)
assert not env.get("added_dependency_paths") and env["entire_parent_preserved"]
assert digest(driver) == digest(parent_cfg.with_name("build.py"))
for field in ("lean", "watchdog", "explicit_module_aliases", "compatibility_overlay_sha256"):
    assert env[field] == parent[field]
assert env["watchdog"]["timeout_seconds"] == 240
assert env["watchdog"]["rss_limit_bytes"] == 8589934592
lean_lib = Path(env["lean"]).parent.parent / "lib/lean"


def first_object(module, search=paths):
    rel = Path(module.replace(".", "/") + ".olean")
    return next(p / rel for p in (*search, lean_lib) if (p / rel).is_file())


parent_verification = parent_scope / "VERIFICATION.json"
assert git_blob(integration, parent_pin, parent_verification.relative_to(base).as_posix()) == parent_verification.read_bytes()
assert digest(parent_verification) == "1fcd7d3e4c3a2005a54b359e968a61f7e5cd13260c8ed1aad1441a4501f37d69"
pv = read(parent_verification)
assert pv["standard_axioms"] == std3 and pv["entire_closed_axis_pointwise_forward_and_inverse"]
assert pv["same_chart_composed_with_h1_and_restricted_off_Q_union_Qt"]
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
    for row in pv["accepted"] if row["module"] in ("OriginalQtSafeMatchedWindowTarget", "OriginalQtSafeMatchedWindowCore")
}
for m, row in pv["bound_project_suppliers"].items():
    supplier_records[m] = (Path(row["source_repository"]), row["source_commit"], row)
selfpairs_name = "ActualSelfPairsTarget"
selfpairs_receipt = first_object(selfpairs_name).parents[1] / "build/ActualSelfPairsTarget-002.json"
selfpairs_data = read(selfpairs_receipt)
assert selfpairs_data["source_sha256"] == "163399229ee659b836b12e521bcd2d53efc2ad75dcba9b0b3992df1abec00d7f"
supplier_records[selfpairs_name] = (integration, "034f4284bf30d375cb48ff53a0efe9040d9d2159",
    dict(receipt=str(selfpairs_receipt), receipt_sha256=digest(selfpairs_receipt),
         object_sha256=selfpairs_data["olean_sha256"]))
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
    if m.startswith("OriginalQtSafeMatchedWindow"):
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

# Bind the exact library providers and their actual first-loaded artifacts.
library_bound = {}
library_modules = {
    "Mathlib.Topology.Separation.Regular": ("formal/.lake/packages/mathlib", "56a005855ea17e0b0958f73ec801ae140b0a1679"),
    "Mathlib.Geometry.Manifold.MFDeriv.Basic": ("formal/.lake/packages/mathlib", "56a005855ea17e0b0958f73ec801ae140b0a1679"),
    "DifferentialGeometry.Topology.VectorField.PartialDiffeomorphLinearization":
        ("differential-geometry", "fd2f07fba4c6c102ba626c59153ad98da8f0d442"),
}
for name, (repo_rel, pin) in library_modules.items():
    repo = project / "stable435" / repo_rel
    rel = Path(name.replace(".", "/"))
    source = repo / rel.with_suffix(".lean")
    obj = first_object(name)
    assert obj == first_object(name, parent_paths)
    assert obj.resolve() == repo / ".lake/build/lib/lean" / rel.with_suffix(".olean")
    assert git_blob(repo, pin, rel.with_suffix(".lean").as_posix()) == source.read_bytes()
    library_bound[name] = dict(source=str(source), source_sha256=digest(source),
        source_repository=str(repo), source_commit=pin, object=str(obj), object_sha256=digest(obj))

assert {f.stem for f in (root / "source").glob("*.lean")} == set(modules)
task_path = (Path("coord/lead/tasks") / task_id / "task.json").as_posix()
task = json.loads(git_blob(integration, coord_pin, task_path))
assert task["raw_frozen"] and not task["producer_proved"]
pins = {"proof": task["raw_freeze_commit"], "source": task["raw_source_commit"], "coord": coord_pin}
assert pins == {"proof": "654cb6750e41d9a629d1d9e14b36aa418cae6ab7",
                "source": "c5aa7f5414076b2b45416a004931930aaaa043ba", "coord": coord_pin}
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
    assert row["environment_sha256"] == env_sha and Path(row["environment_snapshot"]) == env_archive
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
assert accepted[literal]["source_sha256"] == task["raw_source_sha256"]
reviewed_core_sha = "8a204f6480bed642e8ad744b2afb0df13c504f59bda2ba4b1368475091cfff81"
assert accepted[core]["source_sha256"] == reviewed_core_sha
for repo, pin in ((base, pins["proof"]), (integration, pins["source"])):
    frozen_evidence = [Path(accepted[m][field]) for m in (target, literal)
                       for field in ("source", "source_snapshot", "receipt", "log")]
    for f in (config, driver, env_archive, *frozen_evidence):
        assert git_blob(repo, pin, f.relative_to(base).as_posix()) == f.read_bytes(), f
for earlier, later in zip(modules, modules[1:]):
    assert accepted[earlier]["finished_at"] <= accepted[later]["started_at"]
assert datetime.datetime.fromisoformat(accepted[core]["started_at"]) >= datetime.datetime.fromisoformat(task["last_checked_at"])
for m in (target, literal, core, main):
    log = Path(accepted[m]["log"]).read_text()
    ax, = re.findall(r"depends on axioms: \[([^\]]*)\]", log)
    assert [a.strip() for a in ax.split(",")] == std3

parent_target = Path(project_bound["OriginalQtSafeMatchedWindowTarget"]["source"]).read_text()
parent_body = parent_target.split("def originalQtSafeMatchedWindowTarget : Prop :=\n")[1].split("\n\n\nend")[0]
raw_source = Path(accepted[target]["source"]).read_text()
raw_body = raw_source.split("def originalRelativeLensGeometryTarget : Prop :=\n")[1].split("\n\nend")[0]
prior_input_end = "    IsCompact Q →"
new_input_start = "    IsOpen O →"
new_parameters = "(d : ℂ → ieSet T v) (O : Set ℂ) "
delta_start = " ∧\n                ContMDiff IPlane JFour ∞ (B 1)"
inherited_body = raw_body.split(delta_start)[0]
inherited_body = (inherited_body.split(new_input_start)[0] + prior_input_end
                  + inherited_body.split(prior_input_end)[1]).replace(new_parameters, "")
assert inherited_body == parent_body
literal_source = Path(accepted[literal]["source"]).read_text()
inline_body = literal_source.split("originalRelativeLensGeometryTarget ↔\n")[1].split(" := Iff.rfl")[0]
main_source = Path(accepted[main]["source"]).read_text()
consumer_body = main_source.split("theorem exact_raw_original_relative_lens_geometry :\n")[1].split(" :=\n  originalRelativeLensGeometryTarget_literal.mp")[0]
assert raw_body == inline_body == consumer_body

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
namespace = "Poincare4D.ActualOriginalRelativeLensGeometry."
proof = namespace + "originalRelativeLensGeometryTarget_holds"
raw = namespace + "originalRelativeLensGeometryTarget"
inline = namespace + "originalRelativeLensGeometryTarget_literal"
consumer = namespace + "exact_raw_original_relative_lens_geometry"
assert f"SUPPLIED {proof} {raw} LITERAL {inline}" in gate.splitlines()
assert f"EXACT_LITERAL_CONSUMER {consumer} {proof} {inline}" in gate.splitlines()
assert len(re.findall(r"^SUPPLIED ", gate, re.M)) == exact
assert len(re.findall(r"^EXACT_LITERAL_CONSUMER ", gate, re.M)) == 1
audit_code = (root / "source" / (audit + ".lean")).read_text()
declared, = re.findall(r"let required : Array Name := #\[(.*?)\]", audit_code, re.S)
required = set(re.findall(r"`([A-Za-z0-9_.]+)", declared))
provider_rows = re.findall(r"^PROVIDER (\S+) (\S+)$", gate, re.M)
actual = {name: m for m, name in provider_rows}
assert len(provider_rows) == suppliers == len(actual) == 18 and set(actual) == required
assert actual[whole_decl] == whole_name
assert actual["Poincare4D.ActualOriginalQtSafeMatchedWindow.originalQtSafeMatchedWindowTarget_holds"] == "OriginalQtSafeMatchedWindowCore"
assert actual["Poincare4D.ActualImmersionSelfPairs.selfPairs"] == selfpairs_name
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
        binding = project_bound.get(m) or library_bound.get(m)
    assert binding is not None, (m, name)
    assert str(obj) == binding["object"] and digest(obj) == binding["object_sha256"]
    providers.append(dict(module=m, name=name, object=str(obj), sha256=digest(obj)))

report = dict(
    status="AUTHOR_COMPILED_SOURCE_BOUND_STD3_ACTUAL_ORIGINAL_RELATIVE_LENS_GEOMETRY",
    author="/root/native_pairs_gate", verification_author="/root/native_pairs_gate", task=task_id,
    at=datetime.datetime.now(datetime.timezone.utc).isoformat(),
    accepted=[accepted[m] for m in modules], accepted_mathematical_modules=4, accepted_gate_modules=1,
    owned=owned, private=private, generated=generated, actual_closure=closure,
    exact_targets=exact, full_literals=literals, standard_axioms=std3, suppliers=providers,
    exact_raw_pins=pins, direct_imports=direct_imports, first_object_aliases=aliases,
    bound_project_suppliers=project_bound, bound_library_suppliers=library_bound,
    bound_inherited_sard=sard, bound_historic_window=historic_window,
    parent_verification=dict(path=str(parent_verification), commit=parent_pin, sha256=digest(parent_verification)),
    parent_environment=dict(path=str(parent_cfg), sha256=parent_sha, paths=len(parent_paths)),
    proof_environment=dict(path=str(config), sha256=env_sha, paths=len(paths)),
    attempts_preserved=attempts, official_compiler_calls=len(attempts),
    failed_attempts=sum(row["exit_code"] != 0 for row in attempts),
    guard_hits=sum(bool(row["watchdog_reason"]) for row in attempts),
    exact_predecessor_tuple_same_original_witness_and_qt_safe_chart_retained=True,
    original_parent_raw_body_exact_after_removing_declared_input_output_delta=True,
    terminal_lens_global_smoothness_and_closed_lens_derivative_injectivity=True,
    compactly_controlled_enlarged_source_room_proved=True,
    frontier_and_original_cap_hit_source_germs_preserved=True,
    literal_self_and_mixed_source_pairs_and_protected_fibers_preserved=True,
    original_qt_safe_cap_finger_or_updated_original_witness_proved=False,
    original_theorem_complete=False,
    independent_source_semantic_review=dict(reviewer="/root", status="PASS", core_source_sha256=reviewed_core_sha),
    independent_recompile_performed=False,
)
output = root / "VERIFICATION.json"
output.write_text(json.dumps(report, indent=2) + "\n")
print("PASS", len(accepted), "modules; closure", closure, "VERIFICATION", digest(output))
