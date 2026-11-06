#!/usr/bin/env python3
"""Bind the old-environment raw and actual same-chart protected ambient detour."""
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
stem = "OriginalQtProtectedAmbientDetour"
target, literal, core, main = (stem + s for s in ("Target", "Literal", "Core", "Main"))
audit = "Audit" + stem
modules = (target, literal, core, main, audit)
std3 = ["propext", "Classical.choice", "Quot.sound"]
old_sha = "1b0716c8716afbe231ecd55ec68ca8b7d6e4df75e7a434907796f73a8aa64456"
new_sha = "5feb9d799af412b2c88c529a6166eb92fd4be76cb7118d22c9b77ea61854e15f"
parent_sha = "79d7b0cf91de15c9af7693180e473fe24e67e0a1f32eeff87c871b6f67edfdf6"
helper = root.parent / "actual_native_protected_normal_axis_detour"
helper_pin = "af12f4caf3d7ebab50cab94e2a101db1787a273b"
normal = root.parent / "actual_original_marked_torus_small_normal_exclusion"
normal_pin = "3361d6080ba376ffdbce3477d7d19d046cdc482e"
middle = root.parent / "actual_original_qt_piping_middle_room"
middle_pin = "9df79de315d8bb868a8766693500b8c0933fb98e"
ambient_pin = "adef60ad1baf0d213d91ff41201e0b220ccfe773"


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
assert digest(config) == new_sha
snapshots = {sha: archive / (sha + ".json") for sha in (old_sha, new_sha)}
for sha, path in snapshots.items():
    assert digest(path) == sha
assert snapshots[new_sha].read_bytes() == config.read_bytes()
old = read(snapshots[old_sha])
parent_cfg = Path(env["parent_environment"]["path"])
assert digest(parent_cfg) == env["parent_environment"]["sha256"] == parent_sha
assert env["parent_environment"] == old["parent_environment"]
parent = read(parent_cfg)
paths, old_paths, parent_paths = paths_of(env), paths_of(old), paths_of(parent)
added = (helper / "objects", helper / "source")
assert len(paths) == 1696 and len(old_paths) == 1694 and len(parent_paths) == 1692
assert old_paths == (root / "objects", root / "source", *parent_paths)
assert paths == old_paths + added
assert not set(added) & set(old_paths)
assert tuple(map(Path, env["added_dependency_paths"])) == added
append = env["post_raw_dependency_append"]
assert append["previous_environment_sha256"] == old_sha
assert append["explicit_alias"] == "NativeProtectedPerturbationCompat"
assert Path(append["supplier_core_receipt"]) == helper / "build/NativeProtectedNormalAxisDetourCore-002.json"
assert digest(driver) == digest(parent_cfg.with_name("build.py"))
for field in ("lean", "watchdog", "explicit_module_aliases", "compatibility_overlay_sha256"):
    assert env[field] == old[field] == parent[field]
assert env["watchdog"]["timeout_seconds"] == 240
assert env["watchdog"]["rss_limit_bytes"] == 8589934592
assert env["entire_parent_preserved"] and old["entire_parent_preserved"]
lean_lib = Path(env["lean"]).parent.parent / "lib/lean"
appended_artifacts = []
for directory in added:
    for f in sorted(directory.rglob("*")):
        if f.is_file() and f.suffix in (".lean", ".olean"):
            rel = f.relative_to(directory)
            assert not any((p / rel).is_file() for p in (*old_paths, lean_lib)), f
            appended_artifacts.append(dict(path=str(f), sha256=digest(f)))
assert len(appended_artifacts) == 12


def first_object(module, search=paths):
    rel = Path(module.replace(".", "/") + ".olean")
    return next(p / rel for p in (*search, lean_lib) if (p / rel).is_file())


aliases = {}
for m in ["SmoothInverse", *env["explicit_module_aliases"]]:
    obj = first_object(m)
    assert obj == first_object(m, old_paths) == first_object(m, parent_paths)
    if m in env["explicit_module_aliases"]:
        a = env["explicit_module_aliases"][m]
        assert digest(obj) == a["sha256"] == digest(a["original_object"])
    aliases[m] = dict(object=str(obj), sha256=digest(obj))
assert aliases["SmoothInverse"]["sha256"] == "4507956da7a578eee10d4c9401797f5202773423fe1af1429647ff72fffc6edc"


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


supplier_pins = {
    "OriginalImmersionCapPairTarget": ("6fcb16f098899eb31ee85e592cda16120684e3a3", 3),
    "OriginalQtPipingMiddleRoomCore": (middle_pin, 2),
    "OriginalMarkedTorusSmallNormalExclusionCore": (normal_pin, 4),
    "NativeProtectedNormalAxisDetourCore": (helper_pin, 2),
    "NativeProtectedNormalAxisDetourTarget": (helper_pin, 2),
    "NativeProtectedPerturbationCompat": (helper_pin, 1),
    "CompactChartAmbientMain": (ambient_pin, 1),
    "CompactChartAmbientTarget": (ambient_pin, 1),
}
project_bound = {}
for m, (pin, number) in supplier_pins.items():
    obj = first_object(m)
    scope = obj.parents[1]
    source = scope / "source" / (m + ".lean")
    receipt = scope / "build" / f"{m}-{number:03d}.json"
    row = read(receipt)
    evidence = bind_receipt(receipt, row)
    verify_success(row, source, obj)
    for f in (source, receipt, Path(row["source_snapshot"]), Path(row["log_path"])):
        assert git_blob(integration, pin, f.relative_to(base).as_posix()) == f.read_bytes(), (m, f)
    original_paths = paths_of(read(row["environment_snapshot"]))
    assert first_object(m, original_paths) == obj
    for dep in imports(source):
        actual = first_object(dep)
        compiled = first_object(dep, original_paths)
        assert actual == compiled or digest(actual) == digest(compiled), (m, dep)
    project_bound[m] = dict(source=str(source), source_sha256=digest(source), source_commit=pin,
        object=str(obj), object_sha256=digest(obj), environment_snapshot=row["environment_snapshot"],
        environment_sha256=row["environment_sha256"], source_snapshot=row["source_snapshot"], **evidence)

upstream = {}
for scope, pin in ((helper, helper_pin), (normal, normal_pin), (middle, middle_pin),
                   (root.parent / "actual_compact_chart_ambient_extension", ambient_pin)):
    record = scope / "VERIFICATION.json"
    assert git_blob(integration, pin, record.relative_to(base).as_posix()) == record.read_bytes()
    upstream[scope.name] = dict(commit=pin, path=str(record), sha256=digest(record))
helper_evidence = read(helper / "VERIFICATION.json")
normal_evidence = read(normal / "VERIFICATION.json")
assert helper_evidence["standard_axioms"] == normal_evidence["standard_axioms"] == std3
assert helper_evidence["entire_closed_axis_reaches_open_avoidance_region"]
assert helper_evidence["actual_ambient_diffeomorphisms_with_jointly_smooth_inverse"]

alias_name = "NativeProtectedPerturbationCompat"
alias = helper_evidence["bound_parent_suppliers"][alias_name]
assert alias["local_alias"] == alias_name
assert alias["original_module"] == "DifferentialGeometry.Topology.Diffeomorph.Perturbation"
alias_source = Path(project_bound[alias_name]["source"])
assert digest(alias_source) == alias["source_sha256"] == digest(alias["canonical_source"]) == digest(alias["vendored_source"])
assert git_blob(base, alias["vendor_source_commit"], Path(alias["vendored_source"]).relative_to(base).as_posix()) == alias_source.read_bytes()
historic_receipt = read(alias["historic_receipt"])
assert digest(alias["historic_receipt"]) == alias["historic_receipt_sha256"]
assert digest(alias["historic_object"]) == alias["historic_object_sha256"] == historic_receipt["olean_sha256"]
assert digest(historic_receipt["source_snapshot"]) == alias["source_sha256"]
assert digest(historic_receipt["environment_snapshot"]) == historic_receipt["environment_sha256"]
assert digest(historic_receipt["log_path"]) == historic_receipt["log_sha256"]
assert historic_receipt["exit_code"] == 0
assert len(alias["unchanged_import_objects"]) == 8
for m, evidence in alias["unchanged_import_objects"].items():
    obj = first_object(m)
    assert obj == first_object(m, old_paths) == Path(evidence["current"])
    assert digest(obj) == evidence["sha256"] == digest(evidence["historic"])
assert not any((p / "DifferentialGeometry/Topology/Diffeomorph/Perturbation.olean").is_file() for p in paths)
aliases[alias_name] = dict(original_module=alias["original_module"], source_sha256=alias["source_sha256"],
    historic_receipt=alias["historic_receipt"], historic_receipt_sha256=alias["historic_receipt_sha256"],
    object=project_bound[alias_name]["object"], sha256=project_bound[alias_name]["object_sha256"])

sard_name = "DifferentialGeometry.Analysis.Calculus.Sard"
sard = normal_evidence["bound_parent_suppliers"][sard_name]
sard_obj = first_object(sard_name)
assert sard_obj == first_object(sard_name, old_paths) == Path(sard["object"])
assert digest(sard_obj) == sard["object_sha256"]
assert digest(sard["source"]) == sard["source_sha256"]
assert digest(sard["inherited_verification"]) == sard["inherited_verification_sha256"]
sard_evidence = Path(sard["inherited_verification"]).parent
project = Path(env["lean"]).parents[3]
assert read(sard_evidence / "source-freeze-snapshot.json")[
    Path(sard["source"]).relative_to(project).as_posix()] == sard["source_sha256"]
assert read(sard_evidence / "fresh-object-hashes.json")[
    sard_obj.resolve().relative_to(project).as_posix()] == sard["object_sha256"]

assert {f.stem for f in (root / "source").glob("*.lean")} == set(modules)
task = read(integration / "coord/lead/tasks" / env["task_id"] / "task.json")
pins = {"proof": task["raw_freeze_commit"], "source": task["raw_source_commit"]}
assert pins == {"proof": "fe0d1fdb67a0b27969c94512a7e0d3729772d389",
                "source": "3020e6e1e90645af492d89721f987bd3c5700e7c"}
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
    expected = old_sha if m in (target, literal) else new_sha
    assert row["environment_sha256"] == expected and Path(row["environment_snapshot"]) == snapshots[expected]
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
assert any(Path(r["receipt"]).name == core + "-001.json" and r["exit_code"] != 0 for r in attempts)
assert accepted[literal]["source_sha256"] == task["raw_source_sha256"]
for repo, pin in ((base, pins["proof"]), (integration, pins["source"])):
    assert git_blob(repo, pin, config.relative_to(base).as_posix()) == snapshots[old_sha].read_bytes()
    for m in (target, literal):
        src = Path(accepted[m]["source"])
        assert git_blob(repo, pin, src.relative_to(base).as_posix()) == src.read_bytes()
for earlier, later in zip(modules, modules[1:]):
    assert accepted[earlier]["finished_at"] <= accepted[later]["started_at"]

direct_imports = {}
for m, row in accepted.items():
    assert not any((p / (m + suffix)).is_file() for p in (*parent_paths, *added, lean_lib)
                   for suffix in (".lean", ".olean"))
    source = Path(row["source"])
    direct_imports[m] = {}
    for dep in imports(source):
        obj = first_object(dep)
        if dep != "NativeProtectedNormalAxisDetourCore":
            assert first_object(dep, old_paths) == obj
        direct_imports[m][dep] = dict(first_object=str(obj), sha256=digest(obj))
    code = re.sub(r"/-.*?-/", "", source.read_text(), flags=re.S)
    code = re.sub(r'--[^\n]*|#print axioms[^\n]*|"[^"]*"', "", code)
    assert not re.search(r"\b(sorry|admit|sorryAx|axiom|unsafe|partial|implemented_by)\b", code)

gate = Path(accepted[audit]["log"]).read_text()
summary, = re.findall(
    r"^ALL (\d+) private (\d+) generated (\d+) CLOSURE (\d+) SUPPLIERS (\d+) EXACT_TARGETS (\d+) LITERALS (\d+) STD3 #\[propext, Classical.choice, Quot.sound\]$",
    gate, re.M)
owned, private, generated, closure, suppliers, exact, literals = map(int, summary)
assert (suppliers, exact, literals) == (8, 1, 1) and closure > 0
assert len(re.findall(r"^AUDIT ", gate, re.M)) == owned
namespace = "Poincare4D.ActualOriginalQtProtectedAmbientDetour."
proof = namespace + "originalQtProtectedAmbientDetourTarget_holds"
raw = namespace + "originalQtProtectedAmbientDetourTarget"
inline = namespace + "originalQtProtectedAmbientDetourTarget_literal"
consumer = namespace + "exact_raw_original_qt_protected_ambient_detour"
assert f"SUPPLIED {proof} {raw} LITERAL {inline}" in gate.splitlines()
assert f"EXACT_LITERAL_CONSUMER {consumer} {proof} {inline}" in gate.splitlines()
assert len(re.findall(r"^SUPPLIED ", gate, re.M)) == exact
assert len(re.findall(r"^EXACT_LITERAL_CONSUMER ", gate, re.M)) == 1
required = {
    "Poincare4D.ActualOriginalImmersionCapPair.OriginalImmersionWitness": "OriginalImmersionCapPairTarget",
    "Poincare4D.ActualOriginalQtPipingMiddleRoom.originalQtPipingMiddleRoomTarget_holds": "OriginalQtPipingMiddleRoomCore",
    "Poincare4D.ActualOriginalMarkedTorusSmallNormalExclusion.originalMarkedTorusSmallNormalExclusionTarget_holds": "OriginalMarkedTorusSmallNormalExclusionCore",
    "Poincare4D.ActualNativeProtectedNormalAxisDetour.nativeProtectedNormalAxisDetourTarget_holds": "NativeProtectedNormalAxisDetourCore",
    "Poincare4D.ActualCompactChartAmbientExtension.compactChartAmbientExtensionTarget_holds": "CompactChartAmbientMain",
    "ContDiffOn.addHaar_image_eq_zero_of_finrank_lt": sard_name,
    "Diffeomorph.addLipschitzIsotopy": alias_name,
    "Diffeomorph.contDiff_addLipschitzIsotopy_symm": alias_name,
}
provider_rows = re.findall(r"^PROVIDER (\S+) (\S+)$", gate, re.M)
assert len(provider_rows) == suppliers and {name: m for m, name in provider_rows} == required
providers = []
for m, name in provider_rows:
    obj = first_object(m)
    b = sard if m == sard_name else project_bound[m]
    assert str(obj) == b["object"] and digest(obj) == b["object_sha256"]
    providers.append(dict(module=m, name=name, object=str(obj), sha256=digest(obj)))

report = dict(
    status="AUTHOR_COMPILED_SOURCE_BOUND_STD3_ACTUAL_ORIGINAL_QT_PROTECTED_AMBIENT_DETOUR",
    author="root desktop Codex", verification_author="/root/native_pairs_gate", task=env["task_id"],
    at=datetime.datetime.now(datetime.timezone.utc).isoformat(),
    accepted=[accepted[m] for m in modules], accepted_mathematical_modules=4, accepted_gate_modules=1,
    owned=owned, private=private, generated=generated, actual_closure=closure,
    exact_targets=exact, full_literals=literals, standard_axioms=std3, suppliers=providers,
    exact_raw_pins=pins, direct_imports=direct_imports, first_object_aliases=aliases,
    bound_project_suppliers=project_bound, bound_inherited_sard=sard, upstream_verification=upstream,
    parent_environment=dict(path=str(parent_cfg), sha256=parent_sha, paths=len(parent_paths)),
    raw_environment=dict(path=str(snapshots[old_sha]), sha256=old_sha, paths=len(old_paths)),
    proof_environment=dict(path=str(config), sha256=new_sha, paths=len(paths)),
    appended_supplier_paths=list(map(str, added)), appended_source_and_objects=appended_artifacts,
    attempts_preserved=attempts, official_compiler_calls=len(attempts),
    failed_attempts=sum(row["exit_code"] != 0 for row in attempts),
    guard_hits=sum(bool(row["watchdog_reason"]) for row in attempts),
    exact_old_original_witness_and_middle_room_retained=True,
    same_chart_compactly_supported_ambient_detour_with_joint_inverse_proved=True,
    whole_original_arc_qt_free_at_terminal_time=True,
    original_closed_end_traces_fixed_and_protected_ambient_germs_preserved=True,
    relative_lens_pasting_qt_safe_cap_finger_and_new_original_witness_proved=False,
    original_theorem_complete=False, independent_recompile_performed=False,
)
output = root / "VERIFICATION.json"
output.write_text(json.dumps(report, indent=2) + "\n")
print("PASS", len(accepted), "modules; closure", closure, "VERIFICATION", digest(output))
