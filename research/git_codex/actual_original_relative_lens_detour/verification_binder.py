#!/usr/bin/env python3
"""Bind exact relative lens pasting, inherited suppliers, and all Lean receipts."""
import datetime
import hashlib
import json
from pathlib import Path
import re
import subprocess

root = Path(__file__).resolve().parent
base = root.parents[2]
integration = base.parent / "integration"
disk_repo = base.parent / "codex-2"
config = root / "environment/environment.json"
driver = root / "environment/build.py"
stem = "OriginalRelativeLensDetour"
target, literal, core, main = (stem + s for s in ("Target", "Literal", "Core", "Main"))
audit = "Audit" + stem
modules = (target, literal, core, main, audit)
task_id = "CX-ORIGINAL-RELATIVE-LENS-DETOUR-20261107"
std3 = ["propext", "Classical.choice", "Quot.sound"]
env_sha = "8dbb5d33b635f67d835a78e4110ddb97c827c291ac0484f92a688d98b46c21f6"
parent_sha = "5feb9d799af412b2c88c529a6166eb92fd4be76cb7118d22c9b77ea61854e15f"
parent_scope = root.parent / "actual_original_qt_protected_ambient_detour"
parent_pin = "c6a4a668d7b8f6b8284b92cc88cc8677b5ddee87"
parent_proof_pin = "b3a24a7c9d62cf733e5f8b3d6883c6850efc8f4e"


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
assert digest(config) == env_sha and env["task"] == task_id and Path(env["scope"]) == root
env_archive = root / "environment/archive" / (env_sha + ".json")
assert env_archive.read_bytes() == config.read_bytes()
parent_cfg = parent_scope / "environment/environment.json"
assert digest(parent_cfg) == env["parent_environment_sha256"] == parent_sha
assert git_blob(integration, parent_pin, parent_cfg.relative_to(base).as_posix()) == parent_cfg.read_bytes()
parent = read(parent_cfg)
paths, parent_paths = paths_of(env), paths_of(parent)
assert len(paths) == 1698 and len(parent_paths) == 1696
assert paths == (root / "objects", root / "source", *parent_paths)
assert digest(driver) == digest(parent_cfg.with_name("build.py"))
for field in ("lean", "watchdog", "explicit_module_aliases", "compatibility_overlay_sha256",
              "parent_environment", "added_dependency_paths", "post_raw_dependency_append"):
    assert env[field] == parent[field]
assert env["watchdog"]["timeout_seconds"] == 240
assert env["watchdog"]["rss_limit_bytes"] == 8589934592
assert env["entire_parent_preserved"]
lean_lib = Path(env["lean"]).parent.parent / "lib/lean"


def first_object(module, search=paths):
    rel = Path(module.replace(".", "/") + ".olean")
    return next(p / rel for p in (*search, lean_lib) if (p / rel).is_file())


parent_verification = parent_scope / "VERIFICATION.json"
assert git_blob(integration, parent_pin, parent_verification.relative_to(base).as_posix()) == parent_verification.read_bytes()
assert digest(parent_verification) == "e0533e9ae9c89c60f89af16c4f151cc19294ea462c96aec465790fc9d9e8052a"
pv = read(parent_verification)
assert pv["standard_axioms"] == std3 and pv["whole_original_arc_qt_free_at_terminal_time"]
assert pv["same_chart_compactly_supported_ambient_detour_with_joint_inverse_proved"]
aliases = {}
for m in ["SmoothInverse", *env["explicit_module_aliases"], "NativeProtectedPerturbationCompat"]:
    obj = first_object(m)
    assert obj == first_object(m, parent_paths)
    if m in env["explicit_module_aliases"]:
        a = env["explicit_module_aliases"][m]
        assert digest(obj) == a["sha256"] == digest(a["original_object"])
    elif m == "NativeProtectedPerturbationCompat":
        assert digest(obj) == pv["first_object_aliases"][m]["sha256"]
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
    "OriginalQtProtectedAmbientDetourCore": (integration, parent_pin, 2),
    "OriginalQtProtectedAmbientDetourTarget": (integration, parent_pin, 1),
    "OriginalImmersionCapPairTarget": (integration, "6fcb16f098899eb31ee85e592cda16120684e3a3", 3),
    "ExteriorIsolation": (disk_repo, "8fe168e81f540c808199a339d1a1b7f5e31d6eed", 4),
}
for inherited in ("OriginalQtPipingMiddleRoomCore", "OriginalMarkedTorusSmallNormalExclusionCore",
                  "NativeProtectedNormalAxisDetourCore", "CompactChartAmbientMain",
                  "NativeProtectedPerturbationCompat"):
    evidence = pv["bound_project_suppliers"][inherited]
    number = int(Path(evidence["receipt"]).stem.rsplit("-", 1)[1])
    supplier_pins[inherited] = (integration, evidence["source_commit"], number)
project_bound = {}
for m, (repo, pin, number) in supplier_pins.items():
    obj = first_object(m)
    assert obj == first_object(m, parent_paths)
    scope = obj.parents[1]
    worktree = scope.parents[2]
    source = scope / "source" / (m + ".lean")
    receipt = scope / "build" / f"{m}-{number:03d}.json"
    row = read(receipt)
    evidence = bind_receipt(receipt, row)
    verify_success(row, source, obj)
    for f in (source, receipt, Path(row["source_snapshot"]), Path(row["log_path"])):
        assert git_blob(repo, pin, f.relative_to(worktree).as_posix()) == f.read_bytes(), (m, f)
    if m.startswith("OriginalQtProtectedAmbientDetour"):
        assert git_blob(base, parent_proof_pin, source.relative_to(base).as_posix()) == source.read_bytes()
        accepted_parent = next(x for x in pv["accepted"] if x["module"] == m)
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

sard_name = "DifferentialGeometry.Analysis.Calculus.Sard"
sard = pv["bound_inherited_sard"]
sard_obj = first_object(sard_name)
assert sard_obj == first_object(sard_name, parent_paths) == Path(sard["object"])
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
task = read(integration / "coord/lead/tasks" / task_id / "task.json")
pins = {"proof": task["raw_freeze_commit"], "source": task["raw_source_commit"]}
assert pins == {"proof": "ed9ab89e88a74b5800b084fc46c301236b5b7d5f",
                "source": "0dbf9a719cd9663094a00489aef603006d499473"}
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
for repo, pin in ((base, pins["proof"]), (integration, pins["source"])):
    assert git_blob(repo, pin, config.relative_to(base).as_posix()) == config.read_bytes()
    for m in (target, literal):
        src = Path(accepted[m]["source"])
        assert git_blob(repo, pin, src.relative_to(base).as_posix()) == src.read_bytes()
for earlier, later in zip(modules, modules[1:]):
    assert accepted[earlier]["finished_at"] <= accepted[later]["started_at"]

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
assert (suppliers, exact, literals) == (10, 1, 1) and closure > 0
assert len(re.findall(r"^AUDIT ", gate, re.M)) == owned
namespace = "Poincare4D.ActualOriginalRelativeLensDetour."
proof = namespace + "originalRelativeLensDetourTarget_holds"
raw = namespace + "originalRelativeLensDetourTarget"
inline = namespace + "originalRelativeLensDetourTarget_literal"
consumer = namespace + "exact_raw_original_relative_lens_detour"
assert f"SUPPLIED {proof} {raw} LITERAL {inline}" in gate.splitlines()
assert f"EXACT_LITERAL_CONSUMER {consumer} {proof} {inline}" in gate.splitlines()
assert len(re.findall(r"^SUPPLIED ", gate, re.M)) == exact
assert len(re.findall(r"^EXACT_LITERAL_CONSUMER ", gate, re.M)) == 1
required = {
    "Poincare4D.ActualOriginalImmersionCapPair.OriginalImmersionWitness": "OriginalImmersionCapPairTarget",
    "Poincare4D.ActualOriginalQtProtectedAmbientDetour.originalQtProtectedAmbientDetourTarget_holds": "OriginalQtProtectedAmbientDetourCore",
    "Poincare4D.ActualOriginalDiskIsolation.compact_complexLens": "ExteriorIsolation",
    "Poincare4D.ActualOriginalQtPipingMiddleRoom.originalQtPipingMiddleRoomTarget_holds": "OriginalQtPipingMiddleRoomCore",
    "Poincare4D.ActualOriginalMarkedTorusSmallNormalExclusion.originalMarkedTorusSmallNormalExclusionTarget_holds": "OriginalMarkedTorusSmallNormalExclusionCore",
    "Poincare4D.ActualNativeProtectedNormalAxisDetour.nativeProtectedNormalAxisDetourTarget_holds": "NativeProtectedNormalAxisDetourCore",
    "Poincare4D.ActualCompactChartAmbientExtension.compactChartAmbientExtensionTarget_holds": "CompactChartAmbientMain",
    "ContDiffOn.addHaar_image_eq_zero_of_finrank_lt": sard_name,
    "Diffeomorph.addLipschitzIsotopy": "NativeProtectedPerturbationCompat",
    "Diffeomorph.contDiff_addLipschitzIsotopy_symm": "NativeProtectedPerturbationCompat",
}
provider_rows = re.findall(r"^PROVIDER (\S+) (\S+)$", gate, re.M)
actual = {name: m for m, name in provider_rows}
assert len(provider_rows) == suppliers == len(actual) and actual == required
providers = []
for m, name in provider_rows:
    obj = first_object(m)
    assert obj == first_object(m, parent_paths)
    b = sard if m == sard_name else project_bound[m]
    assert str(obj) == b["object"] and digest(obj) == b["object_sha256"]
    providers.append(dict(module=m, name=name, object=str(obj), sha256=digest(obj)))

report = dict(
    status="AUTHOR_COMPILED_SOURCE_BOUND_STD3_ACTUAL_ORIGINAL_RELATIVE_LENS_DETOUR",
    author="root desktop Codex", verification_author="/root/native_pairs_gate", task=task_id,
    at=datetime.datetime.now(datetime.timezone.utc).isoformat(),
    accepted=[accepted[m] for m in modules], accepted_mathematical_modules=4, accepted_gate_modules=1,
    owned=owned, private=private, generated=generated, actual_closure=closure,
    exact_targets=exact, full_literals=literals, standard_axioms=std3, suppliers=providers,
    exact_raw_pins=pins, direct_imports=direct_imports, first_object_aliases=aliases,
    bound_project_suppliers=project_bound, bound_inherited_sard=sard,
    parent_verification=dict(path=str(parent_verification), commit=parent_pin,
                             sha256=digest(parent_verification)),
    parent_environment=dict(path=str(parent_cfg), sha256=parent_sha, paths=len(parent_paths)),
    proof_environment=dict(path=str(config), sha256=env_sha, paths=len(paths)),
    attempts_preserved=attempts, official_compiler_calls=len(attempts),
    failed_attempts=sum(row["exit_code"] != 0 for row in attempts),
    guard_hits=sum(bool(row["watchdog_reason"]) for row in attempts),
    exact_same_ambient_detour_and_original_witness_retained=True,
    compact_interior_source_support_actual_lens_pasting_proved=True,
    joint_continuity_proved_and_joint_smoothness_given_smooth_original_beta=True,
    original_protected_pointwise_fibers_and_source_germs_proved=True,
    whole_original_arc_qt_free_at_terminal_time=True,
    qt_safe_cap_finger_and_updated_original_witness_proved=False,
    original_theorem_complete=False, independent_recompile_performed=False,
)
output = root / "VERIFICATION.json"
output.write_text(json.dumps(report, indent=2) + "\n")
print("PASS", len(accepted), "modules; closure", closure, "VERIFICATION", digest(output))
