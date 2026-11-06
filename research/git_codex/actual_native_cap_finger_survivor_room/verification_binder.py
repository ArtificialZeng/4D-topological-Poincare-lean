#!/usr/bin/env python3
"""Bind the exact native survivor room and right tangent Lean proofs."""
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
stem = "NativeCapFingerSurvivorRoom"
target, literal, core, main = (stem + s for s in ("Target", "Literal", "Core", "Main"))
audit = "Audit" + stem
modules = (target, literal, core, main, audit)
task_id = "CX-NATIVE-CAP-FINGER-SURVIVOR-ROOM-20261107"
std3 = ["propext", "Classical.choice", "Quot.sound"]
env_sha = "5606de05fd0fe917110a7c929f5f2527e74ba8aa8a4b1688ad36555eacc3431b"
parent_sha = "585a011f907c72a3c745c2d4d231cb290e2866bebcc1357fecee4a27f461f3cb"
parent_scope = root.parent / "actual_original_qt_cap_finger_full_witness"
parent_pin = "f4d6983d38c1f343f02e5ba6fab44e76ba85608d"
coord_pin = "92539b1fdb884fdcc616c1e7ed90e7a6bf94c9fe"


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
assert len(paths) == 1716 and len(parent_paths) == 1714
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
assert digest(parent_verification) == "cfe33da344ab6726fa8c47bfa72b1375baeb093bae217a8bfd8c221e3a94f6a9"
pv = read(parent_verification)
assert pv["standard_axioms"] == std3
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


codex2 = base.parent / "codex-2"
supplier_records = {
    "ExteriorIsolation": (4, codex2, "8fe168e81f540c808199a339d1a1b7f5e31d6eed"),
    "NativePairDerivativeAlgebra": (4, codex2, "15e74e772ff51b652797b213c900da6e9680cb78"),
    "OriginalQtCapFingerFullWitnessTarget": (1, integration, parent_pin),
}
project_bound = {}
for m, (attempt, repo, pin) in supplier_records.items():
    obj = first_object(m)
    assert obj == first_object(m, parent_paths)
    scope = obj.parents[1]
    worktree = scope.parents[2]
    source = scope / "source" / (m + ".lean")
    receipt = scope / "build" / (m + f"-{attempt:03}.json")
    row = read(receipt)
    evidence = bind_receipt(receipt, row)
    verify_success(row, source, obj)
    for f in (source, receipt, Path(row["source_snapshot"]), Path(row["log_path"])):
        assert git_blob(repo, pin, f.relative_to(worktree).as_posix()) == f.read_bytes(), (m, f)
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

mathlib = Path(env["lean"]).parents[3] / "stable435/formal/.lake/packages/mathlib"
mathlib_pin = "56a005855ea17e0b0958f73ec801ae140b0a1679"
name = "Mathlib.Geometry.Manifold.MFDeriv.Basic"
rel = Path(name.replace(".", "/"))
source = mathlib / rel.with_suffix(".lean")
obj = first_object(name)
assert obj == first_object(name, parent_paths)
assert obj.resolve() == mathlib / ".lake/build/lib/lean" / rel.with_suffix(".olean")
assert git_blob(mathlib, mathlib_pin, rel.with_suffix(".lean").as_posix()) == source.read_bytes()
library_bound = {name: dict(source=str(source), source_sha256=digest(source),
    source_repository=str(mathlib), source_commit=mathlib_pin, object=str(obj), object_sha256=digest(obj))}

assert {f.stem for f in (root / "source").glob("*.lean")} == set(modules)
task_path = (Path("coord/lead/tasks") / task_id / "task.json").as_posix()
task = json.loads(git_blob(integration, coord_pin, task_path))
assert task["raw_frozen"] and not task["producer_proved"]
pins = {"proof": task["raw_freeze_commit"], "source": task["raw_source_commit"], "coord": coord_pin}
assert pins == {"proof": "7e94fc7484fa492cad578aa5940ee8af0095534c",
                "source": "28ce4bbf867c3fcb22a766199fb670c05a502e65", "coord": coord_pin}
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
    frozen_evidence = [Path(accepted[m][field]) for m in (target, literal)
                       for field in ("source", "source_snapshot", "receipt", "log")]
    raw_history = [Path(row[field]) for row in attempts if row["module"] in (target, literal)
                   for field in ("receipt", "source_snapshot", "log")]
    for f in (config, driver, env_archive, *frozen_evidence, *raw_history):
        assert git_blob(repo, pin, f.relative_to(base).as_posix()) == f.read_bytes(), f
for earlier, later in zip(modules, modules[1:]):
    assert accepted[earlier]["finished_at"] <= accepted[later]["started_at"]
assert datetime.datetime.fromisoformat(accepted[core]["started_at"]) >= datetime.datetime.fromisoformat(task["last_checked_at"])
for m in (target, literal, core, main):
    log = Path(accepted[m]["log"]).read_text()
    results = re.findall(r"depends on axioms: \[([^\]]*)\]", log)
    assert len(results) == 2
    for ax in results:
        assert [a.strip() for a in ax.split(",")] == std3

contracts = [
    ("nativeCapFingerSurvivorRoomTarget", "exact_raw_native_cap_finger_survivor_room"),
    ("nativeCapFingerSurvivorRightTangentTarget", "exact_raw_native_cap_finger_survivor_right_tangent"),
]
target_source = Path(accepted[target]["source"]).read_text()
literal_source = Path(accepted[literal]["source"]).read_text()
main_source = Path(accepted[main]["source"]).read_text()
for raw_name, consumer_name in contracts:
    target_body = target_source.split(f"def {raw_name} : Prop :=\n")[1].split("\n\n")[0]
    literal_body = literal_source.split(f"{raw_name} ↔\n")[1].split(" := Iff.rfl")[0]
    consumer_body = main_source.split(f"theorem {consumer_name} :\n")[1].split(
        f" :=\n  {raw_name}_literal.mp")[0]
    assert target_body == literal_body == consumer_body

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
assert (exact, literals) == (2, 2) and closure > 0
assert len(re.findall(r"^AUDIT ", gate, re.M)) == owned
namespace = "Poincare4D.ActualNativeCapFingerSurvivorRoom."
for raw_name, consumer_name in contracts:
    raw = namespace + raw_name
    proof = raw + "_holds"
    inline = raw + "_literal"
    consumer = namespace + consumer_name
    assert f"SUPPLIED {proof} {raw} LITERAL {inline}" in gate.splitlines()
    assert f"EXACT_LITERAL_CONSUMER {consumer} {proof} {inline}" in gate.splitlines()
assert len(re.findall(r"^SUPPLIED ", gate, re.M)) == exact
assert len(re.findall(r"^EXACT_LITERAL_CONSUMER ", gate, re.M)) == exact
audit_code = (root / "source" / (audit + ".lean")).read_text()
declared, = re.findall(r"let required : Array Name := #\[(.*?)\]", audit_code, re.S)
required = set(re.findall(r"`([A-Za-z0-9_.]+)", declared))
provider_rows = re.findall(r"^PROVIDER (\S+) (\S+)$", gate, re.M)
actual = {name: m for m, name in provider_rows}
assert len(provider_rows) == suppliers == len(actual) == 3 and set(actual) == required
assert actual["Poincare4D.ActualOriginalDiskIsolation.compact_complexLens"] == "ExteriorIsolation"
assert actual["Poincare4D.ActualLocalPairTransversality.tangentTransport_apply_native"] == "NativePairDerivativeAlgebra"
providers = []
for m, name in provider_rows:
    obj = first_object(m)
    assert obj == first_object(m, parent_paths)
    binding = project_bound.get(m) or library_bound.get(m)
    assert binding is not None, (m, name)
    assert str(obj) == binding["object"] and digest(obj) == binding["object_sha256"]
    providers.append(dict(module=m, name=name, object=str(obj), sha256=digest(obj)))

report = dict(
    status="AUTHOR_COMPILED_SOURCE_BOUND_STD3_ACTUAL_NATIVE_CAP_FINGER_SURVIVOR_ROOM",
    author="/root/native_pairs_gate", verification_author="/root/native_pairs_gate", task=task_id,
    at=datetime.datetime.now(datetime.timezone.utc).isoformat(),
    accepted=[accepted[m] for m in modules], accepted_mathematical_modules=4, accepted_gate_modules=1,
    owned=owned, private=private, generated=generated, actual_closure=closure,
    exact_targets=exact, full_literals=literals, standard_axioms=std3, suppliers=providers,
    exact_raw_pins=pins, direct_imports=direct_imports, first_object_aliases=aliases,
    bound_project_suppliers=project_bound, bound_library_suppliers=library_bound,
    parent_verification=dict(path=str(parent_verification), commit=parent_pin, sha256=digest(parent_verification)),
    parent_environment=dict(path=str(parent_cfg), sha256=parent_sha, paths=len(parent_paths)),
    proof_environment=dict(path=str(config), sha256=env_sha, paths=len(paths)),
    attempts_preserved=attempts, official_compiler_calls=len(attempts),
    failed_attempts=sum(row["exit_code"] != 0 for row in attempts),
    guard_hits=sum(bool(row["watchdog_reason"]) for row in attempts),
    canonical_open_room_covers_actual_whole_fixed_frontier=True,
    full_source_values_and_preimages_in_room_preserved=True,
    surviving_fibers_and_germs_from_exact_terminal_collision_law=True,
    right_tangent_complementarity_at_same_surviving_cap_source=True,
    parent_full_witness_raw_imported_as_interface_not_invoked_as_supplier=True,
    new_current_cap_chart_or_finite_repetition_proved=False,
    original_theorem_complete=False, independent_recompile_performed=False,
)
output = root / "VERIFICATION.json"
output.write_text(json.dumps(report, indent=2) + "\n")
print("PASS", len(accepted), "modules; closure", closure, "VERIFICATION", digest(output))
