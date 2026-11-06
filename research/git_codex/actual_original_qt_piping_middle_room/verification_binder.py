#!/usr/bin/env python3
"""Bind the original marked-torus end clearance and middle-room compilation."""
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
stem = "OriginalQtPipingMiddleRoom"
target, literal, core, main = (stem + part for part in ("Target", "Literal", "Core", "Main"))
audit = "Audit" + stem
modules = (target, literal, core, main, audit)
namespace = "Poincare4D.ActualOriginalQtPipingMiddleRoom."
std3 = ["propext", "Classical.choice", "Quot.sound"]
env_hash = "652004b551f6e52caa623f95e4ef7d6195c190236a5514e76c811f1b34b20195"
parent_hash = "d00072c5e1af4033823f75a3c8306996dddfa109c2bab10cce377b48f0e1b903"


def read(path):
    return json.loads(Path(path).read_text())


def digest(path):
    return hashlib.sha256(Path(path).read_bytes()).hexdigest()


def git_blob(repo, commit, path):
    return subprocess.check_output(["git", "-C", str(repo), "show", commit + ":" + path])


def paths_of(conf):
    return tuple(map(Path, conf["LEAN_PATH"].split(":")))


def imports(source):
    return re.findall(r"^import ([A-Za-z0-9_.]+)$", Path(source).read_text(), re.M)


def clean_log(path):
    return not re.search(r"\bwarning:|\berror:|sorryAx", Path(path).read_text())


env = read(config)
assert digest(config) == env_hash
env_archive = root / "environment/archive" / (env_hash + ".json")
assert env_archive.read_bytes() == config.read_bytes()
parent_cfg = Path(env["parent_environment"]["path"])
assert digest(parent_cfg) == env["parent_environment"]["sha256"] == parent_hash
parent = read(parent_cfg)
parent_paths = paths_of(parent)
paths = paths_of(env)
lean_lib = Path(env["lean"]).parent.parent / "lib/lean"
torus = root.parent / "actual_original_marked_torus_sphere"
added = (torus / "objects", torus / "source")
assert tuple(map(Path, env["added_dependency_paths"])) == added
assert len(parent_paths) == 1686 and len(paths) == 1690
assert paths == (root / "objects", root / "source", *parent_paths, *added)
assert not set(added) & set(parent_paths)
assert digest(driver) == digest(parent_cfg.with_name("build.py"))
for field in ("lean", "watchdog", "explicit_module_aliases", "compatibility_overlay_sha256"):
    assert env[field] == parent[field]
assert env["watchdog"]["timeout_seconds"] == 240
assert env["watchdog"]["rss_limit_bytes"] == 8589934592
assert env["entire_parent_preserved"]
assert env["supplemental_environments"] == parent["supplemental_environments"]
for r in env["supplemental_environments"]:
    assert digest(r["path"]) == r["sha256"]
for directory in added:
    for f in directory.glob("*"):
        if f.is_file() and f.suffix in (".lean", ".olean"):
            assert not any((p / f.name).is_file() for p in (*parent_paths, lean_lib)), f


def first_object(module, search=paths):
    relative = Path(module.replace(".", "/") + ".olean")
    return next(p / relative for p in (*search, lean_lib) if (p / relative).is_file())


aliases = {}
for m in ["SmoothInverse", *env["explicit_module_aliases"]]:
    obj = first_object(m)
    assert obj == first_object(m, parent_paths)
    if m in env["explicit_module_aliases"]:
        record = env["explicit_module_aliases"][m]
        assert digest(obj) == record["sha256"] == digest(record["original_object"])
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


pin_qt = "24c4a63569110b9a4b934713ec08fad20c3b7431"
pin_finger = "6ee603395c4889ecf21978c9caf6ef62325ea935"
supplier_pins = {
    "OriginalMarkedTorusSphereTarget": (integration, pin_qt, 1),
    "OriginalMarkedTorusSphereCore": (integration, pin_qt, 1),
    "OriginalImmersionCapPairTarget": (integration, "01a6c484c33e2b77204bfdba89a8df4406424c2c", 3),
    "ExteriorIsolation": (base.parent / "codex-2", "8fe168e81f540c808199a339d1a1b7f5e31d6eed", 4),
    "NativeWhitneySelectedCapFingerTarget": (integration, pin_finger, 2),
    "NativePipingSelectedCapRoomsCore": (integration, "ca38cdbb231f84c6e38d82428184499d51d15314", 1),
}
bound = {}
for m, (repo, pin, number) in supplier_pins.items():
    obj = first_object(m)
    supplier_scope = obj.parents[1]
    source = supplier_scope / "source" / (m + ".lean")
    receipt = supplier_scope / "build" / f"{m}-{number:03d}.json"
    row = read(receipt)
    evidence = bind_receipt(receipt, row)
    verify_success(row, source, obj)
    worktree = supplier_scope.parents[2]
    assert git_blob(repo, pin, source.relative_to(worktree).as_posix()) == source.read_bytes()
    original_paths = paths_of(read(row["environment_snapshot"]))
    assert first_object(m, original_paths) == obj
    assert all(first_object(dep, original_paths) == first_object(dep) for dep in imports(source)), m
    bound[m] = dict(source=str(source), source_sha256=digest(source), source_commit=pin,
                    source_repository=str(repo), object=str(obj), object_sha256=digest(obj),
                    environment_snapshot=row["environment_snapshot"], environment_sha256=row["environment_sha256"],
                    source_snapshot=row["source_snapshot"], **evidence)

for scope, pin in ((root.parent / "actual_native_whitney_selected_cap_finger", pin_finger), (torus, pin_qt)):
    record = scope / "VERIFICATION.json"
    assert git_blob(integration, pin, record.relative_to(base).as_posix()) == record.read_bytes()

assert {f.stem for f in (root / "source").glob("*.lean")} == set(modules)
task = read(integration / "coord/lead/tasks" / env["task_id"] / "task.json")
pins = {"proof": task["raw_freeze_commit"], "source": task["raw_source_commit"]}
assert pins == {"proof": "fe52c332f6ca01a0b5fddd9624e5ac9b14ff1df8",
                "source": "ec796502aac086bafd9d94bff542bc842e578fa8"}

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
    assert Path(row["environment_snapshot"]) == env_archive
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
assert Path(accepted[core]["receipt"]).name == core + "-002.json"
assert any(Path(r["receipt"]).name == core + "-001.json" and r["exit_code"] != 0 for r in attempts)
assert accepted[literal]["source_sha256"] == task["raw_source_sha256"]
for repo, pin in ((base, pins["proof"]), (integration, pins["source"])):
    for path in (config, *(Path(accepted[m]["source"]) for m in (target, literal))):
        assert git_blob(repo, pin, path.relative_to(base).as_posix()) == path.read_bytes()
for earlier, later in zip(modules, modules[1:]):
    assert accepted[earlier]["finished_at"] <= accepted[later]["started_at"]

direct_imports = {}
for m, row in accepted.items():
    assert not any((p / (m + suffix)).is_file() for p in (*parent_paths, lean_lib) for suffix in (".lean", ".olean"))
    source = Path(row["source"])
    direct_imports[m] = {}
    for dep in imports(source):
        obj = first_object(dep)
        if dep not in modules and dep not in ("OriginalMarkedTorusSphereTarget", "OriginalMarkedTorusSphereCore"):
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
assert (suppliers, exact, literals) == (6, 1, 1) and closure > 0
assert len(re.findall(r"^AUDIT ", gate, re.M)) == owned
assert len(re.findall(r"^SUPPLIED ", gate, re.M)) == exact
proof = namespace + "originalQtPipingMiddleRoomTarget_holds"
raw = namespace + "originalQtPipingMiddleRoomTarget"
literal_name = namespace + "originalQtPipingMiddleRoomTarget_literal"
consumer = namespace + "exact_raw_original_qt_piping_middle_room"
assert f"SUPPLIED {proof} {raw} LITERAL {literal_name}" in gate.splitlines()
assert f"EXACT_LITERAL_CONSUMER {consumer} {proof} {literal_name}" in gate.splitlines()
assert len(re.findall(r"^EXACT_LITERAL_CONSUMER ", gate, re.M)) == 1
provider_rows = re.findall(r"^PROVIDER (\S+) (\S+)$", gate, re.M)
assert len(provider_rows) == suppliers == len(set(provider_rows))
required = {
    "Poincare4D.ActualOriginalImmersionCapPair.OriginalImmersionWitness": "OriginalImmersionCapPairTarget",
    "Poincare4D.ActualOriginalMarkedTorusSphere.originalMarkedTorusSphereTarget_holds": "OriginalMarkedTorusSphereCore",
    "Poincare4D.ActualOriginalDiskIsolation.compact_complexLens": "ExteriorIsolation",
    "IsCompact.exists_cthickening_subset_open": None,
    "IsCompact.cthickening": None,
    "IsCompact.image_of_continuousOn": None,
}
assert set(name for _, name in provider_rows) == set(required)
providers = []
for m, name in provider_rows:
    obj = first_object(m)
    if required[name] is None:
        assert m.startswith("Mathlib.") and obj == first_object(m, parent_paths)
    else:
        assert m == required[name] and str(obj) == bound[m]["object"]
    providers.append(dict(module=m, name=name, object=str(obj), sha256=digest(obj)))

report = dict(
    status="AUTHOR_COMPILED_SOURCE_BOUND_STD3_ACTUAL_ORIGINAL_QT_PIPING_MIDDLE_ROOM",
    author="root desktop Codex", verification_author="/root/native_pairs_gate", task=env["task_id"],
    at=datetime.datetime.now(datetime.timezone.utc).isoformat(),
    accepted=[accepted[m] for m in modules], accepted_mathematical_modules=4, accepted_gate_modules=1,
    owned=owned, private=private, generated=generated, actual_closure=closure,
    exact_targets=exact, full_literals=literals, standard_axioms=std3, suppliers=providers,
    exact_raw_pins=pins, direct_imports=direct_imports, first_object_aliases=aliases,
    bound_project_suppliers=bound,
    parent_environment=dict(path=str(parent_cfg), sha256=parent_hash, paths=len(parent_paths)),
    proof_environment=dict(path=str(config), sha256=env_hash, paths=len(paths)),
    marked_torus_supplier_paths=list(map(str, added)), attempts_preserved=attempts,
    official_compiler_calls=len(attempts), failed_attempts=sum(row["exit_code"] != 0 for row in attempts),
    guard_hits=sum(bool(row["watchdog_reason"]) for row in attempts),
    original_qt_cap_image_singleton_and_sphere_containment_proved=True,
    short_end_traces_disjoint_from_original_qt_proved=True,
    same_chart_compact_middle_tube_disjoint_from_full_cap_lens_frontier_Q_S_proved=True,
    middle_qt_avoidance_proved=False, actual_qt_safe_detour_or_full_cap_finger_proved=False,
    original_theorem_complete=False, independent_recompile_performed=False,
)
output = root / "VERIFICATION.json"
output.write_text(json.dumps(report, indent=2) + "\n")
print("PASS", len(accepted), "modules; closure", closure, "VERIFICATION", digest(output))
