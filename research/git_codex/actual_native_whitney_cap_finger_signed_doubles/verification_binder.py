#!/usr/bin/env python3
"""Bind the original cap double ledger and its native signed successor."""
import datetime
import hashlib
import json
from pathlib import Path
import re
import subprocess

root = Path(__file__).resolve().parent
repo = root.parents[2]
integration = repo.parent / "integration"
config = root / "environment/environment.json"
driver = root / "environment/build.py"
prefix = "NativeWhitneyCapFingerSignedDoubles"
target, literal, algebra, transfer, geometry, core, main = (prefix + part for part in (
    "Target", "Literal", "Algebra", "Transfer", "Geometry", "Core", "Main"))
audit = "Audit" + prefix
modules = (target, literal, algebra, transfer, geometry, core, main, audit)
namespace = "Poincare4D.ActualNativeWhitneyCapFingerSignedDoubles."
std3 = ["propext", "Classical.choice", "Quot.sound"]


def read(path):
    return json.loads(Path(path).read_text())


def digest(path):
    return hashlib.sha256(Path(path).read_bytes()).hexdigest()


def git_blob(git_root, commit, path):
    return subprocess.check_output(["git", "-C", str(git_root), "show", commit + ":" + path])


def clean_log(path):
    return not re.search(r"\bwarning:|error:|sorryAx", Path(path).read_text())


env = read(config)
parent_config = Path(env["parent_environment"]["path"])
parent = read(parent_config)
parent_scope = parent_config.parents[1]
parent_paths = tuple(map(Path, parent["LEAN_PATH"].split(":")))
paths = tuple(map(Path, env["LEAN_PATH"].split(":")))
lean_lib = Path(env["lean"]).parent.parent / "lib/lean"
assert paths == (root / "objects", root / "source", *parent_paths)
assert len(parent_paths) == env["inherited_path_entries"]
assert digest(parent_config) == env["parent_environment"]["sha256"]
assert digest(driver) == digest(parent_config.with_name("build.py"))
for field in ("lean", "watchdog", "explicit_module_aliases", "compatibility_overlay_sha256"):
    assert env[field] == parent[field]
assert env["watchdog"]["timeout_seconds"] == 240
assert env["watchdog"]["rss_limit_bytes"] == 8589934592


def first_object(module, search=paths):
    rel = Path(module.replace(".", "/") + ".olean")
    return next(path / rel for path in (*search, lean_lib) if (path / rel).is_file())


aliases = {}
for module in ["SmoothInverse", *env["explicit_module_aliases"]]:
    obj = first_object(module)
    assert obj == first_object(module, parent_paths)
    if module in env["explicit_module_aliases"]:
        original = env["explicit_module_aliases"][module]
        assert digest(obj) == original["sha256"] == digest(original["original_object"])
    aliases[module] = {"object": str(obj), "sha256": digest(obj)}

parent_commit = "7dae648c2578065aaf01f72d3b5464c73bb3b616"
parent_verification = parent_scope / "VERIFICATION.json"
assert git_blob(integration, parent_commit, parent_verification.relative_to(repo).as_posix()) == parent_verification.read_bytes()
assert git_blob(integration, parent_commit, parent_config.relative_to(repo).as_posix()) == parent_config.read_bytes()
parent_proof = read(parent_verification)
assert parent_proof["standard_axioms"] == std3 and parent_proof["original_full_cap_two_distinct_new_double_images"]
bound_parent = {}
for row in parent_proof["accepted"]:
    module = row["module"]
    if module not in ("NativeWhitneyCapFingerDoubleLedgerCore", "NativeWhitneyCapFingerDoubleLedgerTarget"):
        continue
    obj = first_object(module)
    source = Path(row["source"])
    receipt = Path(row["receipt"])
    assert obj == first_object(module, parent_paths) == Path(row["first_object"])
    assert digest(obj) == row["object_sha256"]
    assert digest(source) == row["source_sha256"] == digest(row["source_snapshot"])
    assert digest(receipt) == row["receipt_sha256"]
    assert git_blob(integration, parent_commit, source.relative_to(repo).as_posix()) == source.read_bytes()
    assert git_blob(integration, parent_commit, receipt.relative_to(repo).as_posix()) == receipt.read_bytes()
    bound_parent[module] = dict(source=str(source), source_sha256=digest(source),
                                object=str(obj), object_sha256=digest(obj),
                                receipt=str(receipt), receipt_sha256=digest(receipt))
assert len(bound_parent) == 2
assert {path.stem for path in (root / "source").glob("*.lean")} == set(modules)

env_hash = digest(config)
assert digest(root / "environment/archive" / (env_hash + ".json")) == env_hash
attempts = []
accepted = {}
for receipt in sorted((root / "build").glob("*.json")):
    if not re.fullmatch(r"[A-Za-z][A-Za-z0-9_]*-\d{3,}\.json", receipt.name):
        continue
    row = read(receipt)
    module = row["module"]
    assert module in modules
    source = root / "source" / (module + ".lean")
    obj = root / "objects" / (module + ".olean")
    assert row["command"] == [env["lean"], "-DautoImplicit=false", "-DmaxHeartbeats=8000000",
                               "--root=" + str(root / "source"), str(source), "-o", str(obj)]
    assert row["cwd"] == str(root) and row["wrapper_sha256"] == digest(driver)
    assert digest(row["environment_snapshot"]) == row["environment_sha256"] == env_hash
    assert row["environment_sha256_after"] == env_hash
    assert digest(row["source_snapshot"]) == row["source_sha256"] == row["source_snapshot_sha256"]
    assert row["source_sha256_after"] == row["source_sha256"]
    assert digest(row["log_path"]) == row["log_sha256"]
    row.update(receipt=str(receipt), receipt_sha256=digest(receipt), source=str(source),
               warnings=len(re.findall(r"\bwarning:", Path(row["log_path"]).read_text())))
    attempts.append(row)
    if (row["exit_code"] == 0 and row["source_sha256"] == digest(source)
        and row.get("olean_sha256") == digest(obj)):
        assert row["raw_exit_code"] == 0 and not row["watchdog_reason"] and not row["timed_out"]
        assert not row["warnings"] and clean_log(row["log_path"])
        assert obj == first_object(module) == Path(row["olean_path"])
        assert digest(obj) == row["olean_sha256"]
        if module in accepted:
            assert accepted[module]["finished_at"] < row["finished_at"]
            accepted[module]["accepted"] = False
        row.update(first_object=str(obj), object_sha256=digest(obj), accepted=True)
        accepted[module] = row
    else:
        row["accepted"] = False
assert set(accepted) == set(modules)

task = read(integration / "coord/lead/tasks" / env["task_id"] / "task.json")
pins = {"proof": task["raw_freeze_commit"], "source": task["raw_source_commit"]}
assert pins == {"proof": "056e569bb32e99c71a7606cd15f5211235ba8270",
                "source": "bc5c62cedec93df3565640a6b0c7812ef4a9ccf8"}
assert accepted[literal]["source_sha256"] == task["raw_source_sha256"]
for git_root, pin in ((repo, pins["proof"]), (integration, pins["source"])):
    for path in (config, *(Path(accepted[m]["source"]) for m in (target, literal))):
        assert git_blob(git_root, pin, path.relative_to(repo).as_posix()) == path.read_bytes()
for earlier, later in zip(modules, modules[1:]):
    assert accepted[earlier]["finished_at"] <= accepted[later]["started_at"]

direct_imports = {}
for module, row in accepted.items():
    assert not any((p / (module + ext)).is_file()
                   for p in (*parent_paths, lean_lib) for ext in (".olean", ".lean"))
    code = Path(row["source"]).read_text()
    imports = re.findall(r"^import ([A-Za-z0-9_.]+)$", code, re.M)
    direct_imports[module] = {}
    for name in imports:
        obj = first_object(name)
        if name not in modules:
            assert obj == first_object(name, parent_paths)
        direct_imports[module][name] = dict(first_object=str(obj), sha256=digest(obj))
    uncommented = re.sub(r"/-.*?-/", "", code, flags=re.S)
    uncommented = re.sub(r'--[^\n]*|#print axioms[^\n]*|"[^"]*"', "", uncommented)
    assert not re.search(r"\b(sorry|admit|sorryAx|axiom|unsafe|partial|implemented_by)\b", uncommented)

gate = Path(accepted[audit]["log_path"]).read_text()
summary, = re.findall(
    r"^ALL (\d+) private (\d+) generated (\d+) CLOSURE (\d+) SUPPLIERS (\d+) EXACT_TARGETS (\d+) LITERALS (\d+) STD3 #\[propext, Classical.choice, Quot.sound\]$",
    gate, re.M)
owned, private, generated, closure, suppliers, exact, literals = map(int, summary)
assert (suppliers, exact, literals) == (12, 1, 1) and closure > 0
assert len(re.findall(r"^AUDIT ", gate, re.M)) == owned
assert len(re.findall(r"^SUPPLIED ", gate, re.M)) == exact
stem = "nativeWhitneyCapFingerSignedDoubles"
proof = namespace + stem + "Target_holds"
raw = namespace + stem + "Target"
literal_eq = namespace + stem + "Target_eq_literal"
consumer = namespace + "exact_raw_cap_finger_signed_doubles"
assert f"SUPPLIED {proof} {raw} LITERAL {literal_eq}" in gate.splitlines()
assert f"EXACT_LITERAL_CONSUMER {consumer} {proof} {literal_eq}" in gate.splitlines()
provider_rows = re.findall(r"^PROVIDER (\S+) (\S+)$", gate, re.M)
assert len(provider_rows) == suppliers == len(set(provider_rows))
providers = []
for module, name in provider_rows:
    obj = first_object(module)
    if module not in modules:
        assert obj == first_object(module, parent_paths)
    providers.append(dict(module=module, name=name, object=str(obj), sha256=digest(obj)))

report = dict(
    status="AUTHOR_COMPILED_SOURCE_BOUND_STD3_ACTUAL_NATIVE_WHITNEY_CAP_FINGER_SIGNED_DOUBLES",
    author="/root/close_mixed_cell", task=env["task_id"],
    at=datetime.datetime.now(datetime.timezone.utc).isoformat(),
    accepted=[accepted[module] for module in modules], accepted_mathematical_modules=7, accepted_gate_modules=1,
    owned=owned, private=private, generated=generated, actual_closure=closure,
    exact_targets=exact, full_literals=literals, standard_axioms=std3, suppliers=providers,
    exact_raw_pins=pins, direct_imports=direct_imports, first_object_aliases=aliases,
    parent_environment=dict(path=str(parent_config), sha256=digest(parent_config)),
    parent_verification=dict(commit=parent_commit, path=str(parent_verification), sha256=digest(parent_verification)),
    bound_parent_suppliers=bound_parent, attempts_preserved=attempts,
    official_compiler_calls=len(attempts), failed_attempts=sum(row["exit_code"] != 0 for row in attempts),
    guard_hits=sum(bool(row["watchdog_reason"]) for row in attempts),
    original_full_cap_two_distinct_new_double_images=True,
    exact_four_ordered_pairs_complete_fibers_and_old_triples=True,
    old_double_images_Q_and_full_lens_avoided=True,
    native_transverse_opposite_chart_signed_new_doubles=True,
    same_chart_order_swap_invariance=True, conditional_whole_cap_self_transverse=True,
    original_ambient_orientation_sign_transport_proved=False,
    original_marked_torus_protection_proved=False,
    original_theorem_complete=False, independent_recompile_performed=False,
)
output = root / "VERIFICATION.json"
output.write_text(json.dumps(report, indent=2) + "\n")
print("PASS", len(accepted), "modules; closure", closure, "VERIFICATION", digest(output))
