#!/usr/bin/env python3
"""Bind the actual sphere-safe window's sources, objects, and bounded receipts."""

import datetime
import hashlib
import json
from pathlib import Path
import re
import subprocess


root = Path(__file__).resolve().parent
base = root.parents[2]
integration = base.parent / "integration"
target = "NativeWhitneyPipingSphereSafeWindowTarget"
literal = "NativeWhitneyPipingSphereSafeWindowLiteral"
core = "NativeWhitneyPipingSphereSafeWindowCore"
main = "NativeWhitneyPipingSphereSafeWindowMain"
audit = "AuditNativeWhitneyPipingSphereSafeWindow"
modules = (target, literal, core, main, audit)


def read(path):
    return json.loads(Path(path).read_text())


def digest(path):
    return hashlib.sha256(Path(path).read_bytes()).hexdigest()


def git_blob(repo, commit, path):
    return subprocess.check_output(["git", "-C", str(repo), "show", commit + ":" + path])


env_path = root / "environment/environment.json"
driver = root / "environment/build.py"
env = read(env_path)
parent_path = Path(env["parent_environment"]["path"])
parent = read(parent_path)
paths = [Path(p) for p in env["LEAN_PATH"].split(":")]
parent_paths = [Path(p) for p in parent["LEAN_PATH"].split(":")]
sphere_arc = root.parent / "actual_native_whitney_piping_sphere_arc"
whole_tube = root.parent / "actual_native_whitney_piping_whole_arc_tube"
added = [sphere_arc / "objects", sphere_arc / "source", whole_tube / "source"]
lean_lib = Path(env["lean"]).parent.parent / "lib/lean"
assert env["entire_parent_preserved"]
assert paths == [root / "objects", root / "source", *parent_paths, *added]
assert digest(parent_path) == env["parent_environment"]["sha256"]
assert env["lean"] == parent["lean"]
assert env["watchdog"] == parent["watchdog"]
assert env["watchdog"]["timeout_seconds"] == 240
assert env["watchdog"]["rss_limit_bytes"] == 8589934592
assert digest(driver) == digest(parent_path.with_name("build.py"))
assert env["explicit_module_aliases"] == parent["explicit_module_aliases"]


def first_object(module, search=paths):
    rel = Path(module.replace(".", "/") + ".olean")
    return next(path / rel for path in [*search, lean_lib] if (path / rel).is_file())


for alias, record in env["explicit_module_aliases"].items():
    assert first_object(alias) == first_object(alias, parent_paths)
    assert digest(first_object(alias)) == record["sha256"] == digest(record["original_object"])

bound_suppliers = {}
for scope, commit, exact_modules in (
    (sphere_arc, "6c7a1a65d", {"NativeWhitneyPipingSphereArcTarget", "NativeWhitneyPipingSphereArcCore"}),
    (whole_tube, "2126def01", {"NativeWhitneyPipingWholeArcTubeTarget", "NativeWhitneyPipingWholeArcTubeCore"}),
):
    verification = scope / "VERIFICATION.json"
    packet = read(verification)
    assert not packet["original_theorem_complete"]
    rows = {row["module"]: row for row in packet["accepted"]}
    for name in sorted(exact_modules):
        row = rows[name]
        source = scope / "source" / (name + ".lean")
        obj = first_object(name)
        receipt = Path(row["receipt"])
        receipt_data = read(receipt)
        assert obj == scope / "objects" / (name + ".olean") == Path(receipt_data["olean_path"])
        assert git_blob(integration, commit, source.relative_to(base).as_posix()) == source.read_bytes()
        assert digest(source) == row["source_sha256"] == receipt_data["source_sha256"]
        assert digest(receipt_data["source_snapshot"]) == receipt_data["source_sha256_after"] == digest(source)
        assert digest(obj) == row["object_sha256"] == receipt_data["olean_sha256"]
        assert digest(receipt) == row["receipt_sha256"]
        assert receipt_data["exit_code"] == receipt_data["raw_exit_code"] == 0
        assert not receipt_data["watchdog_reason"] and not receipt_data["timed_out"]
        assert digest(receipt_data["log_path"]) == receipt_data["log_sha256"]
        assert not re.search(r"\bwarning:|\berror:|sorryAx", Path(receipt_data["log_path"]).read_text())
        bound_suppliers[name] = dict(source=str(source), source_sha256=digest(source),
            source_integration_commit=commit, object=str(obj), object_sha256=digest(obj),
            receipt=str(receipt), receipt_sha256=digest(receipt),
            inherited_verification_sha256=digest(verification))

assert {p.stem for p in (root / "source").glob("*.lean")} == set(modules)
attempts = []
accepted = {}
for receipt in sorted((root / "build").glob("*.json")):
    if not re.fullmatch(r"[A-Za-z][A-Za-z0-9_]*-\d{3,}\.json", receipt.name):
        continue
    row = read(receipt)
    name = row["module"]
    assert name in modules
    source = root / "source" / (name + ".lean")
    obj = root / "objects" / (name + ".olean")
    assert row["command"] == [env["lean"], "-DautoImplicit=false", "-DmaxHeartbeats=8000000",
        "--root=" + str(root / "source"), str(source), "-o", str(obj)]
    assert row["cwd"] == str(root) and row["wrapper_sha256"] == digest(driver)
    assert row["environment_sha256"] == row["environment_sha256_after"] == digest(env_path)
    assert digest(row["environment_snapshot"]) == digest(env_path)
    assert digest(row["source_snapshot"]) == row["source_sha256"] == row["source_snapshot_sha256"]
    assert digest(row["log_path"]) == row["log_sha256"]
    log = Path(row["log_path"]).read_text()
    row.update(receipt=str(receipt), receipt_sha256=digest(receipt), source=str(source),
        warnings=len(re.findall(r"\bwarning:", log)))
    attempts.append(row)
    if row["exit_code"] == 0 and row["source_sha256"] == digest(source) and not row["warnings"]:
        assert row["raw_exit_code"] == 0 and not row["watchdog_reason"] and not row["timed_out"]
        assert row["source_sha256_after"] == digest(source)
        assert not re.search(r"\berror:|sorryAx", log)
        assert obj == first_object(name) == Path(row["olean_path"])
        row.update(first_object=str(obj), object_sha256=row["olean_sha256"], log=row["log_path"])
        accepted[name] = row

assert set(accepted) == set(modules)
for name, row in accepted.items():
    assert digest(row["first_object"]) == row["object_sha256"]
    assert all(not (p / (name + ".olean")).exists() and not (p / (name + ".lean")).exists()
               for p in [*parent_paths, *added, lean_lib])
for earlier, later in ((target, core), (literal, main), (core, main), (main, audit)):
    assert accepted[earlier]["finished_at"] <= accepted[later]["started_at"]

task = read(integration / "coord/lead/tasks" / env["task_id"] / "task.json")
pins = {"proof": task["raw_freeze_commit"], "source": task["raw_source_commit"]}
assert pins == {"proof": "003250f748bd515907aa845d94510addb7853a9b",
                "source": "28fb654f7119b94c1ccbf9854c1172f29cb43c06"}
frozen = {}
for name in (target, literal):
    source = Path(accepted[name]["source"])
    rel = source.relative_to(base).as_posix()
    assert git_blob(base, pins["proof"], rel) == source.read_bytes()
    assert git_blob(integration, pins["source"], rel) == source.read_bytes()
    frozen[name] = dict(pins, source_sha256=digest(source))
freeze_epoch = int(subprocess.check_output(
    ["git", "-C", str(base), "show", "-s", "--format=%ct", pins["proof"]]))
for row in attempts:
    if row["module"] not in frozen:
        assert datetime.datetime.fromisoformat(row["started_at"]).timestamp() >= freeze_epoch

direct_imports = {}
for name in modules:
    code = Path(accepted[name]["source"]).read_text()
    direct_imports[name] = {}
    for dependency in re.findall(r"^import ([A-Za-z0-9_.]+)$", code, re.M):
        obj = first_object(dependency)
        if dependency not in modules:
            assert obj == first_object(dependency, parent_paths + added)
        direct_imports[name][dependency] = dict(object=str(obj), object_sha256=digest(obj))
    uncommented = re.sub(r"/-.*?-/", "", code, flags=re.S)
    uncommented = re.sub(r'--[^\n]*|#print axioms[^\n]*|"[^"]*"', "", uncommented)
    assert not re.search(r"\b(sorry|admit|sorryAx|axiom|unsafe|partial|implemented_by)\b", uncommented)

gate_log = Path(accepted[audit]["log_path"]).read_text()
summary, = re.findall(
    r"^ALL (\d+) private (\d+) generated (\d+) CLOSURE (\d+) SUPPLIERS (\d+) EXACT_TARGETS (\d+) LITERALS (\d+) STD3 #\[propext, Classical.choice, Quot.sound\]$",
    gate_log, re.M)
owned, private, generated, closure, supplier_count, exact, literals = map(int, summary)
assert (supplier_count, exact, literals) == (6, 2, 1)
assert len(re.findall(r"^AUDIT ", gate_log, re.M)) == owned
assert len(re.findall(r"^SUPPLIED ", gate_log, re.M)) == exact
provider_rows = re.findall(r"^PROVIDER (\S+) (\S+)$", gate_log, re.M)
assert len(provider_rows) == supplier_count == len(set(provider_rows))
providers = [dict(module=m, name=n, object=str(first_object(m)), sha256=digest(first_object(m)))
             for m, n in provider_rows]

result = dict(
    status="AUTHOR_COMPILED_SOURCE_BOUND_STD3_ACTUAL_SPHERE_SAFE_AMBIENT_WINDOW",
    author="/root/corner_germs", task=env["task_id"],
    at=datetime.datetime.now(datetime.timezone.utc).isoformat(),
    accepted=[accepted[name] for name in modules], accepted_mathematical_modules=4,
    accepted_gate_modules=1, owned=owned, private=private, generated=generated,
    actual_closure=closure, exact_targets=exact, full_literals=literals,
    standard_axioms=["propext", "Classical.choice", "Quot.sound"],
    suppliers=providers, direct_imports=direct_imports, exact_raw_pins=frozen,
    parent_environment=env["parent_environment"], appended_paths=list(map(str, added)),
    bound_parent_suppliers=bound_suppliers,
    attempts_preserved=attempts, official_compiler_calls=len(attempts),
    failed_attempts=sum(row["exit_code"] != 0 for row in attempts),
    warning_attempts=sum(row["warnings"] > 0 for row in attempts),
    guard_hits=sum(bool(row["watchdog_reason"]) for row in attempts),
    same_D_C_beta_g_arc_and_shrunk_cell_family=True,
    entire_original_open_chart_target_avoids_actual_Qsafe=True,
    exact_original_two_cap_fibers_and_axis_germs_retained=True,
    actual_cap_finger_or_all_remaining_mixed_hits_cleared=False,
    independent_recompile=False, original_theorem_complete=False,
)
output = root / "VERIFICATION.json"
output.write_text(json.dumps(result, indent=2) + "\n")
print("PASS", len(accepted), "modules; closure", closure, "VERIFICATION", digest(output))
