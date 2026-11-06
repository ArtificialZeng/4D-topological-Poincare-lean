#!/usr/bin/env python3
"""Bind one original joint cap and sphere relative perturbation and its actual proof objects."""
import datetime
import hashlib
import json
from pathlib import Path
import re
import subprocess

root = Path(__file__).resolve().parent
base = root.parents[2]
integration = base.parent / "integration"
config_path = root / "environment/environment.json"
driver = root / "environment/build.py"
std3 = ["propext", "Classical.choice", "Quot.sound"]
target = "NativeWhitneyJointCapLedgerTarget"
literal = "NativeWhitneyJointCapLedgerLiteral"
core = "NativeWhitneyJointCapLedgerCore"
audit = "AuditNativeWhitneyJointCapLedger"
modules = {target, literal, core, audit}


def read(path):
    return json.loads(Path(path).read_text())


def digest(path):
    return hashlib.sha256(Path(path).read_bytes()).hexdigest()


def git_blob(repo, commit, path):
    return subprocess.check_output(["git", "-C", str(repo), "show", commit + ":" + path])


env = read(config_path)
parent_env = Path(env["parent_environment"]["path"])
parent = read(parent_env)
parent_paths = [Path(path) for path in parent["LEAN_PATH"].split(":")]
paths = [Path(path) for path in env["LEAN_PATH"].split(":")]
lean_lib = Path(env["lean"]).parent.parent / "lib/lean"
assert digest(parent_env) == env["parent_environment"]["sha256"]
assert env["entire_parent_preserved"] and env["added_dependency_paths"] == []
assert paths == [root / "objects", root / "source", *parent_paths]
assert env["watchdog"] == parent["watchdog"]
assert env["watchdog"]["timeout_seconds"] == 240
assert env["watchdog"]["rss_limit_bytes"] == 8589934592
assert env["explicit_module_aliases"] == parent["explicit_module_aliases"]
assert env["lean"] == parent["lean"] and digest(driver) == digest(parent_env.with_name("build.py"))


def first_object(module, search=paths):
    relative = Path(module.replace(".", "/") + ".olean")
    return next(path / relative for path in [*search, lean_lib] if (path / relative).is_file())


for alias, record in env["explicit_module_aliases"].items():
    obj = first_object(alias)
    assert obj == first_object(alias, parent_paths)
    assert digest(obj) == record["sha256"] == digest(record["original_object"])

supplier_commits = {
    "NativeWhitneyCapUniquePairsTarget": "4356ac520a5f65aada134fc79082d0e3926125da",
    "NativeWhitneyCapSphereTransportCore": "830e282e9de0d00a93151c971c979d82d2c4c4aa",
    "CrossFiniteOpenFamily": "4dd6b33305dc1fe57ec46e8016c9a7570f564a26",
    "ControlledMixedTripleCore": "27361c0e626be7b8662dbbaae1bb128095f6660b",
    "NativeWhitneyTwistSelfPairsCore": "46aec153d9723cdd8ad89f28edcf1c6f45905b19",
    "OriginalMixedTransportCore": "9ff8c5e008ace69c5d135a208d4267557e276b5b",
    "TargetCurveRankCore": "8f8139b466ba062a1261b151d9ac65274d2e1e53",
    "CircleBoundaryParameter": "0673d074860cabe072b8a727f4a823a390a601e3",
    "MixedDerivativeAlgebra": "c2c54e4d6e3143ad5d7ddaac73b3513a1f25795c",
    "ExteriorIsolation": "8fe168e81f540c808199a339d1a1b7f5e31d6eed",
}
expected_supplier_scopes = {
    "CrossFiniteOpenFamily": ("codex-4", "actual_cross_finite_open_controls"),
    "ControlledMixedTripleCore": ("codex-desk", "actual_original_fixed_sphere_mixed_triples"),
    "MixedDerivativeAlgebra": ("codex-desk", "actual_fixed_sheet_transverse_step"),
}
bound_suppliers = {}
for module, source_commit in supplier_commits.items():
    obj = first_object(module)
    assert obj == first_object(module, parent_paths)
    supplier = obj.parent.parent
    source = supplier / "source" / (module + ".lean")
    supplier_repo = supplier.parents[2]
    if module in expected_supplier_scopes:
        assert (supplier_repo.name, supplier.name) == expected_supplier_scopes[module]
    assert git_blob(supplier_repo, source_commit, source.relative_to(supplier_repo).as_posix()) == source.read_bytes()
    source_sha = digest(source)
    object_sha = digest(obj)
    matching = []
    for receipt in (supplier / "build").glob(module + "-*.json"):
        row = read(receipt)
        if row["exit_code"] == 0 and row["source_sha256"] == source_sha and row["olean_sha256"] == object_sha:
            matching.append((receipt, row))
    receipt, row = max(matching, key=lambda pair: pair[1]["finished_at"])
    assert row["raw_exit_code"] == 0 and not row["watchdog_reason"] and not row["timed_out"]
    assert row["source_sha256_after"] == row["source_snapshot_sha256"] == source_sha
    assert obj == Path(row["olean_path"]) and digest(row["source_snapshot"]) == source_sha
    assert digest(row["log_path"]) == row["log_sha256"]
    assert not re.search(r"\bwarning:|error:|sorryAx", Path(row["log_path"]).read_text())
    bound_suppliers[module] = dict(source=str(source), source_sha256=source_sha, source_commit=source_commit,
                                  object=str(obj), object_sha256=object_sha,
                                  receipt=str(receipt), receipt_sha256=digest(receipt))
assert {path.stem for path in (root / "source").glob("*.lean")} == modules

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
    assert digest(row["environment_snapshot"]) == row["environment_sha256"] == digest(config_path)
    assert row["environment_sha256_after"] == row["environment_sha256"]
    assert digest(row["source_snapshot"]) == row["source_sha256"] == row["source_snapshot_sha256"]
    assert digest(row["log_path"]) == row["log_sha256"]
    log = Path(row["log_path"]).read_text()
    row.update(receipt=str(receipt), receipt_sha256=digest(receipt), source=str(source),
               log=row["log_path"], warnings=len(re.findall(r"\bwarning:", log)))
    attempts.append(row)
    if row["exit_code"] == 0 and row["source_sha256"] == digest(source):
        assert row["raw_exit_code"] == 0 and not row["watchdog_reason"] and not row["timed_out"]
        assert row["source_sha256_after"] == row["source_sha256"]
        assert row["warnings"] == 0 and not re.search(r"error:|sorryAx", log)
        assert obj == first_object(module) == Path(row["olean_path"])
        row.update(first_object=str(obj), object_sha256=row["olean_sha256"])
        accepted[module] = row
assert set(accepted) == modules
for row in accepted.values():
    assert digest(row["first_object"]) == row["object_sha256"]
    module = row["module"]
    assert all(not (path / (module + ".olean")).exists() and not (path / (module + ".lean")).exists()
               for path in [*parent_paths, lean_lib])

direct_imports = {}
for module, row in accepted.items():
    code = Path(row["source"]).read_text()
    direct_imports[module] = {}
    for dependency in re.findall(r"^import ([A-Za-z0-9_.]+)$", code, re.M):
        obj = first_object(dependency)
        if dependency not in modules:
            assert obj == first_object(dependency, parent_paths)
        direct_imports[module][dependency] = {"first_object": str(obj), "sha256": digest(obj)}
    uncommented = re.sub(r"/-.*?-/", "", code, flags=re.S)
    uncommented = re.sub(r'--[^\n]*|#print axioms[^\n]*|"[^"]*"', "", uncommented)
    assert not re.search(r"\b(sorry|admit|sorryAx|axiom|unsafe|partial|implemented_by)\b", uncommented)

task = read(integration / "coord/lead/tasks" / env["task_id"] / "task.json")
pins = {"proof": task["raw_freeze_commit"], "source": task["raw_source_commit"]}
for module in (target, literal):
    row = accepted[module]
    assert row["finished_at"] <= accepted[core]["started_at"]
    src = Path(row["source"])
    for repo, pin in ((base, pins["proof"]), (integration, pins["source"])):
        assert git_blob(repo, pin, src.relative_to(base).as_posix()) == src.read_bytes()
assert accepted[core]["finished_at"] <= accepted[audit]["started_at"]
for row in attempts:
    if row["module"] == core and row["exit_code"] == 0:
        if accepted[core]["finished_at"] < row["finished_at"] <= accepted[audit]["started_at"]:
            raise AssertionError("Audit used a different Core object")

gate_log = Path(accepted[audit]["log"]).read_text()
summary, = re.findall(
    r"^ALL (\d+) private (\d+) generated (\d+) CLOSURE (\d+) SUPPLIERS (\d+) EXACT_TARGETS (\d+) LITERALS (\d+) STD3 #\[propext, Classical.choice, Quot.sound\]$",
    gate_log, re.M)
owned, private, generated, closure, suppliers, exact, literals = map(int, summary)
assert (suppliers, exact, literals) == (12, 1, 1)
assert len(re.findall(r"^AUDIT ", gate_log, re.M)) == owned
assert len(re.findall(r"^SUPPLIED ", gate_log, re.M)) == exact
provider_rows = re.findall(r"^PROVIDER (\S+) (\S+)$", gate_log, re.M)
assert len(provider_rows) == suppliers == len(set(provider_rows))
providers = [{"module": m, "name": n, "object": str(first_object(m)), "sha256": digest(first_object(m))}
             for m, n in provider_rows]
result = dict(
    status="AUTHOR_COMPILED_SOURCE_BOUND_STD3_ACTUAL_NATIVE_WHITNEY_JOINT_CAP_LEDGER",
    author="/root/native_pairs_gate", task=env["task_id"],
    at=datetime.datetime.now(datetime.timezone.utc).isoformat(),
    accepted=list(accepted.values()), accepted_mathematical_modules=3, accepted_gate_modules=1,
    owned=owned, private=private, generated=generated, actual_closure=closure,
    exact_targets=exact, full_literals=literals, standard_axioms=std3,
    suppliers=providers, direct_imports=direct_imports, exact_raw_pins=pins,
    parent_environment=dict(path=str(parent_env), sha256=digest(parent_env)),
    bound_parent_suppliers=bound_suppliers,
    attempts_preserved=attempts, official_compiler_calls=len(attempts),
    failed_attempts=sum(row["exit_code"] != 0 for row in attempts),
    guard_hits=sum(bool(row["watchdog_reason"]) for row in attempts),
    single_relative_replacement_with_exact_original_cap_cover_and_sphere=True,
    preserves_original_frontier_and_full_closed_cell_preimage_and_image=True,
    exact_interior_cap_finiteness_and_original_cap_source_uniqueness=True,
    sphere_interior_source_finiteness_and_no_interior_three_way_physical_point=True,
    actual_cap_hit_outside_closure_of_selected_middle_room=True,
    original_expanded_source_ledger_finiteness_is_explicit=True,
    remaining_smaller_sphere_free_cap_uniqueness_or_original_pair_assembly_proved=False,
    original_theorem_complete=False,
)
output = root / "VERIFICATION.json"
output.write_text(json.dumps(result, indent=2) + "\n")
print("PASS", len(accepted), "modules; closure", closure, "VERIFICATION", digest(output))
