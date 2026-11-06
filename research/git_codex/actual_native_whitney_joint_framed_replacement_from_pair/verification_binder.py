#!/usr/bin/env python3
"""Bind same-pair joint framed replacement, frozen raw environments, and genuine joint suppliers."""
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
target = "NativeWhitneyJointFramedReplacementFromPairTarget"
literal = "NativeWhitneyJointFramedReplacementFromPairLiteral"
core = "NativeWhitneyJointFramedReplacementFromPairCore"
audit = "AuditNativeWhitneyJointFramedReplacementFromPair"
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
assert env["entire_parent_preserved"]
repair_path = root / "environment/ADDITIVE_REPAIR.json"
repair = read(repair_path)
old_env_path = root / "environment/archive" / (repair["old_environment_sha256"] + ".json")
old_env = read(old_env_path)
old_paths = [Path(path) for path in old_env["LEAN_PATH"].split(":")]
before = [Path(path) for path in env["explicit_before_parent_paths"]]
after = [Path(path) for path in env["explicit_after_parent_paths"]]
assert len(before) == 3
assert [p.parent.name for p in before] == [
    "actual_native_whitney_joint_cap_ledger", "actual_native_whitney_joint_cap_unique",
    "actual_native_whitney_joint_perturb_support"]
assert all(p.name == "objects" and p not in parent_paths for p in before)
assert old_paths == [root / "objects", root / "source", *before, *parent_paths]
assert paths == old_paths + after
assert repair["appended_paths"] == list(map(str, after))
assert repair["old_paths_preserved_as_prefix"] and repair["raw_targets_unchanged"]
assert digest(old_env_path) == repair["old_environment_sha256"]
assert digest(config_path) == repair["new_environment_sha256"]
extra_env = root.parent / "actual_native_whitney_joint_perturb_support/environment/environment.json"
extra_config = read(extra_env)
assert env["supplemental_environments"] == [{"path":str(extra_env),"sha256":digest(extra_env)}]
assert after == [Path(q) for q in extra_config["LEAN_PATH"].split(":") if Path(q) not in old_paths]
assert env["added_dependency_paths"] == list(map(str, before + after))
assert env["watchdog"] == old_env["watchdog"] == parent["watchdog"] == extra_config["watchdog"]
assert env["watchdog"]["timeout_seconds"] == 240
assert env["watchdog"]["rss_limit_bytes"] == 8589934592
assert env["explicit_module_aliases"] == old_env["explicit_module_aliases"] == parent["explicit_module_aliases"] == extra_config["explicit_module_aliases"]
assert env["lean"] == old_env["lean"] == parent["lean"] == extra_config["lean"]
assert digest(driver) == digest(parent_env.with_name("build.py"))
supplier_paths = [*before, *parent_paths, *after]


def first_object(module, search=paths):
    relative = Path(module.replace(".", "/") + ".olean")
    return next(path / relative for path in [*search, lean_lib] if (path / relative).is_file())


for alias, record in env["explicit_module_aliases"].items():
    obj = first_object(alias)
    assert obj == first_object(alias, parent_paths)
    assert digest(obj) == record["sha256"] == digest(record["original_object"])

supplier_commits = {}
for stem, pin in [
    ("NativePipingOriginalSourceRetention", "1010326151f9dc61c62ab1cb0b4d77b6a3a26d6d"),
    ("NativeWhitneyJointPerturbSupport", "5e5d0f04ccb9f1eefbf598477963833c46167a8e"),
    ("NativeWhitneyJointCapLedger", "d41c3a3254267efcd50d1f9325fc30ffcbf8a8fc"),
    ("NativeWhitneyJointCapUnique", "85d6c7c2e9bc993d23a5e492165ddc90287c1e78")]:
    for suffix in ("Target", "Literal", "Core"):
        supplier_commits[stem + suffix] = pin
bound_suppliers = {}
for module, source_commit in supplier_commits.items():
    obj = first_object(module)
    assert obj == first_object(module, supplier_paths)
    if module.startswith("NativePipingOriginalSourceRetention"):
        assert obj == first_object(module, parent_paths)
    elif module.startswith("NativeWhitneyJointPerturbSupport"):
        assert obj.parent == before[2]
    elif module.startswith("NativeWhitneyJointCapLedger"):
        assert obj.parent == before[0]
    else:
        assert module.startswith("NativeWhitneyJointCapUnique") and obj.parent == before[1]
    supplier = obj.parent.parent
    source = supplier / "source" / (module + ".lean")
    supplier_repo = supplier.parents[2]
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
    assert digest(row["environment_snapshot"]) == row["environment_sha256"]
    expected_env = repair["old_environment_sha256"] if module in {target, literal} or receipt.name == core + "-001.json" else repair["new_environment_sha256"]
    assert row["environment_sha256"] == expected_env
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
               for path in [*supplier_paths, lean_lib])

direct_imports = {}
for module, row in accepted.items():
    code = Path(row["source"]).read_text()
    direct_imports[module] = {}
    for dependency in re.findall(r"^import ([A-Za-z0-9_.]+)$", code, re.M):
        obj = first_object(dependency)
        if dependency not in modules:
            assert obj == first_object(dependency, supplier_paths)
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
assert (suppliers, exact, literals) == (15, 1, 1)
assert len(re.findall(r"^AUDIT ", gate_log, re.M)) == owned
assert len(re.findall(r"^SUPPLIED ", gate_log, re.M)) == exact
provider_rows = re.findall(r"^PROVIDER (\S+) (\S+)$", gate_log, re.M)
assert len(provider_rows) == suppliers == len(set(provider_rows))
providers = [{"module": m, "name": n, "object": str(first_object(m)), "sha256": digest(first_object(m))}
             for m, n in provider_rows]
old_target_path = root.parent / "actual_native_piping_original_source_retention/source/NativePipingOriginalSourceRetentionTarget.lean"
old_body = old_target_path.read_text().split("def nativeWhitneyFramedReplacementFromPairSourceRetainedTarget : Prop :=\n",1)[1].split("\nend ",1)[0]
new_body = (root/"source"/(target+".lean")).read_text().split("def nativeWhitneyJointFramedReplacementFromPairTarget : Prop :=\n",1)[1].split("\nend ",1)[0]
for addition in [
    "    (univ : Set (expandedSphereHits S g R)).Finite →\n",
    "          {z : ℂ | z ∈ interior complexLens ∧ β z ∈ range S}.Finite ∧\n",
    "          Disjoint (β '' interior complexLens) (range S ∩ (g '' closedBall (0 : ℂ) R)) ∧\n"]:
    assert new_body.count(addition)==1
    new_body = new_body.replace(addition, "", 1)
assert new_body == old_body
result = dict(
    status="AUTHOR_COMPILED_SOURCE_BOUND_STD3_SAME_PAIR_JOINT_FRAMED_REPLACEMENT",
    author="/root", task=env["task_id"],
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
    supplemental_environment=dict(path=str(extra_env), sha256=digest(extra_env)),
    additive_environment_repair=dict(path=str(repair_path),sha256=digest(repair_path),old_environment_sha256=digest(old_env_path),new_environment_sha256=digest(config_path)),
    same_original_pair_and_all_source_retained_framed_replacement_fields=True,
    same_final_beta_finite_sphere_hit_sources_and_cap_sphere_triple_exclusion=True,
    explicit_finite_original_expanded_ledger_input_retained=True,
    original_T_hT_w_selected_repaired_family_application_proved=False,
    actual_original_sphere_protected_cap_finger_or_embedded_whitney_det_proved=False,
    independent_recompile=False,
    original_theorem_complete=False,
)
output = root / "VERIFICATION.json"
output.write_text(json.dumps(result, indent=2) + "\n")
print("PASS", len(accepted), "modules; closure", closure, "VERIFICATION", digest(output))
