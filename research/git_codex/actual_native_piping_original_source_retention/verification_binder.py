#!/usr/bin/env python3
"""Bind both same-choice original cap-source retention suppliers to official Lean receipts."""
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
target = "NativePipingOriginalSourceRetentionTarget"
literal = "NativePipingOriginalSourceRetentionLiteral"
core = "NativePipingOriginalSourceRetentionCore"
audit = "AuditNativePipingOriginalSourceRetention"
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

input_manifest = root / "INPUT_BINDING.json"
bound_suppliers = read(input_manifest)
assert set(bound_suppliers) == {
    "NativeWhitneySignedSmoothSpliceFromPairTarget",
    "NativeWhitneySignedSmoothSpliceFromPairLiteral",
    "NativeWhitneySignedSmoothSpliceFromPairCore",
    "NativeWhitneyFramedReplacementFromPairTarget",
    "NativeWhitneyFramedReplacementFromPairLiteral",
    "NativeWhitneyFramedReplacementFromPairCore",
    "NativeWhitneyLowerTwistProtectedRoomTarget",
    "NativeWhitneyLowerTwistProtectedRoomCore",
}
for module, record in bound_suppliers.items():
    obj = first_object(module)
    assert obj == first_object(module, parent_paths) == Path(record["first_object"])
    assert digest(obj) == record["object_sha256"]
    source = Path(record["source"])
    assert digest(source) == record["source_sha256"]
    receipt = Path(record["official_receipt"])
    row = read(receipt)
    assert digest(receipt) == record["official_receipt_sha256"]
    assert digest(record["prior_verification"]) == record["prior_verification_sha256"]
    assert row["exit_code"] == row["raw_exit_code"] == 0 and not row["watchdog_reason"]
    assert row["source_sha256"] == row["source_sha256_after"] == row["source_snapshot_sha256"] == digest(source)
    assert digest(row["source_snapshot"]) == digest(source)
    assert Path(row["olean_path"]) == obj and row["olean_sha256"] == digest(obj)
    assert digest(row["log_path"]) == row["log_sha256"]
    assert not re.search(r"\bwarning:|error:|sorryAx", Path(row["log_path"]).read_text())
    assert git_blob(integration, record["integration_source_commit"], source.relative_to(base).as_posix()) == source.read_bytes()

# Both complete old contract bodies are byte-identical after deleting only the two inserted conjuncts.
addition = """      (∀ t ∈ Icc (0 : ℝ) 1, D.Δ t ∈ ball (0 : ℂ) R) ∧
      (∀ t ∈ Icc (0 : ℝ) 1, ∀ y ∈ closedBall (0 : ℂ) R,
        g y = g (D.Δ t) → y = D.Δ t) ∧
"""
def contract_body(source, declaration, prefix, suffix):
    begin = source.index(declaration)
    start = source.index(prefix, begin) + len(prefix)
    end = source.index(suffix, start)
    return source[start:end].strip()

for title, old_literal in (
    ("WhitneySignedSmoothSpliceFromPair", "nativeWhitneySignedSmoothSpliceFromPair_exact"),
    ("WhitneyFramedReplacementFromPair", "nativeWhitneyFramedReplacementFromPairTarget_literal"),
):
    old_name = "native" + title
    new_name = old_name + "SourceRetainedTarget"
    for kind, old_decl, new_decl, prefix, suffix in (
        ("Target", old_name + "Target", new_name, ": Prop :=", "\nend Poincare4D."),
        ("Literal", old_literal, new_name + "_literal", "↔", " := Iff.rfl"),
    ):
        original = Path(bound_suppliers["Native" + title + kind]["source"]).read_text()
        candidate = (root / "source" / ("NativePipingOriginalSourceRetention" + kind + ".lean")).read_text()
        old_body = contract_body(original, old_decl, prefix, suffix)
        new_body = contract_body(candidate, new_decl, prefix, suffix)
        assert new_body.count(addition) == 1
        assert new_body.replace(addition, "") == old_body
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
assert (suppliers, exact, literals) == (26, 2, 2)
assert len(re.findall(r"^AUDIT ", gate_log, re.M)) == owned
assert len(re.findall(r"^SUPPLIED ", gate_log, re.M)) == exact
provider_rows = re.findall(r"^PROVIDER (\S+) (\S+)$", gate_log, re.M)
assert len(provider_rows) == suppliers == len(set(provider_rows))
providers = [{"module": m, "name": n, "object": str(first_object(m)), "sha256": digest(first_object(m))}
             for m, n in provider_rows]
result = dict(
    status="AUTHOR_COMPILED_SOURCE_BOUND_STD3_ACTUAL_NATIVE_PIPING_ORIGINAL_SOURCE_RETENTION",
    author="/root/corner_germs", task=env["task_id"],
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
    input_manifest_sha256=digest(input_manifest),
    both_exact_original_inputs_and_all_old_fields_verified_by_source_delta=True,
    same_selected_D_literal_cap_source_membership_and_full_cap_fibers=True,
    same_selected_framed_D_C_v_and_actual_beta_and_tube=True,
    exit_or_ambient_chart_or_actual_cap_finger_proved_here=False,
    original_theorem_complete=False,
)
output = root / "VERIFICATION.json"
output.write_text(json.dumps(result, indent=2) + "\n")
print("PASS", len(accepted), "modules; closure", closure, "VERIFICATION", digest(output))
