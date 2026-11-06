#!/usr/bin/env python3
"""Bind the same original terminal witness and its exact Lean supply chain."""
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
stem = "OriginalProtectedFingerWitnessTransfer"
target, literal, core, main = (stem + s for s in ("Target", "Literal", "Core", "Main"))
audit = "Audit" + stem
modules = (target, literal, core, main, audit)
task_id = "CX-ORIGINAL-PROTECTED-FINGER-WITNESS-TRANSFER-20261107"
std3 = ["propext", "Classical.choice", "Quot.sound"]
env_sha = "36647b3b3bc6220cdfd836e71d47f48dad8c261772e29aa51c22bfa1c68dcb07"
parent_sha = "39e3d7b1c94a342c6751f9b86a1b1c98440494bb991038d5878ab2dcee627720"
parent_scope = root.parent / "actual_original_qt_protected_cap_finger"
parent_pin = "c2eef2bc41373bbaedbb59b479b1253481e0b001"
coord_pin = "7cdc39dab06ebe91058f7156a36e5a8b12b229c2"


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
assert len(paths) == 1712 and len(parent_paths) == 1710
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
assert digest(parent_verification) == "c7d643bdda9b5da635bae277d23f18f7bb3005d4d4db4715e9dd29a5c8a61a05"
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


supplier_records = {
    "OriginalImmersionCapPairTarget": (3, "6fcb16f098899eb31ee85e592cda16120684e3a3"),
    "OriginalDiskSourceTarget": (1, "6f7be435652fffff111a437a160f60f9c4360e51"),
    "TwoLiftOpposingLedgerTarget": (1, "bb5f78036f03638df06f090a36a1ade6780d96fb"),
    "OriginalDiskNativeTarget": (1, "9f96c67bdfc0559ea40f08a94fdab84c34241864"),
    "ProtectedCrossingHomotopy": (1, "8abbff1b5c208d2127275afc765ac6a7b281e1dc"),
    "OriginalC3Germ": (2, "5478f334bdd84802790dbda5c03b43223489022e"),
    "OriginalQtProtectedCapFingerTarget": (1, parent_pin),
}
project_bound = {}
for m, (attempt, pin) in supplier_records.items():
    obj = first_object(m)
    assert obj == first_object(m, parent_paths)
    scope = obj.parents[1]
    source = scope / "source" / (m + ".lean")
    receipt = scope / "build" / (m + f"-{attempt:03}.json")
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
        source_repository=str(integration), object=str(obj), object_sha256=digest(obj),
        environment_snapshot=row["environment_snapshot"], environment_sha256=row["environment_sha256"],
        source_snapshot=row["source_snapshot"], **evidence)

library_bound = {}
mathlib = Path(env["lean"]).parents[3] / "stable435/formal/.lake/packages/mathlib"
mathlib_pin = "56a005855ea17e0b0958f73ec801ae140b0a1679"
for name in ("Mathlib.Order.Filter.Tendsto", "Mathlib.Topology.MetricSpace.Pseudo.Defs"):
    rel = Path(name.replace(".", "/"))
    source = mathlib / rel.with_suffix(".lean")
    obj = first_object(name)
    assert obj == first_object(name, parent_paths)
    assert obj.resolve() == mathlib / ".lake/build/lib/lean" / rel.with_suffix(".olean")
    assert git_blob(mathlib, mathlib_pin, rel.with_suffix(".lean").as_posix()) == source.read_bytes()
    library_bound[name] = dict(source=str(source), source_sha256=digest(source),
        source_repository=str(mathlib), source_commit=mathlib_pin, object=str(obj), object_sha256=digest(obj))

assert {f.stem for f in (root / "source").glob("*.lean")} == set(modules)
task_path = (Path("coord/lead/tasks") / task_id / "task.json").as_posix()
task = json.loads(git_blob(integration, coord_pin, task_path))
assert task["raw_frozen"] and not task["producer_proved"]
pins = {"proof": task["raw_freeze_commit"], "source": task["raw_source_commit"], "coord": coord_pin}
assert pins == {"proof": "b10137bbc502f0d72f0474cffa77e80f75f87bc1",
                "source": "c9fbc7522f95fd1ce0be59c86d12fde01a4b07ab", "coord": coord_pin}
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
    ax, = re.findall(r"depends on axioms: \[([^\]]*)\]", log)
    assert [a.strip() for a in ax.split(",")] == std3

old_source = Path(project_bound["OriginalImmersionCapPairTarget"]["source"]).read_text()
old_witness = "Continuous F ∧\n" + old_source.split("    Continuous F ∧\n", 1)[1].split("\n\n/-- Same-cap geometry", 1)[0].rstrip()
old_witness = "\n".join(line[4:] if line.startswith("    ") else line for line in old_witness.splitlines())
old_witness = re.sub(r"\bz0\b", "z₀", old_witness)
old_witness = re.sub(r"\bE\b", "Qt", old_witness)
literal_source = Path(accepted[literal]["source"]).read_text()
literal_body = literal_source.split("originalProtectedFingerWitnessTransferTarget ↔\n")[1].split(" := Iff.rfl")[0]
main_source = Path(accepted[main]["source"]).read_text()
consumer_body = main_source.split("theorem exact_raw_original_protected_finger_witness_transfer :\n")[1].split(
    " :=\n  originalProtectedFingerWitnessTransferTarget_literal.mp")[0]
assert literal_body == consumer_body
assert "OriginalImmersionWitness T" not in literal_body
for map_name, indent in (("g", 6), ("G 1", 8)):
    expansion = "\n".join(" " * indent + line for line in old_witness.splitlines())
    assert f"let d := {map_name}\n{expansion})" in literal_body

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
namespace = "Poincare4D.ActualOriginalProtectedFingerWitnessTransfer."
proof = namespace + "originalProtectedFingerWitnessTransferTarget_holds"
raw = namespace + "originalProtectedFingerWitnessTransferTarget"
inline = namespace + "originalProtectedFingerWitnessTransferTarget_literal"
consumer = namespace + "exact_raw_original_protected_finger_witness_transfer"
assert f"SUPPLIED {proof} {raw} LITERAL {inline}" in gate.splitlines()
assert f"EXACT_LITERAL_CONSUMER {consumer} {proof} {inline}" in gate.splitlines()
assert len(re.findall(r"^SUPPLIED ", gate, re.M)) == exact
assert len(re.findall(r"^EXACT_LITERAL_CONSUMER ", gate, re.M)) == 1
audit_code = (root / "source" / (audit + ".lean")).read_text()
declared, = re.findall(r"let required : Array Name := #\[(.*?)\]", audit_code, re.S)
required = set(re.findall(r"`([A-Za-z0-9_.]+)", declared))
provider_rows = re.findall(r"^PROVIDER (\S+) (\S+)$", gate, re.M)
actual = {name: m for m, name in provider_rows}
assert len(provider_rows) == suppliers == len(actual) == 8 and set(actual) == required
assert actual["Poincare4D.ActualOriginalOpposingSelfTransversality.protected_crossing_homotopy_trans"] == "ProtectedCrossingHomotopy"
assert actual["Poincare4D.ActualOriginalC3TransverseAssembly.native_transverse_congr_germ"] == "OriginalC3Germ"
providers = []
for m, name in provider_rows:
    obj = first_object(m)
    assert obj == first_object(m, parent_paths)
    binding = project_bound.get(m) or library_bound.get(m)
    assert binding is not None, (m, name)
    assert str(obj) == binding["object"] and digest(obj) == binding["object_sha256"]
    providers.append(dict(module=m, name=name, object=str(obj), sha256=digest(obj)))

report = dict(
    status="AUTHOR_COMPILED_SOURCE_BOUND_STD3_ACTUAL_ORIGINAL_PROTECTED_FINGER_WITNESS_TRANSFER",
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
    same_F_complete_terminal_OriginalImmersionWitness=True,
    both_full_original_witness_bodies_fully_expanded_and_checked=True,
    same_original_selected_source_chart_reused_and_any_given_old_chart_germ_exposed=True,
    marked_source_and_torus_coordinate_preserved_at_all_times=True,
    actual_common_fixed_source_ball_and_compact_support_union=True,
    parent_protected_finger_raw_imported_as_interface_not_invoked_as_supplier=True,
    new_end_to_end_wrapper_or_finite_repetition_proved=False,
    original_theorem_complete=False, independent_recompile_performed=False,
)
output = root / "VERIFICATION.json"
output.write_text(json.dumps(report, indent=2) + "\n")
print("PASS", len(accepted), "modules; closure", closure, "VERIFICATION", digest(output))
