#!/usr/bin/env python3
"""Bind the actual accumulated-support cap exit to its frozen source and compiler evidence."""

from datetime import datetime, timezone
import hashlib
import json
from pathlib import Path
import re
import subprocess


root = Path(__file__).resolve().parent
codex = root.parents[2]
integration = codex.parent / "integration"
prefix = "AccumulatedCapExit"
target, literal, core, main = (prefix + suffix for suffix in ("Target", "Literal", "Core", "Main"))
audit = prefix + "Audit"
modules = (target, literal, core, main, audit)
proof_pin = "02ef0703736bde2addf1c24560def662378bd0ff"
source_pin = "bb22046925049b5e94be48e22d86624ff34d9cc0"
coord_pin = "b0108693dadd45a2c9103815fd7d4023423fee4d"


def read(path):
    return json.loads(Path(path).read_text())


def digest(path):
    return hashlib.sha256(Path(path).read_bytes()).hexdigest()


def git_blob(repo, commit, relative):
    return subprocess.check_output(["git", "-C", str(repo), "show", f"{commit}:{relative}"])


env_path = root / "environment/environment.json"
driver = root / "environment/build.py"
env = read(env_path)
parent_path = Path(env["parent_environment"]["path"])
parent = read(parent_path)
paths = [Path(p) for p in env["LEAN_PATH"].split(":")]
parent_paths = [Path(p) for p in parent["LEAN_PATH"].split(":")]
lean_lib = Path(env["lean"]).parent.parent / "lib/lean"
assert env["entire_parent_preserved"]
appended = []
assert paths == [root / "objects", root / "source", *parent_paths]
assert len(parent_paths) == 1730 and len(paths) == 1732
assert env["compatibility_overlay_sha256"] == parent["compatibility_overlay_sha256"]
assert env_path.read_bytes() == git_blob(codex, proof_pin, env_path.relative_to(codex))
assert env_path.read_bytes() == git_blob(integration, source_pin, env_path.relative_to(codex))
assert digest(parent_path) == env["parent_environment"]["sha256"]
assert env["lean"] == parent["lean"]
assert env["watchdog"] == parent["watchdog"]
assert env["watchdog"]["timeout_seconds"] == 240
assert env["watchdog"]["rss_limit_bytes"] == 8589934592
assert digest(driver) == digest(parent_path.with_name("build.py"))
assert env["explicit_module_aliases"] == parent["explicit_module_aliases"]


def first_object(module, search=paths):
    # Lean first selects the provider of the package prefix.
    package = module.split(".")[0]
    provider = next(p for p in [*search, lean_lib]
                    if (p / package).is_dir() or (p / (package + ".olean")).is_file())
    obj = provider / (module.replace(".", "/") + ".olean")
    assert obj.is_file(), (module, obj)
    return obj


inherited_aliases = {}
for alias, record in env["explicit_module_aliases"].items():
    obj = first_object(alias)
    assert obj == first_object(alias, parent_paths)
    assert digest(obj) == record["sha256"] == digest(record["original_object"])
    inherited_aliases[alias] = dict(object=str(obj), sha256=digest(obj))
for module in ("SmoothInverse", "NativeProtectedPerturbationCompat"):
    obj = first_object(module)
    assert obj == first_object(module, parent_paths)
    inherited_aliases[module] = dict(object=str(obj), sha256=digest(obj))

normal_scope = root.parent / "actual_native_whitney_piping_endpoint_normal"
normal_pin = "a9962ca7d57538bdf334bdfb1ebd1506b39675e7"
normal_proof_pin = "73a4c6312afeeee4d7897ab8efd4cdf2c6248959"
exit_scope = root.parent / "actual_native_piping_exit_source_germ"
exit_pin = "36a36c2e97de984c346b9cb12f7ce3cf9dac2f5e"
exit_proof_pin = "fd13803e3dcc481d599026273188611dd0a4565d"
archived = {}
bound_suppliers = {}
inherited_providers = {}
for scope, pin, earlier_proof, stems in (
    (normal_scope, normal_pin, normal_proof_pin,
        ("NativeWhitneyPipingEndpointNormalTarget", "NativeWhitneyPipingEndpointNormalCore")),
    (exit_scope, exit_pin, exit_proof_pin,
        ("NativePipingExitSourceGermTarget", "NativePipingExitSourceGermCore")),
):
    verification = scope / "VERIFICATION.json"
    rel_verification = verification.relative_to(codex)
    assert verification.read_bytes() == git_blob(integration, pin, rel_verification)
    assert verification.read_bytes() == git_blob(codex, earlier_proof, rel_verification)
    v = read(verification)
    assert v["standard_axioms"] == ["propext", "Classical.choice", "Quot.sound"]
    archived[scope.name] = dict(source_commit=pin, proof_commit=earlier_proof,
        verification_sha256=digest(verification))
    for row in v["suppliers"]:
        inherited_providers[(row["module"], row["name"])] = row
    for module in stems:
        previous = next(row for row in v["accepted"] if row["module"] == module)
        obj = first_object(module)
        source = Path(previous["source"])
        receipt = Path(previous["receipt"])
        r = read(receipt)
        assert r["exit_code"] == r["raw_exit_code"] == 0
        assert not r["watchdog_reason"] and not r["timed_out"]
        for path in (source, receipt, Path(r["source_snapshot"]), Path(r["log_path"]),
                     Path(r["environment_snapshot"])):
            rel = path.relative_to(codex)
            assert path.read_bytes() == git_blob(integration, pin, rel) == git_blob(codex, earlier_proof, rel), path
        assert digest(receipt) == previous["receipt_sha256"]
        assert digest(source) == r["source_sha256"] == r["source_sha256_after"] == digest(r["source_snapshot"])
        assert digest(r["environment_snapshot"]) == r["environment_sha256"] == r["environment_sha256_after"]
        assert obj == Path(r["olean_path"]) and digest(obj) == r["olean_sha256"] == previous["object_sha256"]
        assert digest(r["log_path"]) == r["log_sha256"]
        assert not re.search(r"\bwarning:|\berror:|sorryAx", Path(r["log_path"]).read_text())
        bound_suppliers[module] = dict(source=str(source), source_sha256=digest(source), source_commit=pin,
            proof_commit=earlier_proof, object=str(obj), object_sha256=digest(obj),
            receipt=str(receipt), receipt_sha256=digest(receipt))

# Check that the exact consumer repeats the complete expanded literal.
literal_source = (root / "source" / (literal + ".lean")).read_text()
main_source = (root / "source" / (main + ".lean")).read_text()
literal_start = "def nativePipingCurrentCapExitFullLiteralTarget : Prop :=\n"
literal_end = "\ntheorem nativePipingCurrentCapExit_full_literal_iff"
main_start = "theorem exact_raw_native_piping_accumulated_cap_exit :\n"
main_end = " := by\n  change nativePipingCurrentCapExitFullLiteralTarget"
literal_body = literal_source.split(literal_start, 1)[1].split(literal_end, 1)[0].rstrip()
main_body = main_source.split(main_start, 1)[1].split(main_end, 1)[0].rstrip()
assert literal_body == main_body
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
               for p in [*parent_paths, *appended, lean_lib])
for earlier, later in ((target, literal), (literal, core), (core, main), (main, audit)):
    assert accepted[earlier]["finished_at"] <= accepted[later]["started_at"]

task_path = Path("coord/lead/tasks") / env["task_id"] / "task.json"
frozen_task = json.loads(git_blob(integration, coord_pin, task_path))
assert frozen_task["raw_freeze_commit"] == proof_pin and frozen_task["raw_source_commit"] == source_pin
frozen = {}
for name in (target, literal):
    source = Path(accepted[name]["source"])
    paths_to_bind = [source, *(Path(accepted[name][key]) for key in ("receipt", "log_path", "source_snapshot"))]
    for path in paths_to_bind:
        rel = path.relative_to(codex)
        assert git_blob(codex, proof_pin, rel) == path.read_bytes()
        assert git_blob(integration, source_pin, rel) == path.read_bytes()
    frozen[name] = dict(proof=proof_pin, source=source_pin, coordination=coord_pin,
                        source_sha256=digest(source))
freeze_time = int(subprocess.check_output(["git", "-C", str(codex), "show", "-s", "--format=%ct", proof_pin]))
for row in attempts:
    if row["module"] not in frozen:
        assert datetime.fromisoformat(row["started_at"]).timestamp() >= freeze_time

direct_imports = {}
for name in modules:
    code = Path(accepted[name]["source"]).read_text()
    direct_imports[name] = {}
    for dependency in re.findall(r"^import ([A-Za-z0-9_.]+)$", code, re.M):
        obj = first_object(dependency)
        if dependency not in modules:
            assert obj == first_object(dependency, parent_paths + appended)
        direct_imports[name][dependency] = dict(object=str(obj), object_sha256=digest(obj))
    uncommented = re.sub(r"/-.*?-/", "", code, flags=re.S)
    uncommented = re.sub(r'--[^\n]*|#print axioms[^\n]*|"[^"]*"', "", uncommented)
    assert not re.search(r"\b(sorry|admit|sorryAx|axiom|unsafe|partial|implemented_by)\b", uncommented)

gate_log = Path(accepted[audit]["log_path"]).read_text()
summary, = re.findall(
    r"^ALL (\d+) private (\d+) generated (\d+) CLOSURE (\d+) SUPPLIERS (\d+) EXACT_TARGETS (\d+) LITERALS (\d+) STD3 #\[propext, Classical.choice, Quot.sound\]$",
    gate_log, re.M)
owned, private, generated, closure, supplier_count, exact, literals = map(int, summary)
assert (supplier_count, exact, literals) == (9, 2, 1)
assert len(re.findall(r"^AUDIT ", gate_log, re.M)) == owned
assert len(re.findall(r"^SUPPLIED ", gate_log, re.M)) == exact
provider_rows = re.findall(r"^PROVIDER (\S+) (\S+)$", gate_log, re.M)
assert len(provider_rows) == supplier_count == len(set(provider_rows))
providers = [dict(module=m, name=n, object=str(first_object(m)), sha256=digest(first_object(m)))
             for m, n in provider_rows]
direct_reads = re.findall(r"^DIRECT (\S+)$", gate_log, re.M)
assert len(direct_reads) == 2 and len(set(direct_reads)) == 2
assert all(name in {row["name"] for row in providers} for name in direct_reads)
for row in providers:
    module, name = row["module"], row["name"]
    assert Path(row["object"]) == first_object(module, parent_paths + appended)
    if module in bound_suppliers:
        assert row["sha256"] == bound_suppliers[module]["object_sha256"]
    else:
        old = inherited_providers[(module, name)]
        assert row["object"] == old["object"] and row["sha256"] == old["sha256"]

result = dict(
    status="AUTHOR_COMPILED_SOURCE_BOUND_STD3_ACTUAL_NATIVE_PIPING_ACCUMULATED_CAP_EXIT",
    author="root desktop Codex; corner_germs independent SOURCE+EVIDENCE review, no rebuild",
    task=env["task_id"], at=datetime.now(timezone.utc).isoformat(),
    accepted=[accepted[name] for name in modules], accepted_mathematical_modules=4,
    accepted_gate_modules=1, owned=owned, private=private, generated=generated,
    actual_closure=closure, exact_targets=exact, full_literals=literals,
    standard_axioms=["propext", "Classical.choice", "Quot.sound"],
    suppliers=providers, direct_proof_suppliers=direct_reads, direct_imports=direct_imports, exact_raw_pins=frozen,
    parent_environment=env["parent_environment"], appended_paths=list(map(str, appended)),
    first_object_aliases=inherited_aliases, inherited_supplier_evidence=archived, bound_parent_suppliers=bound_suppliers,
    attempts_preserved=attempts, official_compiler_calls=len(attempts),
    failed_attempts=sum(row["exit_code"] != 0 for row in attempts),
    warning_attempts=sum(row["warnings"] > 0 for row in attempts),
    guard_hits=sum(bool(row["watchdog_reason"]) for row in attempts),
    same_original_D_C_actual_beta_gamma_sigma_and_literal_psi=True,
    exact_signed_native_normal_and_current_cap_exit_tangent_exclusion=True,
    same_exit_chart_target_inside_original_WD_and_requested_room_off_Pacc=True,
    current_cap_exact_inverse_edge_germ_and_derivative=True,
    cumulative_frontier_room_derives_same_historical_exit_outside_Pacc=True,
    single_support_aCap_premises_removed_without_changing_original_chart=True,
    fresh_ambient_Qt_safe_chart_proved=False,
    finite_repetition_proved=False,
    core_source_review=dict(reviewer="/root/corner_germs", status="PASS",
        scope="Same historical D/C and literal sigma/psi; actual frontier image outside old/current cumulative support derives exit nonmembership and genuine current germ; no successful chart premise",
        accepted_core_sha256="26b185860bab10a4039d7be6629128ea9548a11b1373a3dbba2bff4ba42ca5df",
        matches_accepted_bytes=(
            accepted[core]["source_sha256"] == "26b185860bab10a4039d7be6629128ea9548a11b1373a3dbba2bff4ba42ca5df")),
    independent_recompile=False, original_theorem_complete=False,
)
output = root / "VERIFICATION.json"
output.write_text(json.dumps(result, indent=2) + "\n")
print("PASS", len(accepted), "modules; closure", closure, "VERIFICATION", digest(output))
