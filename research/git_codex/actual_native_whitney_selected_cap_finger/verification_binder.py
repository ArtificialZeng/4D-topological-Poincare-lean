#!/usr/bin/env python3
"""Bind the frozen old-environment raw and the repaired-environment proof packet."""
import datetime
import functools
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
archive = root / "environment/archive"
old_sha = "60629353e08657139dc17c3cf0a4208beed482bf1c388f9b43c3a6d455e322d0"
new_sha = "d00072c5e1af4033823f75a3c8306996dddfa109c2bab10cce377b48f0e1b903"
target = "NativeWhitneySelectedCapFingerTarget"
literal = "NativeWhitneySelectedCapFingerLiteral"
core = "NativeWhitneySelectedCapFingerCore"
main = "NativeWhitneySelectedCapFingerMain"
audit = "AuditNativeWhitneySelectedCapFinger"
modules = {target, literal, core, main, audit}
std3 = ["propext", "Classical.choice", "Quot.sound"]


def read(path):
    return json.loads(Path(path).read_text())


def digest(path):
    return hashlib.sha256(Path(path).read_bytes()).hexdigest()


def git_blob(repo, commit, path):
    return subprocess.check_output(["git", "-C", str(repo), "show", commit + ":" + path])


def paths_of(config):
    return tuple(Path(p) for p in config["LEAN_PATH"].split(":"))


def imports(source):
    return re.findall(r"^import ([A-Za-z0-9_.]+)$", Path(source).read_text(), re.M)


def clean_log(path):
    return not re.search(r"\bwarning:|error:|sorryAx", Path(path).read_text())


env = read(config_path)
assert digest(config_path) == new_sha
env_archives = {sha: archive / (sha + ".json") for sha in (old_sha, new_sha)}
for sha, snapshot in env_archives.items():
    assert digest(snapshot) == sha
assert env_archives[new_sha].read_bytes() == config_path.read_bytes()
old_env = read(env_archives[old_sha])
old_paths = paths_of(old_env)
paths = paths_of(env)
additions = tuple(root.parent / scope / kind
                  for scope in ("actual_native_piping_compact_cap_charts", "actual_native_piping_full_lens_window")
                  for kind in ("objects", "source"))
assert len(old_paths) == 1682 and len(paths) == 1686
assert paths == old_paths + additions
assert not (set(old_paths) & set(additions))
assert env["additive_import_repair"]["previous_environment_sha256"] == old_sha
assert tuple(map(Path, env["additive_import_repair"]["appended_paths"])) == additions
assert env["additive_import_repair"]["preserved_first_path_entries"] == len(old_paths)
assert tuple(map(Path, env["added_dependency_paths"])) == (
    tuple(map(Path, old_env["added_dependency_paths"])) + additions)
for k in ("lean", "watchdog", "explicit_module_aliases", "compatibility_overlay_sha256", "parent_environment"):
    assert env[k] == old_env[k]
assert env["watchdog"]["timeout_seconds"] == 240
assert env["watchdog"]["rss_limit_bytes"] == 8589934592
assert env["entire_parent_preserved"] and old_env["entire_parent_preserved"]
parent_env = Path(env["parent_environment"]["path"])
parent = read(parent_env)
assert digest(parent_env) == env["parent_environment"]["sha256"]
assert digest(driver) == digest(parent_env.with_name("build.py"))
assert env["explicit_module_aliases"] == parent["explicit_module_aliases"]
assert old_paths[:2] == (root / "objects", root / "source")
parent_paths = paths_of(parent)
assert old_paths[2:2 + len(parent_paths)] == parent_paths
for record in env["supplemental_environments"]:
    assert digest(record["path"]) == record["sha256"]
assert env["supplemental_environments"][:len(old_env["supplemental_environments"])] == old_env["supplemental_environments"]
lean_lib = Path(env["lean"]).parent.parent / "lib/lean"


@functools.lru_cache(maxsize=None)
def first_object(module, search=paths):
    relative = Path(module.replace(".", "/") + ".olean")
    return next(p / relative for p in (*search, lean_lib) if (p / relative).is_file())


aliases = {}
for alias, record in env["explicit_module_aliases"].items():
    obj = first_object(alias)
    assert obj == first_object(alias, old_paths) == first_object(alias, parent_paths)
    assert digest(obj) == record["sha256"] == digest(record["original_object"])
    aliases[alias] = dict(object=str(obj), sha256=digest(obj), original_object=record["original_object"])
assert first_object("SmoothInverse") == first_object("SmoothInverse", old_paths)
assert digest(first_object("SmoothInverse")) == "4507956da7a578eee10d4c9401797f5202773423fe1af1429647ff72fffc6edc"
added_names = []
for p in additions:
    for f in sorted(p.rglob("*")):
        if not f.is_file() or f.suffix not in (".lean", ".olean"):
            continue
        rel = f.relative_to(p)
        assert not any((q / rel).is_file() for q in (*old_paths, lean_lib))
        assert not any(q != p and (q / rel).is_file() for q in additions)
        added_names.append(dict(path=str(f), sha256=digest(f)))
assert len(added_names) == 16

direct_pins = {
    "NativePipingSelectedCapRoomsCore": ("ca38cdbb231f84c6e38d82428184499d51d15314",
                                        "nativePipingSelectedCapRoomsTarget_holds"),
    "NativePipingLensHalfPlaneStripCore": ("54bab49ccec3ee85f11ee638595d03fa76f7d00e",
                                          "nativePipingLensHalfPlaneStripTarget_holds"),
    "NativeWhitneyPipingEndpointNormalCore": ("a9962ca7d57538bdf334bdfb1ebd1506b39675e7",
                                              "nativeWhitneyPipingEndpointNormalTarget_holds"),
    "NativePipingExitSourceGermCore": ("36a36c2e97de984c346b9cb12f7ce3cf9dac2f5e",
                                      "nativePipingExitSourceGermTarget_holds"),
    "NativePipingStripDifferentialInputsCore": ("1f7629867e014762a55895a66321a15454dea8d0",
                                               "nativePipingStripDifferentialInputsTarget_holds"),
    "NativePipingMatchedPhysicalStripCore": ("92d2bd3d13f743dd283db529c9c83e53a6a739f3",
                                            "nativePipingMatchedPhysicalStripTarget_holds"),
    "NativePipingEndpointSourceChartsCore": ("0a008ab24572684f185000a50e81759a1e9eb685",
                                            "nativePipingEndpointSourceChartsTarget_holds"),
    "NativePipingSimultaneousWindowsCore": ("cee1191b1a1380c234e467137a7d595dba7d9ca7",
                                           "nativePipingSimultaneousWindowsTarget_holds"),
    "NativePipingCompactCapClearanceCore": ("52ed53310017170243b4930cf17020fa3a648ace",
                                           "nativePipingCompactCapClearanceTarget_holds"),
}
transitive_pins = {
    "NativePipingCompactCapChartsTarget": ("819dfae27bf6099af510288d80b58043a536058f", None),
    "NativePipingFullLensWindowTarget": ("5534998741126e311a96dd4d72a9684e8e3b2e56", None),
}
assert imports(root / "source" / (core + ".lean")) == [target, *direct_pins]
bound_suppliers = {}
resolution = []
missing_from_old = set()
for module, (pin, proof_name) in {**direct_pins, **transitive_pins}.items():
    obj = first_object(module)
    scope = obj.parent.parent
    source = scope / "source" / (module + ".lean")
    rel = source.relative_to(base).as_posix()
    assert git_blob(integration, pin, rel) == source.read_bytes()
    source_sha, object_sha = digest(source), digest(obj)
    found = []
    for receipt in (scope / "build").glob(module + "-*.json"):
        row = read(receipt)
        if row["exit_code"] == 0 and row["source_sha256"] == source_sha and row.get("olean_sha256") == object_sha:
            found.append((receipt, row))
    receipt, row = max(found, key=lambda pair: pair[1]["finished_at"])
    assert row["raw_exit_code"] == 0 and not row["watchdog_reason"] and not row["timed_out"]
    assert Path(row["olean_path"]) == obj
    assert digest(row["source_snapshot"]) == row["source_sha256_after"] == row["source_snapshot_sha256"] == source_sha
    assert digest(row["log_path"]) == row["log_sha256"] and clean_log(row["log_path"])
    assert digest(row["environment_snapshot"]) == row["environment_sha256"] == row["environment_sha256_after"]
    supplier_env = Path(row["environment"])
    assert digest(supplier_env) == row["environment_sha256"]
    assert git_blob(integration, pin, supplier_env.relative_to(base).as_posix()) == supplier_env.read_bytes()
    supplier_cfg = read(row["environment_snapshot"])
    supplier_paths = paths_of(supplier_cfg)
    assert supplier_cfg["explicit_module_aliases"] == env["explicit_module_aliases"]
    assert first_object(module, supplier_paths) == obj
    missing_from_old.update(set(supplier_paths) - set(old_paths))
    names = {name for f in (scope / "source").glob("*.lean") for name in imports(f)}
    verification = scope / "VERIFICATION.json"
    if verification.is_file():
        evidence = read(verification)
        names.update(r["module"] for r in evidence.get("suppliers", []) if isinstance(r, dict) and "module" in r)
        for row_imports in evidence.get("direct_imports", {}).values():
            if isinstance(row_imports, dict):
                names.update(row_imports)
    for name in sorted(names):
        resolved = first_object(name)
        assert resolved == first_object(name, supplier_paths), (module, name)
        resolution.append(dict(supplier=module, dependency=name, first_object=str(resolved),
                               sha256=digest(resolved)))
    bound_suppliers[module] = dict(
        proof_name=proof_name, source=str(source), source_sha256=source_sha, source_commit=pin,
        object=str(obj), object_sha256=object_sha, receipt=str(receipt), receipt_sha256=digest(receipt),
        environment=str(supplier_env), environment_sha256=row["environment_sha256"],
        environment_snapshot=row["environment_snapshot"],
    )
assert missing_from_old == set(additions)
assert len(resolution) == 115

task = read(integration / "coord/lead/tasks" / env["task_id"] / "task.json")
pins = {"proof": task["raw_freeze_commit"], "source": task["raw_source_commit"]}
assert pins == {"proof": "704ba06794ab57a8cef74a380ea663dc410e979f",
                "source": "fbedfc71554e6d436a5c022d8df7f26970de28a7"}
assert {f.stem for f in (root / "source").glob("*.lean")} == modules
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
    sha = row["environment_sha256"]
    assert Path(row["environment_snapshot"]) == env_archives[sha]
    assert digest(row["environment_snapshot"]) == sha == row["environment_sha256_after"]
    assert digest(row["source_snapshot"]) == row["source_sha256"] == row["source_snapshot_sha256"]
    assert row["source_sha256_after"] == row["source_sha256"]
    assert digest(row["log_path"]) == row["log_sha256"]
    log = Path(row["log_path"]).read_text()
    row.update(receipt=str(receipt), receipt_sha256=digest(receipt), source=str(source),
               log=row["log_path"], warnings=len(re.findall(r"\bwarning:", log)))
    attempts.append(row)
    if row["exit_code"] == 0 and row["source_sha256"] == digest(source):
        assert row["raw_exit_code"] == 0 and not row["watchdog_reason"] and not row["timed_out"]
        assert row["warnings"] == 0 and clean_log(row["log_path"])
        assert obj == first_object(module) == Path(row["olean_path"])
        assert digest(obj) == row["olean_sha256"]
        assert module not in accepted
        row.update(first_object=str(obj), object_sha256=row["olean_sha256"], accepted=True)
        accepted[module] = row
    else:
        row["accepted"] = False
assert set(accepted) == modules
for module in (target, literal):
    row = accepted[module]
    assert Path(row["receipt"]).name == module + "-002.json"
    assert row["environment_sha256"] == old_sha
    source = Path(row["source"])
    for repo, pin in ((base, pins["proof"]), (integration, pins["source"])):
        assert git_blob(repo, pin, source.relative_to(base).as_posix()) == source.read_bytes()
        assert git_blob(repo, pin, config_path.relative_to(base).as_posix()) == env_archives[old_sha].read_bytes()
    assert row["finished_at"] <= accepted[core]["started_at"]
assert accepted[literal]["source_sha256"] == task["raw_source_sha256"]
assert Path(accepted[core]["receipt"]).name == core + "-003.json"
assert all(accepted[m]["environment_sha256"] == new_sha for m in (core, main, audit))
assert accepted[core]["finished_at"] <= accepted[main]["started_at"]
assert accepted[main]["finished_at"] <= accepted[audit]["started_at"]
core_failures = {Path(r["receipt"]).name: r for r in attempts if r["module"] == core and r["exit_code"] != 0}
assert set(core_failures) == {core + "-001.json", core + "-002.json"}
assert core_failures[core + "-001.json"]["environment_sha256"] == old_sha
assert core_failures[core + "-002.json"]["environment_sha256"] == new_sha

direct_imports = {}
for module, row in accepted.items():
    source = Path(row["source"])
    code = source.read_text()
    direct_imports[module] = {}
    for dependency in imports(source):
        obj = first_object(dependency)
        if row["environment_sha256"] == old_sha:
            assert obj == first_object(dependency, old_paths)
        direct_imports[module][dependency] = dict(first_object=str(obj), sha256=digest(obj))
    uncommented = re.sub(r"/-.*?-/", "", code, flags=re.S)
    uncommented = re.sub(r'--[^\n]*|#print axioms[^\n]*|"[^"]*"', "", uncommented)
    assert not re.search(r"\b(sorry|admit|sorryAx|axiom|unsafe|partial|implemented_by)\b", uncommented)

gate_log = Path(accepted[audit]["log"]).read_text()
summary, = re.findall(
    r"^ALL (\d+) private (\d+) generated (\d+) CLOSURE (\d+) SUPPLIERS (\d+) EXACT_TARGETS (\d+) LITERALS (\d+) STD3 #\[propext, Classical.choice, Quot.sound\]$",
    gate_log, re.M)
owned, private, generated, closure, suppliers, exact, literals = map(int, summary)
assert (exact, literals) == (1, 1) and closure > 0
assert len(re.findall(r"^AUDIT ", gate_log, re.M)) == owned
assert len(re.findall(r"^SUPPLIED ", gate_log, re.M)) == exact
namespace = "Poincare4D.ActualNativeWhitneySelectedCapFinger."
proof_name = namespace + "nativeWhitneySelectedCapFingerTarget_holds"
raw_name = namespace + "nativeWhitneySelectedCapFingerTarget"
literal_eq_name = namespace + "nativeWhitneySelectedCapFingerTarget_eq_literal"
consumer_name = namespace + "exact_raw_selected_cap_finger"
assert f"SUPPLIED {proof_name} {raw_name} LITERAL {literal_eq_name}" in gate_log.splitlines()
assert f"EXACT_LITERAL_CONSUMER {consumer_name} {proof_name} {literal_eq_name}" in gate_log.splitlines()
assert len(re.findall(r"^EXACT_LITERAL_CONSUMER ", gate_log, re.M)) == 1
provider_rows = re.findall(r"^PROVIDER (\S+) (\S+)$", gate_log, re.M)
assert len(provider_rows) == suppliers == len(set(provider_rows))
for module, (_, proof_name) in direct_pins.items():
    assert any(owner == module and declaration.endswith("." + proof_name)
               for owner, declaration in provider_rows), (module, proof_name)
providers = [dict(module=m, name=n, object=str(first_object(m)), sha256=digest(first_object(m)))
             for m, n in provider_rows]

result = dict(
    status="AUTHOR_COMPILED_SOURCE_BOUND_STD3_ACTUAL_NATIVE_WHITNEY_SELECTED_CAP_FINGER",
    author="root desktop Codex", verification_author="/root/native_pairs_gate", task=env["task_id"],
    at=datetime.datetime.now(datetime.timezone.utc).isoformat(),
    accepted=list(accepted.values()), accepted_mathematical_modules=4, accepted_gate_modules=1,
    owned=owned, private=private, generated=generated, actual_closure=closure,
    exact_targets=exact, full_literals=literals, standard_axioms=std3,
    suppliers=providers, direct_imports=direct_imports, exact_raw_pins=pins,
    bound_direct_and_transitive_suppliers=bound_suppliers, supplier_resolution=resolution,
    resolution_pairs=len(resolution), first_object_aliases=aliases,
    old_environment=dict(path=str(env_archives[old_sha]), sha256=old_sha, path_count=len(old_paths)),
    proof_environment=dict(path=str(config_path), sha256=new_sha, path_count=len(paths)),
    additive_import_repair=dict(appended=[str(p) for p in additions], added_names=added_names,
                                old_prefix_preserved=True, new_name_collisions=0),
    attempts_preserved=attempts, official_compiler_calls=len(attempts),
    failed_attempts=sum(row["exit_code"] != 0 for row in attempts),
    guard_hits=sum(bool(row["watchdog_reason"]) for row in attempts),
    actual_one_step_cap_finger=True, caller_Q_protected=True, original_marked_torus_protection_proved=False,
    original_homotopy_concatenation_new_double_signs_finite_repetition_proved=False,
    original_theorem_complete=False, independent_recompile_performed=False,
)
output = root / "VERIFICATION.json"
output.write_text(json.dumps(result, indent=2) + "\n")
print("PASS", len(accepted), "modules; closure", closure, "VERIFICATION", digest(output))
