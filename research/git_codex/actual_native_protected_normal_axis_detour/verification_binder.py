#!/usr/bin/env python3
"""Bind actual protected axis detour sources, objects, suppliers, and bounded receipts."""

import datetime
import hashlib
import json
from pathlib import Path
import re
import subprocess


root = Path(__file__).resolve().parent
base = root.parents[2]
integration = base.parent / "integration"
target = "NativeProtectedNormalAxisDetourTarget"
literal = "NativeProtectedNormalAxisDetourLiteral"
core = "NativeProtectedNormalAxisDetourCore"
main = "NativeProtectedNormalAxisDetourMain"
audit = "AuditNativeProtectedNormalAxisDetour"
alias = "NativeProtectedPerturbationCompat"
modules = (target, literal, alias, core, main, audit)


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
added = []
assert env["added_dependency_paths"] == added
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
    pkg = module.split(".")[0]
    root = next(path for path in [*search, lean_lib]
                if (path / pkg).is_dir() or (path / (pkg + ".olean")).exists())
    result = root / rel
    assert result.is_file(), f"Lean first package root shadows module: {result}"
    return result


for inherited_alias, record in env["explicit_module_aliases"].items():
    assert first_object(inherited_alias) == first_object(inherited_alias, parent_paths)
    assert digest(first_object(inherited_alias)) == record["sha256"] == digest(record["original_object"])

bound_suppliers = {}
# The actual arc coordinate object is inherited from the original compiled
# manifold-arc packet. Its historic per-module log and source receipt are
# checked without suggesting that the old packet stored a modern object receipt.
arc = "ManifoldArcEuclideanCoordinates"
arc_obj = first_object(arc)
arc_src = arc_obj.with_suffix(".lean")
arc_log = arc_obj.parent / (arc + "-all.log")
arc_verification = arc_obj.parent / "verification-matched-arc.json"
arc_record = read(arc_verification)
arc_rel = "research/manifold_arc_realization/" + arc_src.name
assert arc_obj == first_object(arc, parent_paths)
assert git_blob(integration, "611ef5cff", arc_rel) == arc_src.read_bytes()
assert arc_record["sources"][arc_rel] == digest(arc_src)
assert arc_record["pass"] and arc_record["axioms_standard_only"]
assert any(r["source"] == arc_rel and r["exit_code"] == 0 and r["log_bytes"] == 0
           for r in arc_record["runs"])
assert not arc_log.read_bytes()
bound_suppliers[arc] = dict(source=str(arc_src), source_sha256=digest(arc_src),
    source_integration_commit="611ef5cff", object=str(arc_obj), object_sha256=digest(arc_obj),
    inherited_verification=str(arc_verification), inherited_verification_sha256=digest(arc_verification),
    historic_log=str(arc_log), historic_log_sha256=digest(arc_log))

# Lean 4.35 resolves by the first package directory. The earlier inherited
# DifferentialGeometry tree has no Perturbation, so the exact source is compiled
# locally under a distinct top-level module name with unchanged declaration names.
compat = env["explicit_source_module_aliases"][alias]
assert compat["original_module"] == "DifferentialGeometry.Topology.Diffeomorph.Perturbation"
vendor_source = Path(compat["source"])
vendor_root = vendor_source.parents[4]
vendor_rel = vendor_source.relative_to(base).as_posix()
original_vendor_pin = "e1d66163ea3610a4096cd1d9134841bed475eab8"
vendor_meta = read(vendor_root / "SUPPLIER.json")
canonical_source = Path(vendor_meta["source"])
vendor_obj = vendor_root / "objects/DifferentialGeometry/Topology/Diffeomorph/Perturbation.olean"
vendor_receipt = vendor_root / "build/DifferentialGeometry.Topology.Diffeomorph.json"
vr = read(vendor_receipt)
assert vr["exit_code"] == vr["raw_exit_code"] == 0 and not vr["watchdog_reason"]
assert vendor_meta["byte_identical"] and compat["source_sha256"] == vendor_meta["sha256"]
assert vendor_source.read_bytes() == canonical_source.read_bytes() == git_blob(base, original_vendor_pin, vendor_rel)
assert digest(vendor_source) == digest(root / "source" / (alias + ".lean")) == vr["source_sha256"]
assert digest(vr["source_snapshot"]) == vr["source_snapshot_sha256"] == vr["source_sha256"]
assert Path(vr["olean_path"]) == vendor_obj and digest(vendor_obj) == vr["olean_sha256"]
assert digest(vr["log_path"]) == vr["log_sha256"] and not Path(vr["log_path"]).read_bytes()
assert digest(vr["environment_snapshot"]) == vr["environment_sha256"] == vr["environment_sha256_after"]
vendor_paths = [Path(p) for p in read(vr["environment_snapshot"])["LEAN_PATH"].split(":")]
compat_imports = {}
for m in re.findall(r"^import ([A-Za-z0-9_.]+)$", vendor_source.read_text(), re.M):
    resolved = first_object(m)
    historic = first_object(m, vendor_paths)
    assert digest(resolved) == digest(historic)
    compat_imports[m] = dict(current=str(resolved), historic=str(historic), sha256=digest(resolved))
bound_suppliers[alias] = dict(original_module=compat["original_module"], local_alias=alias,
    canonical_source=str(canonical_source), vendored_source=str(vendor_source),
    source_sha256=digest(vendor_source), vendor_source_commit=original_vendor_pin,
    historic_object=str(vendor_obj), historic_object_sha256=digest(vendor_obj),
    historic_receipt=str(vendor_receipt), historic_receipt_sha256=digest(vendor_receipt),
    unchanged_import_objects=compat_imports)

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
    assert row["environment_sha256"] == row["environment_sha256_after"] == digest(row["environment_snapshot"])
    archived = read(row["environment_snapshot"])
    assert archived["watchdog"] == env["watchdog"] and archived["lean"] == env["lean"]
    assert archived["explicit_module_aliases"] == env["explicit_module_aliases"]
    assert archived["LEAN_PATH"].split(":")[:len(paths)] == list(map(str, paths))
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
        if name not in (target, literal):
            assert row["environment_sha256"] == digest(env_path)
        row.update(first_object=str(obj), object_sha256=row["olean_sha256"], log=row["log_path"])
        accepted[name] = row

assert set(accepted) == set(modules)
for name, row in accepted.items():
    assert digest(row["first_object"]) == row["object_sha256"]
    assert all(not (p / (name + ".olean")).exists() and not (p / (name + ".lean")).exists()
               for p in [*parent_paths, *added, lean_lib])
for earlier, later in ((target, core), (alias, core), (literal, main), (core, main), (main, audit)):
    assert accepted[earlier]["finished_at"] <= accepted[later]["started_at"]

task = read(integration / "coord/lead/tasks" / env["task_id"] / "task.json")
pins = {"proof": task["raw_freeze_commit"], "source": task["raw_source_commit"]}
assert pins == {"proof": "1b8412ff09a55e5a85b35ed5617396b7c9cf782b",
                "source": "dbc5076405744eb8ff930818858fa1b1fc622b64"}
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
assert (supplier_count, exact, literals) == (11, 2, 1)
assert len(re.findall(r"^AUDIT ", gate_log, re.M)) == owned
assert len(re.findall(r"^SUPPLIED ", gate_log, re.M)) == exact
provider_rows = re.findall(r"^PROVIDER (\S+) (\S+)$", gate_log, re.M)
assert len(provider_rows) == supplier_count == len(set(provider_rows))
providers = [dict(module=m, name=n, object=str(first_object(m)), sha256=digest(first_object(m)))
             for m, n in provider_rows]

result = dict(
    status="AUTHOR_COMPILED_SOURCE_BOUND_STD3_ACTUAL_NATIVE_PROTECTED_NORMAL_AXIS_DETOUR",
    author="/root/corner_germs", task=env["task_id"],
    at=datetime.datetime.now(datetime.timezone.utc).isoformat(),
    accepted=[accepted[name] for name in modules], accepted_mathematical_modules=4,
    accepted_gate_modules=1, exact_reference_alias_modules=1, owned=owned, private=private, generated=generated,
    actual_closure=closure, exact_targets=exact, full_literals=literals,
    standard_axioms=["propext", "Classical.choice", "Quot.sound"],
    suppliers=providers, direct_imports=direct_imports, exact_raw_pins=frozen,
    parent_environment=env["parent_environment"], appended_paths=list(map(str, added)),
    bound_parent_suppliers=bound_suppliers,
    attempts_preserved=attempts, official_compiler_calls=len(attempts),
    failed_attempts=sum(row["exit_code"] != 0 for row in attempts),
    warning_attempts=sum(row["warnings"] > 0 for row in attempts),
    guard_hits=sum(bool(row["watchdog_reason"]) for row in attempts),
    entire_closed_axis_reaches_open_avoidance_region=True,
    actual_ambient_diffeomorphisms_with_jointly_smooth_inverse=True,
    common_compact_support_in_caller_U_and_both_maps_preserve_O=True,
    first_coordinate_preserved_for_all_times_and_all_ambient_points=True,
    original_torus_consumer_and_original_cap_move_proved=False,
    independent_recompile=False, original_theorem_complete=False,
)
output = root / "VERIFICATION.json"
output.write_text(json.dumps(result, indent=2) + "\n")
print("PASS", len(accepted), "modules; closure", closure, "VERIFICATION", digest(output))
