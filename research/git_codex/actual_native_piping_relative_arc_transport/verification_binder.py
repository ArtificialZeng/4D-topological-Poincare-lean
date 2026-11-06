#!/usr/bin/env python3
"""Bind the relative piping arc packet to its frozen source and compiler evidence."""

from datetime import datetime, timezone
import hashlib
import json
from pathlib import Path
import re
import subprocess


root = Path(__file__).resolve().parent
codex = root.parents[2]
integration = codex.parent / "integration"
prefix = "NativePipingRelativeArcTransport"
target, literal, core, main = (prefix + suffix for suffix in ("Target", "Literal", "Core", "Main"))
audit = "Audit" + prefix
modules = (target, literal, core, main, audit)
proof_pin = "11edcd4deade95ec44e71e9a2c488a7a0514a70d"
source_pin = "fe945363533a3e3659cf5c9b89345b50bdba084f"
coord_pin = "33badabf083f8f68bcd562298a361c13070ff8e2"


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
assert paths == [root / "objects", root / "source", *parent_paths]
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


for alias, record in env["explicit_module_aliases"].items():
    obj = first_object(alias)
    assert obj == first_object(alias, parent_paths)
    assert digest(obj) == record["sha256"] == digest(record["original_object"])

bound_suppliers = {}
published_evidence = {}
for module, scope, src_pin, evidence_pin, attempt in (
    ("NativeWhitneyPipingCellAvoidanceTarget", "actual_native_whitney_piping_cell_avoidance",
     "9a3f06f025f9c1bbc8923c64041c732d0476ab6a", "a0c8080c675e1923db5dbeab7ddd842222339b84", 2),
    ("NativeWhitneyPipingTransitionBlocksCore", "actual_native_whitney_piping_transition_blocks",
     "f5210ffa23d9c66efddcc87b4e3cf89dd6b8948f", "f5210ffa23d9c66efddcc87b4e3cf89dd6b8948f", 2),
):
    obj = first_object(module)
    assert obj == first_object(module, parent_paths)
    packet = root.parent / scope
    source = packet / "source" / (module + ".lean")
    receipt = packet / "build" / f"{module}-{attempt:03}.json"
    verification = packet / "VERIFICATION.json"
    assert git_blob(integration, src_pin, source.relative_to(codex)) == source.read_bytes()
    assert git_blob(integration, evidence_pin, verification.relative_to(codex)) == verification.read_bytes()
    r = read(receipt)
    v = read(verification)
    previous = next(row for row in v["accepted"] if row["module"] == module)
    assert previous["receipt_sha256"] == digest(receipt)
    assert r["exit_code"] == r["raw_exit_code"] == 0 and not r["watchdog_reason"] and not r["timed_out"]
    assert digest(source) == r["source_sha256"] == r["source_sha256_after"]
    assert digest(r["source_snapshot"]) == r["source_snapshot_sha256"] == digest(source)
    assert digest(r["environment_snapshot"]) == r["environment_sha256"] == r["environment_sha256_after"]
    assert obj == Path(r["olean_path"]) and digest(obj) == r["olean_sha256"]
    assert digest(r["log_path"]) == r["log_sha256"]
    assert not re.search(r"\bwarning:|\berror:|sorryAx", Path(r["log_path"]).read_text())
    bound_suppliers[module] = dict(
        source=str(source), source_sha256=digest(source), source_integration_commit=src_pin,
        object=str(obj), object_sha256=digest(obj), receipt=str(receipt), receipt_sha256=digest(receipt),
        evidence_commit=evidence_pin, evidence_sha256=digest(verification),
    )
    published_evidence[module] = v

vendor_module = "DifferentialGeometry.Topology.VectorField.PartialDiffeomorphLinearization"
vendor_pin = "fd2f07fba4c6c102ba626c59153ad98da8f0d442"
vendor_obj = first_object(vendor_module)
assert vendor_obj == first_object(vendor_module, parent_paths)
vendor_repo = Path(env["lean"]).parents[3] / "stable435/differential-geometry"
vendor_rel = Path(vendor_module.replace(".", "/") + ".lean")
vendor_source = vendor_repo / vendor_rel
assert vendor_obj.resolve() == (vendor_repo / ".lake/build/lib/lean" / vendor_rel).with_suffix(".olean")
assert git_blob(vendor_repo, vendor_pin, vendor_rel) == vendor_source.read_bytes()
vendor_trace = vendor_obj.resolve().with_suffix(".trace")
assert not read(vendor_trace)["synthetic"]
vendor_evidence = next(row for row in
    published_evidence["NativeWhitneyPipingTransitionBlocksCore"]["suppliers"] if row["module"] == vendor_module)
assert vendor_evidence["object"] == str(vendor_obj) and vendor_evidence["sha256"] == digest(vendor_obj)
bound_suppliers[vendor_module] = dict(
    source=str(vendor_source), source_sha256=digest(vendor_source), vendor_source_commit=vendor_pin,
    object=str(vendor_obj), object_sha256=digest(vendor_obj),
    cached_lake_trace=str(vendor_trace), cached_lake_trace_sha256=digest(vendor_trace),
    prior_object_receipt_commit=bound_suppliers["NativeWhitneyPipingTransitionBlocksCore"]["evidence_commit"],
    provenance="Inherited cached provider, matched to prior object receipt and pinned vendor source. No rebuild.",
)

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
               for p in [*parent_paths, lean_lib])
for earlier, later in ((target, literal), (literal, core), (literal, main), (core, main), (main, audit)):
    assert accepted[earlier]["finished_at"] <= accepted[later]["started_at"]
early_literal, = [row for row in attempts if Path(row["receipt"]).name == literal + "-001.json"]
assert early_literal["exit_code"] == early_literal["raw_exit_code"] == 1
assert not early_literal["watchdog_reason"] and not early_literal["timed_out"]
assert "unknown module prefix 'NativePipingRelativeArcTransportTarget'" in Path(early_literal["log_path"]).read_text()
assert early_literal["started_at"] < accepted[target]["finished_at"]
assert early_literal["source_sha256"] == accepted[literal]["source_sha256"]

task_path = Path("coord/lead/tasks") / env["task_id"] / "task.json"
frozen_task = json.loads(git_blob(integration, coord_pin, task_path))
assert frozen_task["raw_freeze_commit"] == proof_pin and frozen_task["raw_source_commit"] == source_pin
frozen = {}
for name in (target, literal):
    source = Path(accepted[name]["source"])
    paths_to_bind = [source, *(Path(accepted[name][key]) for key in ("receipt", "log_path", "source_snapshot"))]
    if name == literal:
        paths_to_bind += [Path(early_literal[key]) for key in ("receipt", "log_path", "source_snapshot")]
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
            assert obj == first_object(dependency, parent_paths)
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
for row in providers:
    assert Path(row["object"]) == first_object(row["module"], parent_paths)
    if row["module"] in bound_suppliers:
        assert row["sha256"] == bound_suppliers[row["module"]]["object_sha256"]

result = dict(
    status="AUTHOR_COMPILED_SOURCE_BOUND_STD3_NATIVE_PIPING_RELATIVE_ARC_TRANSPORT",
    author="root desktop Codex, with /root/corner_germs Main/Audit and binding",
    task=env["task_id"], at=datetime.now(timezone.utc).isoformat(),
    accepted=[accepted[name] for name in modules], accepted_mathematical_modules=4,
    accepted_gate_modules=1, owned=owned, private=private, generated=generated,
    actual_closure=closure, exact_targets=exact, full_literals=literals,
    standard_axioms=["propext", "Classical.choice", "Quot.sound"],
    suppliers=providers, direct_imports=direct_imports, exact_raw_pins=frozen,
    parent_environment=env["parent_environment"], appended_paths=[], bound_parent_suppliers=bound_suppliers,
    attempts_preserved=attempts, official_compiler_calls=len(attempts),
    failed_attempts=sum(row["exit_code"] != 0 for row in attempts),
    warning_attempts=sum(row["warnings"] > 0 for row in attempts),
    guard_hits=sum(bool(row["watchdog_reason"]) for row in attempts),
    early_literal_failure="Literal001 began before Target001 emitted its object. Identical source passed Literal002.",
    retained_original_selected_source_arc_and_parameters=True,
    full_endpoint_derivative_from_actual_cap_germ=True,
    whole_lens_fibre_uniqueness_and_exact_cap_incidence_preserved=True,
    relative_lens_transport_laws_explicit_inputs=True,
    new_cap_finger_or_original_full_witness_proved=False,
    independent_recompile=False, original_theorem_complete=False,
)
output = root / "VERIFICATION.json"
output.write_text(json.dumps(result, indent=2) + "\n")
print("PASS", len(accepted), "modules; closure", closure, "VERIFICATION", digest(output))
