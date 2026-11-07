#!/usr/bin/env python3
"""Bind the exact original fresh-arc proof and its actual compiler dependencies."""

from datetime import datetime, timezone
import hashlib
import json
from pathlib import Path
import re
import subprocess


root = Path(__file__).resolve().parent
codex = root.parents[2]
integration = codex.parent / "integration"
prefix = "OriginalQtCapFingerFreshArc"
target, literal, core, main = (prefix + suffix for suffix in ("Target", "Literal", "Core", "Main"))
aux = prefix + "Aux"
audit = prefix + "Audit"
modules = (target, literal, aux, core, main, audit)
proof_pin = "e0b7ca1eaae58b8a3c278e3f951d70a6a18891f3"
source_pin = "b9905231344ea918dd273ca701aaa3b7063fb419"
coord_pin = "a55390683e4d8b802adc036a71230d1f9271cb8a"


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
assert len(parent_paths) == 1718 and len(paths) == 1720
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

punctured_scope = parent_path.parents[1]
punctured_pin = "613e395f5ec3d9cb4a8641a70ea29557a4b3c54d"
punctured_proof = "d55d4b156b604cc09d1332faf5e80a5372ffa8c6"
avoidance_scope = root.parent / "actual_native_whitney_piping_cell_avoidance"
avoidance_pin = "a0c8080c675e1923db5dbeab7ddd842222339b84"
avoidance_proof = "7aae17543aa0ddffd35dff810cfb8311799af472"
protected_scope = root.parent / "actual_original_qt_protected_cap_finger"
protected_pin = "c2eef2bc41373bbaedbb59b479b1253481e0b001"
protected_proof = "6b795beaeba8bf8f32b376dec0119cc147d79ecb"
survivor_scope = root.parent / "actual_native_cap_finger_survivor_room"
survivor_pin = "2c2fe008b3e4c2b9716441c9bd52e72ecda05d90"
survivor_proof = "548e0051c3190e9944de2558bfe611d91853b84f"
current_exit_scope = root.parent / "actual_native_piping_current_cap_exit"
current_exit_pin = "e80cc44888f02fb22194a6531bda0af23df40b4b"
current_exit_proof = "43ebe0950f6394d01611174f9db42b40f9c29faa"
archived = {}
bound_suppliers = {}
inherited_providers = {}
for scope, pin, earlier_proof, stems in (
    (punctured_scope, punctured_pin, punctured_proof,
        ("OriginalQtCapFingerPuncturedRoomTarget", "OriginalQtCapFingerPuncturedRoomCore")),
    (avoidance_scope, avoidance_pin, avoidance_proof, ("NativeWhitneyPipingArcFiniteAvoidanceCore",)),
    (protected_scope, protected_pin, protected_proof, ("OriginalQtProtectedCapFingerComplementary",)),
    (survivor_scope, survivor_pin, survivor_proof, ("NativeCapFingerSurvivorRoomCore",)),
    (current_exit_scope, current_exit_pin, current_exit_proof, ()),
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

# Bind the library source for transporting interiority by the actual H 1.
interior_module = "Mathlib.Geometry.Manifold.IsManifold.InteriorBoundary"
interior_obj = first_object(interior_module)
mathlib = Path(env["lean"]).parents[3] / "stable435/formal/.lake/packages/mathlib"
interior_relative = Path(interior_module.replace(".", "/") + ".lean")
interior_source = mathlib / interior_relative
mathlib_pin = "56a005855ea17e0b0958f73ec801ae140b0a1679"
assert git_blob(mathlib, mathlib_pin, interior_relative) == interior_source.read_bytes()
assert interior_obj.resolve() == (mathlib / ".lake/build/lib/lean" / interior_relative).with_suffix(".olean")
interior_binding = dict(source=str(interior_source), source_sha256=digest(interior_source),
    source_commit=mathlib_pin, object=str(interior_obj), object_sha256=digest(interior_obj))

# Compare the complete original parent telescope and output. The only delta
# is four old same-family premises and the appended fresh-arc conclusions.
raw_source = (root / "source" / (target + ".lean")).read_text()
literal_source = (root / "source" / (literal + ".lean")).read_text()
main_source = (root / "source" / (main + ".lean")).read_text()
parent_source = (punctured_scope / "source/OriginalQtCapFingerPuncturedRoomTarget.lean").read_text()
start = "  ∀ (T : LevelTree)"
end = "\nend Poincare4D."
old_body = parent_source[parent_source.index(start):parent_source.index(end)].rstrip()
raw_body = raw_source[raw_source.index(start):raw_source.index(end)].rstrip()
literal_body = literal_source[literal_source.index(start):literal_source.index(" := Iff.rfl")].rstrip()
main_body = main_source[main_source.index(start):main_source.index(
    " :=\n  originalQtCapFingerFreshArcTarget_literal.mp")].rstrip()
assert raw_body == literal_body == main_body
new_input = "    (∀ z ∈ frontier complexLens, ∀ x ∈ complexLens, β z = β x → z = x) →"
parent_output = "    OriginalImmersionWitness T hT w F g ∧"
new_output = "                  (∀ z ∈ complexLens, JFour.IsInteriorPoint (B 1 z)) ∧"
preserved = raw_body[:raw_body.index(new_input)] + raw_body[
    raw_body.index(parent_output):raw_body.index(new_output)].rstrip().removesuffix(" ∧")
assert preserved == old_body
expected_historical = """
    (∀ z ∈ frontier complexLens, ∀ x ∈ complexLens, β z = β x → z = x) →
    (selfPairs β complexLens).Finite →
    (∀ z ∈ complexLens, JFour.IsInteriorPoint (β z)) →
    (∀ z ∈ interior complexLens, ∀ x ∈ K, β z = g x →
      x ∈ ball (0 : ℂ) R ∧
      K ∩ g ⁻¹' {β z} = {x} ∧ complexLens ∩ β ⁻¹' {g x} = {z} ∧
      ∀ h : g x = β z, IsCompl (mfderiv IPlane JFour β z).range
        (((tangentTransport h).toContinuousLinearMap.comp (mfderiv IPlane JFour g x)).range)) →
"""
assert raw_body[raw_body.index(new_input):raw_body.index(parent_output)].strip() == expected_historical.strip()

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
    if name != audit:
        log = Path(row["log_path"]).read_text()
        assert re.search(r"depends on axioms: \[propext,\s+Classical.choice,\s+Quot.sound\]", log), name
    assert all(not (p / (name + ".olean")).exists() and not (p / (name + ".lean")).exists()
               for p in [*parent_paths, *appended, lean_lib])
for earlier, later in ((target, literal), (literal, aux), (aux, core), (core, main), (main, audit)):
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
assert (supplier_count, exact, literals) == (11, 1, 1)
assert len(re.findall(r"^AUDIT ", gate_log, re.M)) == owned
assert len(re.findall(r"^SUPPLIED ", gate_log, re.M)) == exact
assert len(re.findall(r"^EXACT_LITERAL_CONSUMER ", gate_log, re.M)) == 1
provider_rows = re.findall(r"^PROVIDER (\S+) (\S+)$", gate_log, re.M)
assert len(provider_rows) == supplier_count == len(set(provider_rows))
providers = [dict(module=m, name=n, object=str(first_object(m)), sha256=digest(first_object(m)))
             for m, n in provider_rows]
direct_rows = re.findall(r"^DIRECT (\S+) (\S+)$", gate_log, re.M)
assert len(direct_rows) == 8 and len(set(direct_rows)) == 8
assert all(name in {row["name"] for row in providers} for _, name in direct_rows)
for row in providers:
    module, name = row["module"], row["name"]
    if module == aux:
        assert row["sha256"] == accepted[aux]["object_sha256"]
        continue
    assert Path(row["object"]) == first_object(module, parent_paths + appended)
    if module in bound_suppliers:
        assert row["sha256"] == bound_suppliers[module]["object_sha256"]
    elif module == interior_module:
        assert row["sha256"] == interior_binding["object_sha256"]
    else:
        old = inherited_providers[(module, name)]
        assert row["object"] == old["object"] and row["sha256"] == old["sha256"]

source_reviews = {
    aux: dict(source_sha256="2734db8f66fee574a3bf8d657221fc8c9ba721d7806b9f66c92ebbbad128d22f",
        scope="same historical g/D/C, deleted source exclusion, current whole-K fibres and all-time source germs"),
    core: dict(source_sha256="203171cd7ea679bca1bc0d006bbd9472d862571f057c9008a27c28b38c99eacb",
        scope="single parent invocation, complete same-witness tuple, current interiority and exact surviving-pair consumer"),
}
for name, review in source_reviews.items():
    assert review["source_sha256"] == accepted[name]["source_sha256"]
    review.update(reviewer="/root/corner_germs", independent_of_reviewed_proof_author=True,
        scope_status="SCOPED_SOURCE_SEMANTICS_PASS", independent_recompile=False)

result = dict(
    status="AUTHOR_COMPILED_SOURCE_BOUND_STD3_ACTUAL_ORIGINAL_QT_CAP_FINGER_FRESH_ARC",
    author="root desktop Codex with /root/native_pairs_gate Aux and /root/corner_germs Main/Audit and binding",
    task=env["task_id"], at=datetime.now(timezone.utc).isoformat(),
    accepted=[accepted[name] for name in modules], accepted_mathematical_modules=5,
    accepted_gate_modules=1, owned=owned, private=private, generated=generated,
    actual_closure=closure, exact_targets=exact, full_literals=literals,
    standard_axioms=["propext", "Classical.choice", "Quot.sound"],
    suppliers=providers,
    direct_proof_consumptions=[dict(user=user, supplier=supplier) for user, supplier in direct_rows],
    direct_imports=direct_imports, exact_raw_pins=frozen,
    parent_environment=env["parent_environment"], appended_paths=list(map(str, appended)),
    first_object_aliases=inherited_aliases, inherited_supplier_evidence=archived,
    bound_parent_suppliers=bound_suppliers, bound_interiority_library_provider=interior_binding,
    scoped_source_reviews=source_reviews,
    attempts_preserved=attempts, official_compiler_calls=len(attempts),
    failed_attempts=sum(row["exit_code"] != 0 for row in attempts),
    warning_attempts=sum(row["warnings"] > 0 for row in attempts),
    guard_hits=sum(bool(row["watchdog_reason"]) for row in attempts),
    entire_old_input_and_output_and_four_exact_same_family_inputs=True,
    every_actual_surviving_pair_has_fresh_historical_indexed_arc_inside_same_W=True,
    exact_current_cap_intersection_full_K_fibres_and_unrestricted_source_germs=True,
    actual_current_lens_interiority_and_current_start_native_complementarity=True,
    fresh_ambient_tube_Qt_safe_chart_or_matched_strip_proved=False,
    finite_repetition_proved=False,
    independent_recompile=False, original_theorem_complete=False,
)
output = root / "VERIFICATION.json"
output.write_text(json.dumps(result, indent=2) + "\n")
print("PASS", len(accepted), "modules; closure", closure, "VERIFICATION", digest(output))
