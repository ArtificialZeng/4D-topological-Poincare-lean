#!/usr/bin/env python3
"""Bind the exact original current matched window and its actual compiler dependencies."""

from datetime import datetime, timezone
import hashlib
import json
from pathlib import Path
from textwrap import dedent
import re
import subprocess


root = Path(__file__).resolve().parent
codex = root.parents[2]
integration = codex.parent / "integration"
prefix = "OriginalQtCapFingerCurrentMatchedWindow"
target, literal, core, main = (prefix + suffix for suffix in ("Target", "Literal", "Core", "Main"))
ambient, matching, aux, audit = (prefix + suffix for suffix in ("AmbientAux", "MatchAux", "Aux", "Audit"))
modules = (target, literal, ambient, matching, aux, core, main, audit)
proof_pin = "60bb1342e2470f7d6a71009d334003a1a81ee2df"
source_pin = "4a9e68da05a6182fecec947c6e465aa4bb9d2e3f"
coord_pin = "1bc9e4922c323f013663e2abe25ebb5b2fc6ee09"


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
exit_scope = root.parent / "actual_native_piping_current_cap_exit"
appended = [exit_scope / "objects", exit_scope / "source"]
assert env["appended_paths"] == list(map(str, appended))
assert env["appended_supplier_paths"] == parent["appended_supplier_paths"]
assert paths == [root / "objects", root / "source", *parent_paths, *appended]
assert len(parent_paths) == 1720 and len(paths) == 1724
assert env["compatibility_overlay_sha256"] == parent["compatibility_overlay_sha256"]
assert env_path.read_bytes() == git_blob(codex, proof_pin, env_path.relative_to(codex))
assert env_path.read_bytes() == git_blob(integration, source_pin, env_path.relative_to(codex))
assert digest(parent_path) == env["parent_environment"]["sha256"]
assert env["lean"] == parent["lean"]
assert env["watchdog"] == parent["watchdog"]
assert env["watchdog"]["timeout_seconds"] == 240
assert env["watchdog"]["rss_limit_bytes"] == 8589934592
assert digest(driver) == digest(parent_path.with_name("build.py"))
assert driver.read_bytes() == git_blob(codex, proof_pin, driver.relative_to(codex))
assert driver.read_bytes() == git_blob(integration, source_pin, driver.relative_to(codex))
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

archived = {}
bound_suppliers = {}
inherited_providers = {}
for scope_name, earlier_proof, pin, stems in (
    ("actual_original_qt_cap_finger_fresh_arc",
        "b516417667a3536da58d56cd667ae9698015e0e2", "745431f55fb5eacea50193691199663f20671be3",
        ('OriginalQtCapFingerFreshArcTarget', 'OriginalQtCapFingerFreshArcCore')),
    ("actual_native_whitney_piping_whole_arc_tube",
        "eb3c00f65ef7aff91ca174c09effbdc9fad7fd07", "2126def012f76bf74e49b3d1666314d0e5e927d0",
        ('NativeWhitneyPipingWholeArcTubeTarget', 'NativeWhitneyPipingWholeArcTubeCore')),
    ("actual_native_piping_selected_cap_rooms",
        "ade186ab660d9fb918f6f91e52a2895cc04bfed3", "ca38cdbb231f84c6e38d82428184499d51d15314",
        ('NativePipingSelectedCapRoomsCore',)),
    ("actual_native_piping_lens_halfplane_strip",
        "03d6dc48c89de0f8ae049a56ee0aff7c228a07d9", "54bab49ccec3ee85f11ee638595d03fa76f7d00e",
        ('NativePipingLensHalfPlaneStripCore',)),
    ("actual_native_piping_current_cap_exit",
        "43ebe0950f6394d01611174f9db42b40f9c29faa", "e80cc44888f02fb22194a6531bda0af23df40b4b",
        ('NativePipingCurrentCapExitTarget', 'NativePipingCurrentCapExitCore')),
    ("actual_native_piping_strip_differential_inputs",
        "e33e066bc871af6aab93644747c85d8ee5c0b5dc", "1f7629867e014762a55895a66321a15454dea8d0",
        ('NativePipingStripDifferentialInputsCore',)),
    ("actual_native_piping_matched_physical_strip",
        "73e8872878b0ef359aa20490551c3ea520d56e62", "92d2bd3d13f743dd283db529c9c83e53a6a739f3",
        ('NativePipingMatchedPhysicalStripCore',)),
    ("actual_native_piping_endpoint_source_charts",
        "af528a1eb79ea0a20662a93e466b86c6b2841b68", "0a008ab24572684f185000a50e81759a1e9eb685",
        ('NativePipingEndpointSourceChartsCore',)),
    ("actual_native_piping_simultaneous_windows",
        "eda9f7bd8f9a2b9ee0be766ee08e365a4cb4461a", "cee1191b1a1380c234e467137a7d595dba7d9ca7",
        ('NativePipingSimultaneousWindowsCore',)),
    ("actual_native_cap_finger_survivor_room",
        "548e0051c3190e9944de2558bfe611d91853b84f", "2c2fe008b3e4c2b9716441c9bd52e72ecda05d90",
        ('NativeCapFingerSurvivorRoomCore',)),
    ("actual_native_whitney_piping_sphere_safe_window",
        "6319da87655069ec36eaf77955addd2901e98a5e", "b88eafae110fa38aed93eefb9c8ed8ae9e6cfff6",
        ()),
):
    scope = root.parent / scope_name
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

# The two historic imported geometry declarations are bound to their original
# source and original successful receipt, with the actual first objects also
# checked against the later accepted sphere-safe supplier's audit.
historic_project = Path(env["lean"]).parents[3]
historic_commit = "611ef5cffea2c42b666ac9d690cf3b0d47e70126"
historic_geometry = {}
for module, declaration, verification in (
    ("ManifoldArcEuclideanCoordinates", "arcSplit_axis", "verification-matched-arc.json"),
    ("ManifoldArcWholeMove", "manifoldAmbientWindow", "verification-whole-move.json"),
):
    obj = first_object(module)
    source = obj.with_suffix(".lean")
    source_rel = source.relative_to(historic_project)
    verification_path = source.with_name(verification)
    log = source.with_name(module + "-all.log")
    assert git_blob(historic_project, historic_commit, source_rel) == source.read_bytes()
    assert git_blob(historic_project, historic_commit, verification_path.relative_to(historic_project)) == verification_path.read_bytes()
    v = read(verification_path)
    assert v["sources"][str(source_rel)] == digest(source)
    assert v["pass"] and v["axioms_standard_only"] and v["hashes_unchanged"]
    row = next(row for row in v["runs"] if row["source"] == str(source_rel))
    assert row["exit_code"] == 0 and row["log_bytes"] == log.stat().st_size
    name = "Poincare4D.ManifoldArcRealization." + declaration
    previous = inherited_providers[(module, name)]
    assert str(obj) == previous["object"] and digest(obj) == previous["sha256"]
    historic_geometry[module] = dict(source=str(source), source_sha256=digest(source),
        source_commit=historic_commit, object=str(obj), object_sha256=digest(obj),
        historic_log=str(log), historic_log_sha256=digest(log),
        historic_verification=str(verification_path), historic_verification_sha256=digest(verification_path),
        declaration=name)

# Check the full original antecedent/output and exact hoisted tail, with no
# additional hypothesis or reselected witness. Only Literal/Main expand the
# actual tube read into its seven accepted conjuncts.
raw_source = (root / "source" / (target + ".lean")).read_text()
literal_source = (root / "source" / (literal + ".lean")).read_text()
main_source = (root / "source" / (main + ".lean")).read_text()
fresh_scope = parent_path.parents[1]
old_source = (fresh_scope / "source/OriginalQtCapFingerFreshArcTarget.lean").read_text()
start = "  ∀ (T : LevelTree)"
end = "\n\nend Poincare4D."
old_body = old_source[old_source.index(start):old_source.index(end)]
raw_body = raw_source[raw_source.index(start):raw_source.index(end)]
literal_body = literal_source[literal_source.index(start):literal_source.index(" := Iff.rfl")]
main_body = main_source[main_source.index(start):main_source.index(
    " :=\n  originalQtCapFingerCurrentMatchedWindowTarget_literal.mp")]
assert literal_body == main_body
hoist = """    let WindowTail := fun (βc f : ℂ → ieSet T v) (Pmove : Set ℂ)
      (W : Set (ieSet T v)) (pNext yNext : ℂ) (γNext : ℝ → ℂ) =>
"""
antecedent = "    {q : ℂ × ℂ | q.1 ∈ interior complexLens"
call = "                      WindowTail (B 1) (G 1) Pmove W pNext yNext γNext)"
assert raw_body.count(hoist) == raw_body.count(call) == 1
assert raw_body.endswith(call)
assert (raw_body[:raw_body.index(hoist)] +
    raw_body[raw_body.index(antecedent):raw_body.index(call)].rstrip().removesuffix(" ∧") + ")") == old_body
previous_raw = (root / "build" / (target + "-002.source.lean.txt")).read_text()
previous_tail = """                      (
                        let βc := B 1
                        let f := G 1
"""
assert dedent(raw_body[raw_body.index(hoist)+len(hoist):raw_body.index(antecedent)]).rstrip() == \
    dedent(previous_raw[previous_raw.index(previous_tail)+len(previous_tail):previous_raw.index(end)]).removesuffix("))")
tube = "nativeWholeArcTubeRead Γ Qw Tarc rArc ∧"
left, right = raw_body.split(tube)
assert literal_body.startswith(left) and literal_body.endswith(right)
expanded = """(0 < rArc ∧
          (∀ t ∈ Icc (0 : ℝ) 1, Tarc (t,0) = Γ t) ∧
          (∀ t ∈ Icc (0 : ℝ) 1, (fun s : ℝ => Tarc (s,0)) =ᶠ[𝓝 t] Γ) ∧
          (∀ q : ClosedArcTubeDomain rArc, (q.1.val,q.2.val) ∈ Tarc.source) ∧
          IsClosedEmbedding (fun q : ClosedArcTubeDomain rArc => Tarc (q.1.val,q.2.val)) ∧
          (∀ q : ClosedArcTubeDomain rArc, Tarc (q.1.val,q.2.val) ∉ Qw) ∧
          (∀ z ∈ Tarc.source, JFour.IsInteriorPoint (Tarc z))) ∧"""
assert literal_body[len(left):len(literal_body)-len(right)] == expanded
tail_body = dedent(raw_body[raw_body.index(hoist)+len(hoist):raw_body.index(antecedent)]).rstrip()
aux_source = (root / "source" / (aux + ".lean")).read_text()
aux_tail = aux_source[aux_source.index("    let K := closedBall (0 : ℂ) R\n"):
                      aux_source.index(" := by\n  intro K W Γ Qw y₀ y₁")]
expected_aux_prefix = "    let K := closedBall (0 : ℂ) R\n    let W := (g '' Pmove ∪ f '' Pmove)ᶜ\n"
assert aux_tail.startswith(expected_aux_prefix)
assert dedent(aux_tail[len(expected_aux_prefix):]) == tail_body.replace("(ieSet T v)", "X")
core_source = (root / "source" / (core + ".lean")).read_text()
assert core_source.count("ActualOriginalQtCapFingerFreshArc.originalQtCapFingerFreshArcTarget_holds") == 1
assert core_source.count("exact current_matched_window_of_fresh_arc") == 1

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
for earlier, later in ((target, literal), (literal, ambient), (literal, matching),
                       (ambient, aux), (matching, aux), (aux, core), (core, main), (main, audit)):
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
    if row["module"] in frozen:
        for key in ("receipt", "log_path", "source_snapshot", "environment_snapshot"):
            path = Path(row[key])
            rel = path.relative_to(codex)
            assert git_blob(codex, proof_pin, rel) == path.read_bytes() == git_blob(integration, source_pin, rel)
    else:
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
assert (supplier_count, exact, literals) == (15, 1, 1)
assert len(re.findall(r"^AUDIT ", gate_log, re.M)) == owned
assert len(re.findall(r"^SUPPLIED ", gate_log, re.M)) == exact
assert len(re.findall(r"^EXACT_LITERAL_CONSUMER ", gate_log, re.M)) == 1
provider_rows = re.findall(r"^PROVIDER (\S+) (\S+)$", gate_log, re.M)
assert len(provider_rows) == supplier_count == len(set(provider_rows))
providers = [dict(module=m, name=n, object=str(first_object(m)), sha256=digest(first_object(m)))
             for m, n in provider_rows]
direct_rows = re.findall(r"^DIRECT (\S+) (\S+)$", gate_log, re.M)
assert len(direct_rows) == 15 and len(set(direct_rows)) == 15
assert all(name in {row["name"] for row in providers} for _, name in direct_rows)
for row in providers:
    module = row["module"]
    if module in (ambient, matching, aux):
        assert row["sha256"] == accepted[module]["object_sha256"]
        continue
    assert Path(row["object"]) == first_object(module, parent_paths + appended)
    if module in bound_suppliers:
        assert row["sha256"] == bound_suppliers[module]["object_sha256"]
    else:
        assert row["sha256"] == historic_geometry[module]["object_sha256"]

source_reviews = {
    ambient: dict(source_sha256="be217f467e4a54983dbe574f68eaa68421c166f5fc654c0139fc792917d9c141",
        scope="actual Qw disjointness, same axis/tube, exact chart restriction and inverse"),
    matching: dict(source_sha256="cfd768f41183541281ee7a4cbeab7d0d8095fb9015c7195e3f2c5ab4756ba846",
        scope="same current cap, full endpoint fibres, exact chart restrictions and whole cap/lens window"),
    aux: dict(source_sha256="8c945d1b26eaf1f1fbc472c6c4ee1eb828c02140a77c5c04d7dd6c2dd3faa7f1",
        scope="literal same arc/normalization, historical and current tangent separation and exact current exit"),
    core: dict(source_sha256="1a48a9c78bac8cb644a83bc9cf7afe00bed713998c063d2f456a027095450c5c",
        scope="single actual FreshArc application and complete retained original witness with per-same-arc output"),
}
for name, review in source_reviews.items():
    assert review["source_sha256"] == accepted[name]["source_sha256"]
    review.update(reviewer="/root/corner_germs", independent_of_reviewed_proof_author=True,
        scope_status="SCOPED_SOURCE_SEMANTICS_PASS", independent_recompile=False)

result = dict(
    status="AUTHOR_COMPILED_SOURCE_BOUND_STD3_ACTUAL_ORIGINAL_QT_CAP_FINGER_CURRENT_MATCHED_WINDOW",
    author="root desktop Codex with /root/native_pairs_gate three Aux files and /root/corner_germs Main/Audit and binding",
    task=env["task_id"], at=datetime.now(timezone.utc).isoformat(),
    accepted=[accepted[name] for name in modules], accepted_mathematical_modules=7,
    accepted_gate_modules=1, owned=owned, private=private, generated=generated,
    actual_closure=closure, exact_targets=exact, full_literals=literals,
    standard_axioms=["propext", "Classical.choice", "Quot.sound"],
    suppliers=providers,
    direct_proof_consumptions=[dict(user=user, supplier=supplier) for user, supplier in direct_rows],
    direct_imports=direct_imports, exact_raw_pins=frozen,
    parent_environment=env["parent_environment"], appended_paths=list(map(str, appended)),
    first_object_aliases=inherited_aliases, inherited_supplier_evidence=archived,
    bound_parent_suppliers=bound_suppliers, bound_historic_geometry=historic_geometry,
    scoped_source_reviews=source_reviews,
    attempts_preserved=attempts, official_compiler_calls=len(attempts),
    failed_attempts=sum(row["exit_code"] != 0 for row in attempts),
    warning_attempts=sum(row["warnings"] > 0 for row in attempts),
    guard_hits=sum(bool(row["watchdog_reason"]) for row in attempts),
    raw_source_review=dict(reviewer="/root/corner_germs",
        verdict="SCOPED_SOURCE_AND_OFFICIAL_EVIDENCE_PASS",
        target_sha256=frozen[target]["source_sha256"], literal_sha256=frozen[literal]["source_sha256"],
        exact_old_proposition_retained=True, exact_same_bound_tail_call=True,
        full_literal_expands_only_actual_tube_read=True, independent_recompile=False),
    entire_old_input_and_output_and_same_fresh_arc_retained=True,
    actual_closed_tube_and_same_forward_inverse_ambient_window_in_canonical_W=True,
    exact_normalized_lens_same_historical_current_exit_and_current_matched_strip=True,
    exact_whole_current_cap_and_lens_window_start_isolation=True,
    fresh_old_Q_Qt_or_sphere_avoidance_proved=False,
    further_cap_move_or_finite_iteration_proved=False,
    independent_recompile=False, original_theorem_complete=False,
)
output = root / "VERIFICATION.json"
output.write_text(json.dumps(result, indent=2) + "\n")
print("PASS", len(accepted), "modules; closure", closure, "VERIFICATION", digest(output))
