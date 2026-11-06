#!/usr/bin/env python3
"""Bind the original Qt-protected cap finger to its complete contracts and compiler evidence."""

from datetime import datetime, timezone
import hashlib
import json
from pathlib import Path
import re
import subprocess


root = Path(__file__).resolve().parent
codex = root.parents[2]
integration = codex.parent / "integration"
prefix = "OriginalQtProtectedCapFinger"
target, literal, core, main = (prefix + suffix for suffix in ("Target", "Literal", "Core", "Main"))
audit = "Audit" + prefix
helper = prefix + "Complementary"
modules = (target, literal, helper, core, main, audit)
proof_pin = "c82688e1373e788802995c308e42ab3602616f98"
source_pin = "18e57049484ee704e870ee209afed3347ee4c25c"
coord_pin = "c5dd72931f331671c4f4e63108cd45361e18dde5"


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
arc_scope = root.parent / "actual_native_piping_relative_arc_transport"
signed_scope = root.parent / "actual_native_whitney_cap_finger_signed_doubles"
ledger_scope = root.parent / "actual_native_whitney_cap_finger_double_ledger"
appended = [scope / part for scope in (arc_scope, signed_scope, ledger_scope)
            for part in ("objects", "source")]
assert paths == [root / "objects", root / "source", *parent_paths, *appended]
assert len(parent_paths) == 1702 and len(paths) == 1710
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

lens_scope = parent_path.parents[1]
lens_pin = "b8f5b2eb957de892b02a3e1b2c9b5a2fc1df09c0"
arc_pin = "5796c1679027863eb0d2c0509ef667dde8805de7"
signed_pin = "40cb11724c4aaee5d86e6e8790312a6326e11202"
ledger_pin = "7dae648c2578065aaf01f72d3b5464c73bb3b616"
archived = {}
bound_suppliers = {}
inherited_providers = {}
for scope, pin, stems in (
    (lens_scope, lens_pin, ("OriginalRelativeLensGeometryTarget", "OriginalRelativeLensGeometryCore")),
    (arc_scope, arc_pin, ("NativePipingRelativeArcTransportTarget", "NativePipingRelativeArcTransportCore")),
    (signed_scope, signed_pin, ("NativeWhitneyCapFingerSignedDoublesTarget",
        "NativeWhitneyCapFingerSignedDoublesCore", "NativeWhitneyCapFingerSignedDoublesGeometry",
        "NativeWhitneyCapFingerSignedDoublesTransfer")),
    (ledger_scope, ledger_pin, ("NativeWhitneyCapFingerDoubleLedgerCore",)),
):
    verification = scope / "VERIFICATION.json"
    assert git_blob(integration, pin, verification.relative_to(codex)) == verification.read_bytes()
    v = read(verification)
    assert v["standard_axioms"] == ["propext", "Classical.choice", "Quot.sound"]
    archived[scope.name] = dict(commit=pin, verification_sha256=digest(verification))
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
        for path in (source, receipt, Path(r["source_snapshot"]), Path(r["log_path"])):
            assert git_blob(integration, pin, path.relative_to(codex)) == path.read_bytes(), path
        assert digest(receipt) == previous["receipt_sha256"]
        assert digest(source) == r["source_sha256"] == r["source_sha256_after"] == digest(r["source_snapshot"])
        assert digest(r["environment_snapshot"]) == r["environment_sha256"] == r["environment_sha256_after"]
        assert obj == Path(r["olean_path"]) and digest(obj) == r["olean_sha256"] == previous["object_sha256"]
        assert digest(r["log_path"]) == r["log_sha256"]
        assert not re.search(r"\bwarning:|\berror:|sorryAx", Path(r["log_path"]).read_text())
        bound_suppliers[module] = dict(source=str(source), source_sha256=digest(source), source_commit=pin,
            object=str(obj), object_sha256=digest(obj), receipt=str(receipt), receipt_sha256=digest(receipt))

# Bind the exact native tangent-transport provider used by the cap-hit germ proof.
algebra = "NativePairDerivativeAlgebra"
algebra_obj = first_object(algebra)
algebra_scope = algebra_obj.parents[1]
algebra_repo = codex.parent / "codex-2"
algebra_proof = "15e74e772ff51b652797b213c900da6e9680cb78"
algebra_integration = "8385ac18c42a6fa31f0e2a91372b90285fcb3efe"
algebra_source = algebra_scope / "source" / (algebra + ".lean")
algebra_receipt = algebra_scope / "build" / (algebra + "-004.json")
ar = read(algebra_receipt)
for path in (algebra_source, algebra_receipt, Path(ar["source_snapshot"]), Path(ar["log_path"])):
    rel = path.relative_to(algebra_repo)
    assert git_blob(algebra_repo, algebra_proof, rel) == path.read_bytes()
    assert git_blob(integration, algebra_integration, rel) == path.read_bytes()
assert ar["exit_code"] == ar["raw_exit_code"] == 0 and not ar["watchdog_reason"] and not ar["timed_out"]
assert digest(algebra_receipt) == "a748a6a7cc3066b69096e3ae963032beb2fa9f080fe195ee5bedce53426551c6"
assert digest(algebra_source) == ar["source_sha256"] == ar["source_sha256_after"] == digest(ar["source_snapshot"])
assert digest(ar["environment_snapshot"]) == ar["environment_sha256"] == ar["environment_sha256_after"]
assert algebra_obj == Path(ar["olean_path"]) and digest(algebra_obj) == ar["olean_sha256"]
assert digest(ar["log_path"]) == ar["log_sha256"]
bound_suppliers[algebra] = dict(source=str(algebra_source), source_sha256=digest(algebra_source),
    source_commit=algebra_integration, proof_commit=algebra_proof, object=str(algebra_obj),
    object_sha256=digest(algebra_obj), receipt=str(algebra_receipt), receipt_sha256=digest(algebra_receipt))

# Compare the whole frozen parent output, and separately the entire old signed-finger output.
raw_source = (root / "source" / (target + ".lean")).read_text()
parent_source = (lens_scope / "source/OriginalRelativeLensGeometryTarget.lean").read_text()
signed_source = (signed_scope / "source/NativeWhitneyCapFingerSignedDoublesTarget.lean").read_text()
start = "    OriginalImmersionWitness T hT w F g ∧"
geometry_inputs = "    IsOpen O → IsCompact (closure O) → closure O ⊆ interior complexLens →"
signed_start = "                  ∃ (aCap bCap : "
extra_start = "\n                  {q : ℂ × ℂ | q.1 ∈ interior complexLens"
end = "\nend Poincare4D."
def compact(code):
    return re.sub(r"\s+", "", code)

original_start = "  ∀ (T : LevelTree)"
original_witness = "OriginalImmersionWitness T hT w F g →"
def original_domain(code):
    return code[code.index(original_start):code.index(original_witness) + len(original_witness)]
assert original_domain(raw_source) == original_domain(parent_source)
assert raw_source[raw_source.index(geometry_inputs):raw_source.index(start)] == \
    parent_source[parent_source.index(geometry_inputs):parent_source.index(start)]
parent_output = parent_source[parent_source.index(start):parent_source.index(end)]
parent_output = parent_output.replace("(∃ U : Set ℂ", "∃ U : Set ℂ").replace(
    "EqOn (B 1) d (closure O₁)ᶜ) ∧", "EqOn (B 1) d (closure O₁)ᶜ ∧")
assert compact(parent_output) == compact(raw_source[raw_source.index(start):raw_source.index(signed_start)].strip().removesuffix("∧"))
raw_signed_output = raw_source[raw_source.index(signed_start):raw_source.index(extra_start)].strip().removesuffix("∧")
old_signed_output = signed_source[signed_source.index("    ∃ (a b :"):signed_source.index(end)]
rename = {"a": "aCap", "b": "bCap", "B": "BCap", "Rsrc": "RsrcCap", "r": "rCap",
          "hr": "hrCap", "H": "G", "β": "(B 1)", "Q": "(Q ∪ Qt)", "A": "AQt", "X": "(ieSet T v)"}
pattern = re.compile(r"(?<![\w.])(?:" + "|".join(rename) + r")(?!\w)")
assert compact(raw_signed_output) == compact(pattern.sub(lambda m: rename[m.group()], old_signed_output))
extra_output = raw_source[raw_source.index(extra_start):raw_source.index(end)]
expected_extra = r"""
  {q : ℂ × ℂ | q.1 ∈ interior complexLens ∧ q.2 ∈ K ∧ B 1 q.1 = G 1 q.2} =
    {q : ℂ × ℂ | q.1 ∈ interior complexLens ∧ q.2 ∈ K ∧ β q.1 = g q.2} \ {(p,y)} ∧
  (∀ t : ℝ, K ∩ (G t) ⁻¹' Qt = K ∩ g ⁻¹' Qt ∧
    ((G t) '' K) ∩ Qt = (g '' K) ∩ Qt) ∧
  (∀ (t : ℝ) (z : ℂ), g z ∈ Qt → (G t) =ᶠ[𝓝 z] g)
"""
assert compact(extra_output) == compact(expected_extra)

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
for earlier, later in ((target, literal), (target, helper), (literal, core),
                       (helper, core), (core, main), (literal, main), (main, audit)):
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
assert (supplier_count, exact, literals) == (13, 2, 1)
assert len(re.findall(r"^AUDIT ", gate_log, re.M)) == owned
assert len(re.findall(r"^SUPPLIED ", gate_log, re.M)) == exact
provider_rows = re.findall(r"^PROVIDER (\S+) (\S+)$", gate_log, re.M)
assert len(provider_rows) == supplier_count == len(set(provider_rows))
providers = [dict(module=m, name=n, object=str(first_object(m)), sha256=digest(first_object(m)))
             for m, n in provider_rows]
direct_reads = re.findall(r"^DIRECT (\S+)$", gate_log, re.M)
assert len(direct_reads) == 4 and len(set(direct_reads)) == 4
assert all(name in {row["name"] for row in providers} for name in direct_reads)
for row in providers:
    module, name = row["module"], row["name"]
    if module == helper:
        assert row["sha256"] == accepted[helper]["object_sha256"]
    else:
        assert Path(row["object"]) == first_object(module, parent_paths + appended)
        if module in bound_suppliers:
            assert row["sha256"] == bound_suppliers[module]["object_sha256"]
        else:
            old = inherited_providers[(module, name)]
            assert row["object"] == old["object"] and row["sha256"] == old["sha256"]

result = dict(
    status="AUTHOR_COMPILED_SOURCE_BOUND_STD3_ACTUAL_ORIGINAL_QT_PROTECTED_CAP_FINGER",
    author="root desktop Codex, with /root/native_pairs_gate complementary proof and /root/corner_germs Main/Audit",
    task=env["task_id"], at=datetime.now(timezone.utc).isoformat(),
    accepted=[accepted[name] for name in modules], accepted_mathematical_modules=5,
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
    entire_original_terminal_lens_geometry_tuple_retained=True,
    entire_original_signed_finger_output_specialized_to_Q_union_Qt=True,
    same_original_marked_torus_cap_source_image_and_germs_preserved_all_times=True,
    exact_selected_pair_deleted_relative_to_pre_detour_beta=True,
    original_ambient_orientation_sign_transport_proved=False,
    updated_original_immersion_witness_or_finite_repetition_proved=False,
    independent_core_source_semantic_review=dict(
        reviewer="/root/close_mixed_cell", status="PASS", scope="Frozen contract, Core and complementary helper",
        core_sha256="b48641d99dcb20175f13708e460fbe904009617f7d4819510b83678abf9338a5",
        initially_reviewed_core002_sha256="80db0cee8db832538f2027d1349a017089e4d3c9fd7fec347218412248584864",
        complementary_sha256="dc482baa65cc8b14b012e7653fe2ee050f634a72de2f6a0455b61e8fc1b39ecb",
        matches_accepted_bytes=(
            accepted[core]["source_sha256"] == "b48641d99dcb20175f13708e460fbe904009617f7d4819510b83678abf9338a5" and
            accepted[helper]["source_sha256"] == "dc482baa65cc8b14b012e7653fe2ee050f634a72de2f6a0455b61e8fc1b39ecb")),
    independent_recompile=False, original_theorem_complete=False,
)
output = root / "VERIFICATION.json"
output.write_text(json.dumps(result, indent=2) + "\n")
print("PASS", len(accepted), "modules; closure", closure, "VERIFICATION", digest(output))
