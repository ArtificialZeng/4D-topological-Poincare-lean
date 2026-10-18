#!/usr/bin/env python3
"""DS013 final author gate: exact frozen source, empty own target prefix, frozen
fresh_gate_02 bank only, all-owned std3/strict audit, actual loader and
source/main/native-family binding, before/after input hashes.

This is an author kernel gate, not peer acceptance or root integration.
"""
from pathlib import Path
from datetime import datetime, timezone
import hashlib
import json
import os
import re
import subprocess
import time
import traceback

HERE = Path(__file__).resolve().parent          # .../DS-013-end-center-control/dev/run002
SCOPE = HERE.parent.parent
SRC = SCOPE / "EndCenterControl.lean"
BANK = Path("/Users/zeng/Lean4D-worktrees/codex/research/git_codex/centered_fresh_reference_gate/fresh_gate_02")
BANK_OBJ = BANK / "objects"
BANK_PARENT = BANK.parent
LEAN = Path("/Users/zeng/.codex/.chatgpt-projects-g-p-6ad1415d97d4819196422fe58fd19182/toolchains/lean-4.35.0-darwin_aarch64/bin/lean")
LEAN = Path("/Users/zeng/.codex/.chatgpt-projects/g-p-6ad1415d97d4819196422fe58fd19182/toolchains/lean-4.35.0-darwin_aarch64/bin/lean")
OUT = HERE / "final"
OBJ = OUT / "objects"
LOGS = OUT / "logs"
MODULE = "EndCenterControl"
ALLOWED = {"propext", "Classical.choice", "Quot.sound"}


def sha_file(path):
    h = hashlib.sha256()
    with open(path, "rb") as f:
        for chunk in iter(lambda: f.read(1 << 20), b""):
            h.update(chunk)
    return h.hexdigest()


def save(name, value):
    (OUT / name).write_text(json.dumps(value, ensure_ascii=False, indent=2) + "\n")


def load_json(path):
    return json.loads(Path(path).read_text())


def lean_name_list(text):
    """Parse Lean's List Name rendering, e.g. '[propext, Classical.choice]'."""
    text = text.strip()
    assert text.startswith("[") and text.endswith("]"), text
    inner = text[1:-1].strip()
    return [] if not inner else [part.strip() for part in inner.split(",")]


def clean_env():
    env = {k: v for k, v in os.environ.items()
           if k in {"PATH", "HOME", "USER", "LOGNAME", "TMPDIR", "TMP", "TEMP", "LANG", "LC_ALL", "LC_CTYPE", "TZ"}}
    env["LEAN_PATH"] = str(OBJ) + os.pathsep + str(BANK_OBJ)
    return env


assert not OUT.exists(), "preserve every formal attempt; final prefix must start absent"
OUT.mkdir(parents=True)
OBJ.mkdir()
LOGS.mkdir()
assert sorted(OBJ.iterdir()) == [], "final target prefix must start genuinely empty"

controls = {}          # physical path -> before hash
bank_rows = {}         # loaded module -> compact source/main/family binding
run_started = datetime.now(timezone.utc).isoformat()


def pin(path, expected=None):
    path = Path(path)
    assert path.is_file(), ("missing input", str(path))
    actual = sha_file(path)
    if expected is not None:
        assert actual == expected, ("input hash drift", str(path), expected, actual)
    key = str(path.resolve(strict=True))
    if key in controls:
        assert controls[key] == actual, ("conflicting input pin", key)
    controls[key] = actual
    return actual


try:
    # ---------- frozen tool, source, prior run001 failure, and bank metadata ----------
    version = subprocess.check_output([str(LEAN), "--version"], env=clean_env(), text=True, timeout=60).strip()
    assert "version 4.35.0," in version and "eb6cafb7290e8bd5f2937522d8d804f58f02bafc" in version, version
    tool_sha = pin(LEAN)

    source_sha = pin(SRC)
    source_text = SRC.read_text()
    source_lines = len(source_text.splitlines())
    assert source_text.count("import ") >= 6
    imports = [line.split()[1] for line in source_text.splitlines() if line.startswith("import ")]
    assert imports and all(m.startswith("Mathlib.") for m in imports), imports
    assert not re.search(r"\b(sorry|admit|sorryAx|axiom|unsafe|partial|implemented_by)\b", source_text), \
        "forbidden proof shortcut token in source"
    assert "set_option linter" not in source_text, "do not disable linters"

    run001_src = SCOPE / "dev/run001/EndCenterControl.run001.lean"
    run001_log = SCOPE / "dev/compile.log"
    run001_src_sha = pin(run001_src, "adcfc241d59b1f69d1e41dc069ac8c493a67d046d543cbffc52656951256c90d")
    run001_log_sha = pin(run001_log, "0075970a5d1db2517c37b5d2a69372992898df9397977b8c6085964ee220cbcf")
    run001_text = run001_log.read_text()
    assert "EndCenterControl.lean:271:24: error:" in run001_text
    assert "maximum recursion depth has been reached" in run001_text

    bank_files = [
        BANK / "environment.json",
        BANK / "fresh-source-object-pairs.json",
        BANK / "inherited-source-object-pairs.json",
        BANK / "native-family-bindings.json",
        BANK / "hashes-before.json",
        BANK / "hashes-after.json",
        BANK / "verification.json",
        BANK_PARENT / "FINAL_FREEZE.json",
    ]
    for p in bank_files:
        pin(p)
    assert sha_file(BANK_PARENT / "FINAL_FREEZE.json") == \
        "f897ab2101b1f2c43da136985982d81af26d8596ae6184c2f66a2462097aa51b"
    envmeta = load_json(BANK / "environment.json")
    assert envmeta["tool"] == str(LEAN)
    assert envmeta["LEAN_PATH"] == str(BANK_OBJ)
    assert envmeta["version"] == version
    bankver = load_json(BANK / "verification.json")
    assert bankver["status"] == "INDEPENDENT_FRESH12_AFFECTED_CLOSURE_STRICT_TARGET_GATE_PASS"
    assert bankver["actual_loader"] == 6376 and bankver["native_families_files"] == 37157
    assert bankver["std3_strict_target_flags_all_private_generated"] is True
    assert sha_file(BANK / "hashes-before.json") == sha_file(BANK / "hashes-after.json")
    inherited = load_json(BANK / "inherited-source-object-pairs.json")
    fresh = load_json(BANK / "fresh-source-object-pairs.json")
    assert len(inherited) == 6364 and len(fresh) == 12

    # ---------- exact source freeze and one compile into the empty prefix ----------
    save("SOURCE_FREEZE.json", {
        "module": MODULE,
        "source": str(SRC),
        "source_sha256": source_sha,
        "source_lines": source_lines,
        "frozen_at": datetime.now(timezone.utc).isoformat(),
        "imports": imports,
        "target_prefix": str(OBJ),
        "target_prefix_initially_empty": True,
        "author_gate_not_peer_acceptance": True,
    })
    compile_cmd = [
        str(LEAN), "-DautoImplicit=false", "-DmaxHeartbeats=8000000",
        "--root=" + str(SCOPE), str(SRC),
        "-o", str(OBJ / (MODULE + ".olean")),
        "-i", str(OBJ / (MODULE + ".ilean")),
    ]
    start = time.monotonic()
    compile_proc = subprocess.run(compile_cmd, cwd=SCOPE, env=clean_env(),
                                  text=True, capture_output=True, timeout=900)
    compile_log = compile_proc.stdout + compile_proc.stderr
    (LOGS / "compile.log").write_text(compile_log)
    compile_row = {
        "command": compile_cmd,
        "cwd": str(SCOPE),
        "exit_code": compile_proc.returncode,
        "seconds": round(time.monotonic() - start, 3),
        "log": "logs/compile.log",
        "log_sha256": sha_file(LOGS / "compile.log"),
        "source_sha256": source_sha,
    }
    assert compile_proc.returncode == 0, compile_log[-16000:]
    assert not re.search(r"\berror:", compile_log), compile_log[-16000:]
    assert "sorryAx" not in compile_log and "declaration uses 'sorry'" not in compile_log
    warnings = re.findall(r"(?m)^.*?:\d+:\d+: warning:.*$", compile_log)
    assert len(warnings) == 3, warnings
    assert "Variable name `hR` is not explicitly referenced." in warnings[0], warnings
    assert all("`simp` already closes the goal" in w for w in warnings[1:]), warnings
    warning_census = {
        "count": len(warnings),
        "headers": warnings,
        "types": {"unusedVariables": 1, "unnecessarySimpa": 2},
        "raw_log": "logs/compile.log",
        "raw_log_sha256": compile_row["log_sha256"],
        "no_linter_disabled": True,
        "classification": "existing non-proof linter warnings preserved; not errors and not disabled",
    }
    save("source-warning-census.json", warning_census)
    assert sha_file(SRC) == source_sha, "source changed during compile"

    # ---------- target source / main / native companions ----------
    target_family = sorted(p for p in OBJ.iterdir() if p.is_file())
    assert any(p.name == MODULE + ".olean" for p in target_family)
    target_rows = [{"path": str(p), "suffix": p.suffix, "sha256": sha_file(p)} for p in target_family]
    family_lines = sorted(f"{r['path']}\t{r['sha256']}" for r in target_rows)
    target_family_agg = hashlib.sha256(("\n".join(family_lines) + "\n").encode()).hexdigest()
    save("target-source-main-native.json", {
        "module": MODULE,
        "source": {"path": str(SRC), "sha256": source_sha, "lines": source_lines},
        "main": {"path": str(OBJ / (MODULE + ".olean")), "sha256": sha_file(OBJ / (MODULE + ".olean"))},
        "native_companions": target_rows,
        "family_count": len(target_rows),
        "family_aggregate_sha256": target_family_agg,
        "target_prefix_initially_empty": True,
        "no_development_target_fallback": True,
    })

    # ---------- actual loader discovery (same imports as the all-owned reader) ----------
    loader_input = "import EndCenterControl\nimport Lean\n" + """open Lean Elab Command in
run_cmd do
 for m in (← getEnv).header.moduleNames do
  liftIO <| IO.println s!"LOAD\\t{m}\\t{← findOLean m}"
"""
    (OUT / "loader.input").write_text(loader_input)
    start = time.monotonic()
    loader_proc = subprocess.run([str(LEAN), "--stdin"], input=loader_input, cwd=SCOPE,
                                 env=clean_env(), text=True, capture_output=True, timeout=300)
    loader_log = loader_proc.stdout + loader_proc.stderr
    (LOGS / "loader-discovery.log").write_text(loader_log)
    loader_row = {
        "command": [str(LEAN), "--stdin"],
        "cwd": str(SCOPE),
        "exit_code": loader_proc.returncode,
        "seconds": round(time.monotonic() - start, 3),
        "log": "logs/loader-discovery.log",
        "log_sha256": sha_file(LOGS / "loader-discovery.log"),
        "input": "loader.input",
    }
    assert loader_proc.returncode == 0, loader_log[-16000:]
    loaded = {}
    for line in loader_log.splitlines():
        if line.startswith("LOAD\t"):
            _, m, p = line.split("\t")
            assert m not in loaded
            loaded[m] = p
    assert MODULE in loaded and len(loaded) > 1

    # ---------- bind every loaded bank module to the frozen source/main/native family ----------
    bank_loaded = 0
    family_files = 0
    for module, loader_path in loaded.items():
        if module == MODULE:
            assert Path(loader_path) == OBJ / (MODULE + ".olean"), (loader_path, str(OBJ))
            continue
        assert module in inherited, ("module absent from frozen bank ledger", module)
        row = inherited[module]
        selected = Path(row["selected_object"])
        physical = Path(row["physical_object"])
        assert Path(loader_path) == selected, ("unexpected loader path", module, loader_path, str(selected))
        assert selected.resolve(strict=True) == physical.resolve(strict=True), ("bank symlink drift", module)
        src = Path(row["source"])
        pin(src, row["source_sha256"])
        main_sha = pin(selected, row["object_sha256"])
        fam = row.get("family", [])
        assert fam and isinstance(fam, list)
        fam_lines = []
        for f in fam:
            sel = Path(f["selected"])
            phys = Path(f["physical"])
            assert sel.resolve(strict=True) == phys.resolve(strict=True), ("native family drift", module, str(sel))
            h = pin(sel, f["sha256"])
            fam_lines.append(f"{f['selected']}\t{h}")
            family_files += 1
        fam_agg = hashlib.sha256(("\n".join(sorted(fam_lines)) + "\n").encode()).hexdigest()
        bank_rows[module] = {
            "source": row["source"],
            "source_sha256": row["source_sha256"],
            "main": str(selected),
            "main_sha256": main_sha,
            "family_count": len(fam),
            "family_aggregate_sha256": fam_agg,
            "suffixes": sorted({Path(f["selected"]).suffix for f in fam}),
            "role": row.get("role", "READ_ONLY_FROZEN_CENTERED_BANK"),
        }
        bank_loaded += 1
    assert bank_loaded == len(loaded) - 1
    save("bank-source-main-native.json", {
        "count": bank_loaded,
        "native_family_files": family_files,
        "all_loaded_modules_from_frozen_bank": True,
        "ledger": str(BANK / "inherited-source-object-pairs.json"),
        "modules": bank_rows,
    })
    save("actual-loader.json", loaded)

    # ---------- all-owned strict/std3 audit, including stored/indexed coverage ----------
    check_names = [
        "DSEndCenterControl.isCompact_complement_image_ball",
        "DSEndCenterControl.finite_bad_centers",
        "DSEndCenterControl.exists_lift_coordinates",
        "DSEndCenterControl.calibration_two_centers",
        "DSEndCenterControl.calibration_empty_index",
    ]
    reader = f"""import {MODULE}
import Lean
set_option maxRecDepth 10000
open Lean Elab Command in
run_cmd do
 let env := (← getEnv).setExporting false
 let targets : Array Name := #[`{MODULE}]
 let allowed : Array Name := #[`propext, `Classical.choice, `Quot.sound]
 for m in targets do
  unless env.header.moduleNames.contains m do throwError "Missing owned module {{m}}"
 for m in env.header.moduleNames do
  liftIO <| IO.println s!"LOAD\\t{{m}}\\t{{← findOLean m}}"
 let mut stored : Array Name := #[]
 let mut indexed : Array Name := #[]
 for idx in [:env.header.moduleNames.size] do
  if env.header.moduleNames[idx]! == `{MODULE} then
   for ci in env.header.moduleData[idx]!.constants do
    let n := ci.name
    stored := stored.push n
    if ci.isAxiom || ci.isUnsafe || ci.isPartial || (Lean.Compiler.getImplementedBy? env n).isSome then
     throwError "Rejected safety {{n}}"
    let axs ← collectAxioms n
    unless axs.all allowed.contains do throwError "Rejected axioms {{n}}: {{axs}}"
    liftIO <| IO.println s!"DECL\\t{{n}}\\t{{n.isInternalDetail}}\\t{{isPrivateName n}}\\t{{axs.toList}}"
 for (n, _) in env.constants.toList do
  if let some i := env.getModuleIdxFor? n then
   if env.header.moduleNames[i.toNat]! == `{MODULE} then
    indexed := indexed.push n
 unless stored.size == indexed.size && stored.all indexed.contains do
  throwError "Native declaration coverage mismatch"
 liftIO <| IO.println s!"COVERAGE\\t{{stored.size}}\\t{{indexed.size}}"
""" + "".join(f"#check {n}\n" for n in check_names) + \
        "".join(f"#print axioms {n}\n" for n in check_names)
    (OUT / "AllOwned.input").write_text(reader)
    start = time.monotonic()
    audit_proc = subprocess.run([str(LEAN), "--stdin"], input=reader, cwd=SCOPE,
                                env=clean_env(), text=True, capture_output=True, timeout=600)
    audit_log = audit_proc.stdout + audit_proc.stderr
    (LOGS / "all-owned.log").write_text(audit_log)
    audit_row = {
        "command": [str(LEAN), "--stdin"],
        "cwd": str(SCOPE),
        "exit_code": audit_proc.returncode,
        "seconds": round(time.monotonic() - start, 3),
        "log": "logs/all-owned.log",
        "log_sha256": sha_file(LOGS / "all-owned.log"),
        "input": "AllOwned.input",
        "input_sha256": sha_file(OUT / "AllOwned.input"),
    }
    assert audit_proc.returncode == 0, audit_log[-16000:]
    assert "sorryAx" not in audit_log and "declaration uses 'sorry'" not in audit_log

    actual = {}
    decls = []
    coverage = None
    for line in audit_log.splitlines():
        if line.startswith("LOAD\t"):
            _, m, p = line.split("\t")
            assert m not in actual
            actual[m] = p
        elif line.startswith("DECL\t"):
            _, n, internal, private, axs = line.split("\t")
            decls.append({"name": n, "internal": internal == "true",
                          "private": private == "true", "axioms": axs})
        elif line.startswith("COVERAGE\t"):
            _, s, i = line.split("\t")
            coverage = {"stored": int(s), "indexed": int(i)}
    assert actual == loaded, ("loader changed between discovery and audit", set(actual) ^ set(loaded))
    assert actual[MODULE] == str(OBJ / (MODULE + ".olean"))
    assert coverage == {"stored": len(decls), "indexed": len(decls)}, coverage
    assert len(decls) == len({d["name"] for d in decls})
    for d in decls:
        assert set(lean_name_list(d["axioms"])) <= ALLOWED, d
    save("all-owned.json", decls)
    save("coverage.json", coverage)

    # signature checks against the contract's literal outputs
    def block(name):
        m = re.search(r"(?m)^" + re.escape(name) + r".*?(?=^DSEndCenterControl\.|\Z)", audit_log, re.S)
        assert m, ("missing #check block", name)
        return m.group(0)

    sig_checks = {
        "isCompact_complement_image_ball":
            "IsCompact {x | ↑x ∉ u '' Metric.ball 0 r}" in block("DSEndCenterControl.isCompact_complement_image_ball"),
        "finite_bad_centers_arbitrary_index":
            "{ι : Type u_2}" in block("DSEndCenterControl.finite_bad_centers") and
            "{i | ↑(f i) ∉ u '' Metric.ball 0 r}.Finite" in block("DSEndCenterControl.finite_bad_centers"),
        "exists_lift_coordinates":
            all(s in block("DSEndCenterControl.exists_lift_coordinates") for s in [
                "{ι : Type u_2}", "Function.Injective f", "LocallyFinite fun i => {f i}",
                "DSEndCenterControl.punctureMap u hu (q i) = f i", "Function.Injective q",
                "LocallyFinite fun i => {q i}", "‖↑(q i)‖ < R",
                "∀ (ε : ℝ), 0 < ε → {i | ε ≤ ‖↑(q i)‖}.Finite"]),
        "two_center_fixture":
            all(s in block("DSEndCenterControl.calibration_two_centers") for s in [
                "1 ∈ {i | ↑(f i) ∉ u '' Metric.ball 0 1}",
                "(∀ (i : Fin 2), ↑(f i) ∈ u '' Metric.ball 0 3)",
                "(1 / 2) • DSEndCenterControl.e0", "2 • DSEndCenterControl.e0"]),
        "empty_index_boundary":
            all(s in block("DSEndCenterControl.calibration_empty_index") for s in [
                "∀ (i : Empty)", "{i | ↑(f i) ∉ u '' Metric.ball 0 1}.Finite",
                "∀ (ε : ℝ), 0 < ε → {i | ε ≤ ‖↑(q i)‖}.Finite"]),
        "no_properness_newman_or_supplied_q_in_terminals":
            not re.search(r"ProperSpace|Newman|Proper|IsProper", "".join(
                block(n) for n in ["DSEndCenterControl.finite_bad_centers",
                                   "DSEndCenterControl.exists_lift_coordinates"])),
    }
    assert all(sig_checks.values()), sig_checks
    save("signature-checks.json", {
        "checks": sig_checks,
        "raw_checks": [block(n) for n in check_names],
        "all_literal_contract_outputs_present": True,
    })

    # ---------- prior-only checks and before/after input hash ledger ----------
    # The target object necessarily lives under this /deepseek-4 worktree; check
    # fallback only for the bank modules, since actual[MODULE] is pinned above.
    bank_paths = [p for m, p in actual.items() if m != MODULE]
    assert not any("development" in p or "/deepseek" in p for p in bank_paths), "live/development loader fallback"
    assert all(Path(p).is_file() for p in actual.values())
    run001_record = {
        "source_snapshot": str(run001_src),
        "source_sha256": run001_src_sha,
        "compile_log": str(run001_log),
        "compile_log_sha256": run001_log_sha,
        "error_line": 271,
        "error": "Tactic `simp` failed with a nested error: maximum recursion depth has been reached",
        "preserved_not_overwritten": True,
        "current_source_resolution": "narrow fin_cases j case proof at the same Fin2 equality; no expansion of earlier hypotheses",
    }
    save("run001-failure-preserved.json", run001_record)

    input_before = dict(controls)
    after = {}
    for p in sorted(input_before):
        after[p] = sha_file(p)
    assert after == input_before, ("input drift during audit", [p for p in input_before if after[p] != input_before[p]])
    with (OUT / "controls-before-after.tsv").open("w") as f:
        for p in sorted(input_before):
            f.write(f"{p}\t{input_before[p]}\t{after[p]}\n")
    assert sha_file(SRC) == source_sha
    assert sha_file(LEAN) == tool_sha

    # ---------- verification record (author gate, not peer acceptance) ----------
    verification = {
        "status": "AUTHOR_KERNEL_PASS_PENDING_PEER",
        "task": "DS013-END-CENTER-CONTROL",
        "proof_engineer": "DeepSeek proof engineer <deepseek@local.invalid>",
        "started_utc": run_started,
        "finished_utc": datetime.now(timezone.utc).isoformat(),
        "worktree": str(SCOPE),
        "branch": subprocess.check_output(["git", "branch", "--show-current"], cwd=SCOPE, text=True).strip(),
        "source": {"path": str(SRC), "sha256": source_sha, "lines": source_lines},
        "source_unchanged_through_gate": sha_file(SRC) == source_sha,
        "imports_only_frozen_mathlib": imports,
        "no_forbidden_source_token": True,
        "no_linter_disabled": True,
        "tool": {"path": str(LEAN), "sha256": tool_sha, "version": version},
        "target_prefix": {"path": str(OBJ), "initially_empty": True, "initial_entries": []},
        "compile": compile_row,
        "source_exit_code": compile_proc.returncode,
        "source_error_count": 0,
        "source_warning_count": len(warnings),
        "warnings_preserved": warnings,
        "source_warning_census": "source-warning-census.json",
        "actual_loader": len(loaded),
        "actual_loader_file": "actual-loader.json",
        "target_loaded_object": actual[MODULE],
        "bank_loaded_modules": bank_loaded,
        "bank_native_family_files_checked": family_files,
        "bank_source_main_family_binding": "bank-source-main-native.json",
        "only_frozen_fresh_gate_02_bank_behind_target": True,
        "loaded_paths_outside_target_or_bank": [],
        "all_owned_count": len(decls),
        "private_count": sum(d["private"] for d in decls),
        "internal_including_private_count": sum(d["internal"] for d in decls),
        "stored_indexed_declaration_sets_equal": coverage["stored"] == coverage["indexed"],
        "strict_safety": True,
        "standard_three_transitive_axioms_only": True,
        "allowed_axioms": sorted(ALLOWED),
        "all_owned_file": "all-owned.json",
        "signature_checks": sig_checks,
        "two_center_fixture_present": True,
        "empty_index_boundary_present": True,
        "original_u_f_puncture_preserved": True,
        "arbitrary_index_preserved": True,
        "finite_bad_statement_present": True,
        "coordinate_terminal_with_actual_LF_and_superlevels_present": True,
        "no_supplied_q_properness_or_newman_premise": True,
        "prior_run001_failure_preserved": run001_record,
        "controlled_inputs_before_after": {
            "count": len(input_before),
            "equal": after == input_before,
            "ledger": "controls-before-after.tsv",
            "ledger_sha256": sha_file(OUT / "controls-before-after.tsv"),
        },
        "bank_ledger_sha256": {
            "environment.json": sha_file(BANK / "environment.json"),
            "fresh-source-object-pairs.json": sha_file(BANK / "fresh-source-object-pairs.json"),
            "inherited-source-object-pairs.json": sha_file(BANK / "inherited-source-object-pairs.json"),
            "native-family-bindings.json": sha_file(BANK / "native-family-bindings.json"),
            "hashes-before.json": sha_file(BANK / "hashes-before.json"),
            "hashes-after.json": sha_file(BANK / "hashes-after.json"),
            "verification.json": sha_file(BANK / "verification.json"),
            "parent-FINAL_FREEZE.json": sha_file(BANK_PARENT / "FINAL_FREEZE.json"),
        },
        "author_gate_not_peer_acceptance": True,
        "peer_review_complete": False,
        "root_integration_complete": False,
        "full_poincare_claim": False,
        "global_tube_or_S2_claim": False,
    }
    save("verification.json", verification)
    print(json.dumps({
        "status": verification["status"],
        "source_sha256": source_sha,
        "source_lines": source_lines,
        "target_object_sha256": sha_file(OBJ / (MODULE + ".olean")),
        "actual_loader": len(loaded),
        "bank_loaded_modules": bank_loaded,
        "all_owned": len(decls),
        "source_warning_count": len(warnings),
        "controls": len(input_before),
        "evidence": str(OUT),
    }, indent=2))

except BaseException as exc:
    save("failure.json", {
        "status": "FAILED_ATTEMPT_PRESERVED",
        "exception": repr(exc),
        "traceback": traceback.format_exc(),
        "started_utc": run_started,
        "source_sha256": source_sha if "source_sha" in globals() else None,
        "preserved": True,
    })
    raise
