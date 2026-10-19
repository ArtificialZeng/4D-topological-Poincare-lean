#!/usr/bin/env python3
"""DS-015 prospective provenance-lock gate (formal_04).

The frozen complete source is unchanged.  This one empty-prefix rerun exists only to
close the missing contract requirement that the *complete actually selected inherited
source/main/native family* be pinned before the compile and re-hashed after it:

  * the 5594 inherited source/object/native-family pairs come from the exact accepted
    PureEndCorridor peer ledger `pure_end_corridor_peer/formal_02/
    inherited-source-object-pairs.json`;
  * the accepted fresh `PureEndCorridor` pair comes from the same peer gate;
  * the one additional actually loaded module
    `Mathlib.Topology.EMetricSpace.Paracompact` is not in the PureEndCorridor closure,
    so its exact accepted source/object/native-family pair is taken from the frozen
    `centered_fresh_reference_gate/fresh_gate_02/inherited-source-object-pairs.json`
    bank that the accepted PureEndCorridor peer gate itself pins;
  * `DS003CorridorsReview` is already an exact entry in the PureEndCorridor ledger
    (source SHA-256 2ae3af06..., object SHA-256 144b2772...), matching the accepted
    DS-003 source and the accepted old-prefix object.

Everything is hashed before the compile and again after it; the actual loader and every
new owned declaration are also checked.  This is an AUTHOR provenance gate, not
independent acceptance.  It does not re-derive or change the theorem, does not replace
`evidence/verification.json`, and does not touch formal_01/formal_02/formal_03.

Usage:
  python3 verify_provenance_lock.py --preflight   # read-only coverage validation
  python3 verify_provenance_lock.py               # exactly one formal_04 run
"""
import datetime
import hashlib
import json
import os
import re
import subprocess
import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parent
REPO = ROOT.parents[2]
TOOL = Path("/Users/zeng/.codex/.chatgpt-projects/g-p-6ad1415d97d4819196422fe58fd19182/"
            "toolchains/lean-4.35.0-darwin_aarch64/bin/lean")
ACCEPTED_NEW = Path("/Users/zeng/Lean4D-worktrees/codex/research/git_codex/"
                    "pure_end_corridor_peer/formal_02/objects")
ACCEPTED_OLD = Path("/Users/zeng/Lean4D-worktrees/codex/research/git_codex/"
                    "pure_end_corridor_peer/formal_01/old_objects")
PEER = Path("/Users/zeng/Lean4D-worktrees/codex/research/git_codex/pure_end_corridor_peer")
PEER_F = PEER / "formal_02"
CENTERED = Path("/Users/zeng/Lean4D-worktrees/codex/research/git_codex/"
                "centered_fresh_reference_gate/fresh_gate_02")
DS003_PEER = Path("/Users/zeng/Lean4D-worktrees/codex/research/git_codex/deepseek_ds003_peer")
CX_MILESTONE = Path("/Users/zeng/Lean4D-worktrees/integration/coord/milestones/"
                    "CX-PURE-END-CORRIDOR-INTEGRATION")
DS003_MILESTONE = Path("/Users/zeng/Lean4D-worktrees/integration/coord/milestones/"
                       "DS-003-DISJOINT-CORRIDORS")
SOURCE = ROOT / "sources/GenericPuncturedRayFamily.lean"
MODULE = "GenericPuncturedRayFamily"
EXPECTED_SOURCE = "3180feed35c5ea59f544bf982fc74293fcdd502fc004890ad8d8466432c90ec6"
EXPECTED_OBJECT = "cf6f21cb91486179578941095c6413d8ae315297b36fbdd84235681727bf5fef"
EXPECTED_PRIOR_RECEIPT = "8a99b66a338a948503c88544c596125da74d9950e4ca9db69225d249eda20155"
EXPECTED_FORMAL01 = "43f2b38fc54e2f2d66f31885d7835bacefe5b35bb31d4f76cb03574c874e3433"
EXPECTED_TOOL = "d1d9c26a539f54fe839d2aa7760bf1ac1dd76a30b26e2c9684bebf2900038fcf"
ALLOWED = ["propext", "Classical.choice", "Quot.sound"]
SUFFIXES = [".olean", ".olean.private", ".olean.server", ".ir", ".ir.sig", ".ilean"]
NAMED_OBJECTS = {
    "PureEndCorridor": "46db24116d4964f7f7697938a41665b77ed6438165f8b19541e814b9a1259c6d",
    "DS003CorridorsReview": "144b27729359f3198838284b8191cc46bfed433f5ba41295406d65c79cac8e13",
    "AnchoredTubeGeometry": "550fad14d5f20f356677d94227c7c2af7169357994d529fd38a8ffbea591ea55",
    "PunctureRaySeedPrimitive": "0f5d0d261a1c94d3d0f08a8d079aa8ec70173eb7df5a17d6579626d0c43b9b74",
    "CuspInOpenRay": "f0ed2bc102dc71beaafbf79eafd140952e79a02be5dedab192b9fc14b200d9e8",
}


def sha(path):
    h = hashlib.sha256()
    with open(path, "rb") as f:
        for chunk in iter(lambda: f.read(1 << 20), b""):
            h.update(chunk)
    return h.hexdigest()


def load(path):
    return json.loads(Path(path).read_text())


def family_items(rec):
    """Normalise both accepted ledger family shapes to physical path/hash pairs."""
    f = rec.get("family")
    if isinstance(f, dict):
        return [{"physical": str(k), "sha256": v} for k, v in f.items()]
    if isinstance(f, list):
        return [{"physical": str(x["physical"]), "sha256": x["sha256"]} for x in f]
    return []


def build_selection():
    pe_inherited = load(PEER_F / "inherited-source-object-pairs.json")
    pe_fresh = load(PEER_F / "fresh-source-object-pairs.json")["PureEndCorridor"]
    centered = load(CENTERED / "inherited-source-object-pairs.json")[
        "Mathlib.Topology.EMetricSpace.Paracompact"]
    prior_loader = load(ROOT / "evidence/actual-loader.json")
    prior = {r["module"]: r for r in prior_loader}
    selected = dict(pe_inherited)
    selected["PureEndCorridor"] = pe_fresh
    selected["Mathlib.Topology.EMetricSpace.Paracompact"] = centered
    assert len(pe_inherited) == 5594, len(pe_inherited)
    assert len(selected) == 5596, len(selected)
    assert set(selected) | {MODULE} == set(prior), (
        sorted((set(selected) | {MODULE}) - set(prior))[:10],
        sorted(set(prior) - (set(selected) | {MODULE}))[:10])
    assert MODULE in prior and MODULE not in selected
    return selected, prior, pe_inherited, pe_fresh, centered


def lock_pairs(selected, prior):
    """Resolve and hash every inherited source, object and native companion."""
    locked = {}
    family_paths = {}
    sources = {}
    for n, rec in selected.items():
        src = Path(rec["source"]).resolve(strict=True)
        phys = Path(rec["physical_object"]).resolve(strict=True)
        assert sha(src) == rec["source_sha256"], ("source drift", n, src)
        assert sha(phys) == rec["object_sha256"], ("object drift", n, phys)
        if "selected_object" in rec:
            sel = Path(rec["selected_object"]).resolve(strict=True)
            assert sel == phys, ("selected/physical mismatch", n, sel, phys)
        fam = family_items(rec)
        # The object itself is always part of the native family, even when the
        # accepted ledger lists only companions.
        if not any(Path(x["physical"]).resolve() == phys for x in fam):
            fam.append({"physical": str(phys), "sha256": rec["object_sha256"]})
        clean = []
        for x in fam:
            p = Path(x["physical"]).resolve(strict=True)
            assert sha(p) == x["sha256"], ("family drift", n, p)
            clean.append({"physical": str(p), "sha256": x["sha256"]})
            family_paths[str(p)] = x["sha256"]
        sources[str(src)] = rec["source_sha256"]
        actual = Path(prior[n]["path"]).resolve(strict=True)
        assert actual == phys, ("actual loader alias mismatch", n, actual, phys)
        locked[n] = {
            "source": str(src),
            "source_sha256": rec["source_sha256"],
            "selected_object": str(Path(rec.get("selected_object", phys)).resolve()),
            "physical_object": str(phys),
            "object_sha256": rec["object_sha256"],
            "family": clean,
            "provider": rec.get("provider", str(CENTERED if n == "Mathlib.Topology.EMetricSpace.Paracompact" else PEER_F)),
            "role": rec.get("role", rec.get("inherited_role", "PRIOR_ACCEPTED_FROZEN_PAIR")),
        }
    # Named-input object and the exact DS-003 source pair must match the accepted
    # evidence/verification.json.
    for n, h in NAMED_OBJECTS.items():
        assert locked[n]["object_sha256"] == h, (n, locked[n]["object_sha256"], h)
    ds003_source = "2ae3af06aaee1cd1a03894a290d511e018292db6223f1fde785b93d5dca0aeda"
    assert locked["DS003CorridorsReview"]["source_sha256"] == ds003_source
    ds003_peer_ver = load(DS003_PEER / "evidence/verification.json")
    assert ds003_peer_ver["source_sha256"] == ds003_source
    assert ds003_peer_ver["objects"]["DisjointCorridors"]["sha256"] == (
        "1e84a96dbb57420ceb593b26c0963f9e02f55461adf0780755fbd768017d71d3")
    pe_ver = load(PEER_F / "verification.json")
    assert pe_ver["source_sha256"] == "b6bd84f670bc55a20d95c6f40f1a538177b73fa02c3106d6391e6c02b2dc15c6"
    assert pe_ver["target_object_sha256"] == NAMED_OBJECTS["PureEndCorridor"]
    assert pe_ver["actual_loader"] == 5595
    return locked, family_paths, sources


def pin(controls, path, expected=None):
    p = Path(path).resolve(strict=True)
    h = sha(p)
    if expected is not None:
        assert h == expected, ("pin mismatch", str(p), expected, h)
    if str(p) in controls:
        assert controls[str(p)] == h, ("duplicate path drift", str(p))
    controls[str(p)] = h
    return h


def accepted_control_paths():
    """Files that anchor the accepted ledgers and prior author evidence."""
    return [
        PEER / "AUTHOR_FROZEN_BINDINGS.json",
        PEER / "FINAL_REVIEW_FREEZE.json",
        PEER / "SOURCE_FREEZE.json",
        PEER_F / "verification.json",
        PEER_F / "actual-loader.json",
        PEER_F / "inherited-source-object-pairs.json",
        PEER_F / "fresh-source-object-pairs.json",
        PEER_F / "native-family-bindings.json",
        PEER_F / "hashes-before.json",
        PEER_F / "hashes-after.json",
        CENTERED / "inherited-source-object-pairs.json",
        DS003_PEER / "verification.json",
        DS003_PEER / "evidence/verification.json",
        DS003_PEER / "evidence/hashes-before.json",
        DS003_PEER / "evidence/hashes-after.json",
        CX_MILESTONE / "L1_ACCEPTED.json",
        DS003_MILESTONE / "L1_ACCEPTED.json",
        ROOT / "evidence/verification.json",
        ROOT / "evidence/actual-loader.json",
        ROOT / "evidence/axioms.txt",
        ROOT / "evidence/signatures.txt",
        ROOT / "evidence/AllOwned.lean",
        TOOL,
        SOURCE,
        Path(__file__),
    ]


def preflight():
    assert not (ROOT / "formal_04").exists(), "formal_04 already exists; refusing a second run"
    assert sha(SOURCE) == EXPECTED_SOURCE
    assert sha(ROOT / "evidence/verification.json") == EXPECTED_PRIOR_RECEIPT
    for name in ["formal_01", "formal_02", "formal_03"]:
        obj = ROOT / name / "objects" / (MODULE + ".olean")
        expected = EXPECTED_FORMAL01 if name == "formal_01" else EXPECTED_OBJECT
        assert sha(obj) == expected, (name, sha(obj))
    selected, prior, pe_inherited, pe_fresh, centered = build_selection()
    locked, family_paths, sources = lock_pairs(selected, prior)
    controls = {}
    for p in accepted_control_paths():
        pin(controls, p)
    for n, rec in locked.items():
        pin(controls, rec["source"], rec["source_sha256"])
        for f in rec["family"]:
            pin(controls, f["physical"], f["sha256"])
    print(json.dumps({
        "preflight": "PASS",
        "source_sha256": sha(SOURCE),
        "prior_receipt_sha256": sha(ROOT / "evidence/verification.json"),
        "formal01_object_sha256": sha(ROOT / "formal_01/objects" / (MODULE + ".olean")),
        "formal02_object_sha256": sha(ROOT / "formal_02/objects" / (MODULE + ".olean")),
        "formal03_object_sha256": sha(ROOT / "formal_03/objects" / (MODULE + ".olean")),
        "loaded_modules": len(prior),
        "inherited_pairs": len(locked),
        "pure_end_inherited_pairs": len(pe_inherited),
        "pure_end_fresh_pairs": 1,
        "centered_paracompact_pairs": 1,
        "ds003_review_pair": "DS003CorridorsReview (source 2ae3af06..., object 144b2772...)",
        "native_family_files": len(family_paths),
        "source_files": len(sources),
        "controlled_paths": len(controls),
        "target_prefix_absent": True,
    }, indent=2))


def run():
    assert not (ROOT / "formal_04").exists(), "formal_04 already exists; refusing a second run"
    src_freeze = sha(SOURCE)
    assert src_freeze == EXPECTED_SOURCE, src_freeze
    prior_receipt = sha(ROOT / "evidence/verification.json")
    assert prior_receipt == EXPECTED_PRIOR_RECEIPT, prior_receipt
    preserved = {}
    for name in ["formal_01", "formal_02", "formal_03"]:
        obj = ROOT / name / "objects" / (MODULE + ".olean")
        expected = EXPECTED_FORMAL01 if name == "formal_01" else EXPECTED_OBJECT
        preserved[name] = {"path": str(obj.relative_to(ROOT)), "sha256": sha(obj)}
        assert preserved[name]["sha256"] == expected, (name, preserved[name]["sha256"])

    selected, prior, pe_inherited, pe_fresh, centered = build_selection()
    locked, family_paths, sources = lock_pairs(selected, prior)

    E = ROOT / "formal_04"
    O = E / "objects"
    L = E / "logs"
    O.mkdir(parents=True)
    L.mkdir()
    target = O / (MODULE + ".olean")
    assert not target.exists()

    controls = {}
    for p in accepted_control_paths():
        pin(controls, p)
    for n, rec in locked.items():
        pin(controls, rec["source"], rec["source_sha256"])
        for f in rec["family"]:
            pin(controls, f["physical"], f["sha256"])
    assert pin(controls, SOURCE, EXPECTED_SOURCE)
    assert pin(controls, TOOL, EXPECTED_TOOL)
    before = dict(sorted(controls.items()))
    (E / "hashes-before.json").write_text(json.dumps(before, indent=2) + "\n")

    env = {k: v for k, v in os.environ.items()
           if k in {"PATH", "HOME", "USER", "LOGNAME", "TMPDIR", "TMP", "TEMP",
                    "LANG", "LC_ALL", "LC_CTYPE", "TZ"}}
    env["PYTHONDONTWRITEBYTECODE"] = "1"
    lean_path = os.pathsep.join([str(O), str(ACCEPTED_NEW), str(ACCEPTED_OLD)])
    env["LEAN_PATH"] = lean_path
    version = subprocess.check_output([str(TOOL), "--version"], text=True, env=env).strip()
    assert "version 4.35.0," in version, version

    runs = []
    compile_cmd = [str(TOOL), "-DautoImplicit=false", "-DmaxHeartbeats=8000000",
                   "--root=" + str(SOURCE.parent), str(SOURCE), "-o", str(target)]
    pr = subprocess.run(compile_cmd, cwd=SOURCE.parent, env=env, text=True,
                        capture_output=True, timeout=1200)
    compile_log = L / "fresh-complete-source.log"
    compile_log.write_text(pr.stdout + pr.stderr)
    assert sha(SOURCE) == src_freeze, "source changed during compile"
    assert pr.returncode == 0, (pr.returncode, (pr.stdout + pr.stderr)[-8000:])
    assert not re.search(r"\bwarning:|\berror:|sorryAx|declaration uses 'sorry'",
                         pr.stdout + pr.stderr), (pr.stdout + pr.stderr)[-8000:]
    assert sha(target) == EXPECTED_OBJECT, sha(target)
    runs.append({
        "label": "fresh-complete-source-formal04-provenance-lock",
        "argv": compile_cmd,
        "cwd": str(SOURCE.parent),
        "exit_code": pr.returncode,
        "source_sha256": sha(SOURCE),
        "object_sha256": sha(target),
        "log_sha256": sha(compile_log),
        "output_bytes": len((pr.stdout + pr.stderr).encode()),
        "warnings": 0,
    })

    audit = f"""import {MODULE}
import Lean
open Lean Elab Command in
run_cmd do
 let env := (← getEnv).setExporting false
 let allowed : Array Name := #[`propext, `Classical.choice, `Quot.sound]
 for m in env.header.moduleNames do
  liftIO <| IO.println s!"LOAD\\t{{m}}\\t{{← findOLean m}}"
 for (n,ci) in env.constants.toList do
  if let some i := env.getModuleIdxFor? n then
   let owner := env.header.moduleNames[i.toNat]!
   if owner == `{MODULE} then
    if ci.isAxiom || ci.isUnsafe || ci.isPartial ||
        (Lean.Compiler.getImplementedBy? env n).isSome then
     throwError "Rejected declaration {{n}}"
    let axs ← collectAxioms n
    unless axs.all allowed.contains do throwError "Bad axioms {{n}}: {{axs}}"
    liftIO <| IO.println s!"DECL\\t{{owner}}\\t{{n}}\\t{{n.isInternalDetail}}\\t{{isPrivateName n}}\\t{{axs.toList}}"
"""
    audit_input = E / "AllOwned.lean"
    audit_input.write_text(audit)
    pr = subprocess.run([str(TOOL), "--stdin"], input=audit, cwd=ROOT, env=env,
                        text=True, capture_output=True, timeout=1200)
    audit_log = L / "audit.log"
    audit_log.write_text(pr.stdout + pr.stderr)
    assert pr.returncode == 0, (pr.returncode, (pr.stdout + pr.stderr)[-8000:])
    assert not re.search(r"\bwarning:|\berror:|sorryAx", pr.stdout + pr.stderr), (
        pr.stdout + pr.stderr)[-8000:]
    decls = [ln.split("\t") for ln in pr.stdout.splitlines() if ln.startswith("DECL\t")]
    loads = [ln.split("\t") for ln in pr.stdout.splitlines() if ln.startswith("LOAD\t")]
    assert decls and loads, "empty audit"
    runs.append({
        "label": "native-all-owned-and-actual-loader-formal04",
        "argv": [str(TOOL), "--stdin"],
        "cwd": str(ROOT),
        "exit_code": pr.returncode,
        "input_sha256": sha(audit_input),
        "log_sha256": sha(audit_log),
        "output_bytes": len((pr.stdout + pr.stderr).encode()),
        "warnings": 0,
    })

    actual = {}
    for _, m, p in loads:
        assert m not in actual, m
        actual[m] = p
    assert set(actual) == set(prior), (
        sorted(set(actual) - set(prior))[:10],
        sorted(set(prior) - set(actual))[:10])
    actual_rows = {}
    mismatches = []
    for n, rec in locked.items():
        p = Path(actual[n]).resolve(strict=True)
        phys = Path(rec["physical_object"])
        if p != phys or sha(p) != rec["object_sha256"]:
            mismatches.append({"module": n, "actual": str(p),
                               "physical": str(phys),
                               "actual_sha256": sha(p),
                               "expected_sha256": rec["object_sha256"]})
        actual_rows[n] = {"module": n, "path": actual[n], "sha256": sha(p),
                          "physical": str(p), "pair": rec["role"]}
    assert not mismatches, mismatches[:3]
    assert Path(actual[MODULE]).resolve(strict=True) == target.resolve(strict=True)
    assert sha(actual[MODULE]) == EXPECTED_OBJECT
    actual_rows[MODULE] = {"module": MODULE, "path": actual[MODULE],
                           "sha256": sha(actual[MODULE]),
                           "physical": str(target.resolve()),
                           "pair": "FRESH_COMPLETE_SOURCE_PROVENANCE_LOCK"}
    assert len(actual_rows) == 5597, len(actual_rows)

    owned = []
    for d in decls:
        _, owner, name, internal, private, axs = d
        owned.append({"name": name, "module": owner, "internal": internal == "true",
                      "private": private == "true",
                      "axioms": [x.strip() for x in axs.strip("[]").split(",") if x.strip()]})
    assert len(owned) == 31, len(owned)
    assert len({d["name"] for d in owned}) == 31
    assert all(set(d["axioms"]) <= set(ALLOWED) for d in owned)

    after = {p: sha(p) for p in controls}
    assert after == controls, [p for p in controls if after.get(p) != controls[p]][:5]
    (E / "hashes-after.json").write_text(json.dumps(dict(sorted(after.items())), indent=2) + "\n")

    target_pair = {
        "source": str(SOURCE.resolve()),
        "source_sha256": sha(SOURCE),
        "selected_object": str(target.resolve()),
        "physical_object": str(target.resolve()),
        "object_sha256": sha(target),
        "role": "FRESH_COMPLETE_SOURCE_PROVENANCE_LOCK",
        "family": [{"physical": str(target.resolve()), "sha256": sha(target)}],
    }
    (E / "inherited-source-object-pairs.json").write_text(
        json.dumps(locked, indent=2, sort_keys=True) + "\n")
    (E / "fresh-source-object-pairs.json").write_text(
        json.dumps({MODULE: target_pair}, indent=2, sort_keys=True) + "\n")
    (E / "actual-source-object-pairs.json").write_text(
        json.dumps({**locked, MODULE: target_pair}, indent=2, sort_keys=True) + "\n")
    (E / "native-family-bindings.json").write_text(
        json.dumps(dict(sorted(family_paths.items())), indent=2) + "\n")
    compact = {n: {"source_sha256": r["source_sha256"],
                   "object_sha256": r["object_sha256"],
                   "role": r["role"]} for n, r in locked.items()}
    (E / "source-object-lock.json").write_text(
        json.dumps(dict(sorted(compact.items())), indent=2) + "\n")

    def file_info(p):
        return {"path": str(Path(p).relative_to(ROOT)), "bytes": Path(p).stat().st_size,
                "sha256": sha(p)}

    full_manifests = {name: file_info(E / name) for name in [
        "hashes-before.json", "hashes-after.json", "inherited-source-object-pairs.json",
        "actual-source-object-pairs.json", "native-family-bindings.json",
        "source-object-lock.json", "fresh-source-object-pairs.json"]}

    suffix_counts = {}
    for p in family_paths:
        suffix = next((s for s in SUFFIXES if p.endswith(s)), "other")
        suffix_counts[suffix] = suffix_counts.get(suffix, 0) + 1

    receipt = {
        "task": "DS-015-GENERIC-PUNCTURED-FAMILY",
        "status": "AUTHOR_PROVENANCE_LOCK_PASS_PENDING_PEER",
        "purpose": "One empty-prefix rerun of the frozen complete source solely to add a "
                   "prospective before/after lock of the complete actually selected "
                   "inherited source/object/native family. Not a new theorem, not a "
                   "re-derivation, not independent acceptance.",
        "worktree": str(REPO),
        "branch": subprocess.check_output(["git", "branch", "--show-current"],
                                          cwd=REPO, text=True).strip(),
        "source_commit_at_start": subprocess.check_output(
            ["git", "rev-parse", "HEAD"], cwd=REPO, text=True).strip(),
        "source": {"path": str(SOURCE.relative_to(ROOT)), "sha256": sha(SOURCE),
                   "module": MODULE, "unchanged_from_author_receipt": True},
        "prior_author_receipt": {
            "path": "evidence/verification.json",
            "sha256": prior_receipt,
            "preserved_unchanged": True,
            "recorded_formal_02_03_object_sha256": EXPECTED_OBJECT,
            "recorded_loader_count": 5597,
            "recorded_all_owned": 31,
            "limitation": "The author receipt records the loaded .olean hashes and the "
                          "five named input objects, but it does not itself contain a "
                          "prospective before/after pin of the complete inherited "
                          "source/main/native family; this formal_04 receipt closes that "
                          "specific contract gap for the same frozen source.",
        },
        "formal_prefixes_preserved": preserved,
        "fresh_target_prefix": "formal_04/objects",
        "target_object_sha256": sha(target),
        "target_object_matches_formal_02_03": True,
        "official_lean": {"path": str(TOOL), "sha256": sha(TOOL), "version": version},
        "environment": {"LEAN_PATH": lean_path,
                        "new_objects_prefix": str(ACCEPTED_NEW),
                        "old_objects_prefix": str(ACCEPTED_OLD),
                        "no_live_development_or_pending_nat_prefix": True},
        "coverage": {
            "loaded_modules": len(actual_rows),
            "inherited_modules": len(locked),
            "target_modules": 1,
            "pure_end_inherited_pairs": len(pe_inherited),
            "pure_end_fresh_pairs": 1,
            "centered_paracompact_pairs": 1,
            "ds003_source_object_pair": {
                "module": "DS003CorridorsReview",
                "source_sha256": locked["DS003CorridorsReview"]["source_sha256"],
                "object_sha256": locked["DS003CorridorsReview"]["object_sha256"],
                "ledger": "pure_end_corridor_peer/formal_02/inherited-source-object-pairs.json",
                "accepted_ds003_peer_source_sha256": ds003_source,
            },
            "uncovered_modules": [],
            "object_hash_mismatches": [],
            "source_files": len(sources),
            "native_family_files": len(family_paths),
            "native_family_suffix_counts": dict(sorted(suffix_counts.items())),
            "controlled_paths": len(controls),
            "before_after_fixed": True,
            "actual_loader_matches_prior_evidence": True,
        },
        "named_inputs": {
            n: {"object_sha256": locked[n]["object_sha256"],
                "source_sha256": locked[n]["source_sha256"]}
            for n in NAMED_OBJECTS},
        "audit": {
            "all_owned_count": len(owned),
            "declarations": owned,
            "allowed_transitive_axioms": ALLOWED,
            "stored_or_indexed_declarations_audited": True,
            "private_and_internal_names_included": True,
            "strict_safe_flags": True,
            "standard_three_axioms_only": True,
        },
        "runs": runs,
        "full_manifests_local": full_manifests,
        "warnings": [],
        "peer_review_complete": False,
        "independent_acceptance": False,
        "human_expert_semantic_confirmation": False,
        "full_original_theorem_proved": False,
        "utc": datetime.datetime.now(datetime.timezone.utc).isoformat(),
    }
    (E / "verification.json").write_text(json.dumps(receipt, indent=2) + "\n")
    (E / "runs.json").write_text(json.dumps(runs, indent=2) + "\n")
    (E / "all-owned.json").write_text(json.dumps(owned, indent=2) + "\n")
    (E / "coverage.json").write_text(json.dumps(receipt["coverage"], indent=2) + "\n")
    (E / "environment.json").write_text(json.dumps(receipt["environment"], indent=2) + "\n")
    (E / "actual-loader.json").write_text(
        json.dumps([actual_rows[n] for n in sorted(actual_rows)], indent=2) + "\n")
    print(json.dumps({
        "status": receipt["status"],
        "source_sha256": receipt["source"]["sha256"],
        "target_object_sha256": receipt["target_object_sha256"],
        "loaded_modules": len(actual_rows),
        "inherited_modules": len(locked),
        "native_family_files": len(family_paths),
        "controlled_paths": len(controls),
        "all_owned": len(owned),
        "before_after_fixed": True,
        "formal04_verification_sha256": sha(E / "verification.json"),
    }, indent=2))


if __name__ == "__main__":
    if len(sys.argv) == 2 and sys.argv[1] == "--preflight":
        preflight()
    elif len(sys.argv) == 1:
        run()
    else:
        raise SystemExit(__doc__)
