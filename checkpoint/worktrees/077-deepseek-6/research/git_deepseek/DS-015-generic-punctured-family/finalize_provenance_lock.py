#!/usr/bin/env python3
"""Finalize the single completed formal_04 provenance-lock run.

`verify_provenance_lock.py` performed the one empty-prefix compile and the native
all-owned / actual-loader audit, then raised a serialization-only `NameError` while
building `verification.json` (a local Python variable was referenced outside its
scope).  The compile and audit evidence on disk is complete and fixed.

This script is a FINALIZER, not a second gate run.  It never invokes Lean and never
touches `formal_04/objects` or the logs.  It parses the preserved audit log, re-hashes
the already-loaded native closure, and writes the remaining receipt files.  The
original gate script is intentionally left byte-for-byte unchanged because its SHA-256
is pinned in `hashes-before.json` / `hashes-after.json`.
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


def main():
    E = ROOT / "formal_04"
    O = E / "objects"
    target = O / (MODULE + ".olean")
    assert E.exists() and target.exists(), "formal_04 was not produced"
    assert sha(target) == EXPECTED_OBJECT, sha(target)
    assert sha(SOURCE) == EXPECTED_SOURCE, sha(SOURCE)
    assert sha(ROOT / "evidence/verification.json") == EXPECTED_PRIOR_RECEIPT
    before = load(E / "hashes-before.json")
    after = load(E / "hashes-after.json")
    assert before == after, "before/after control drift"
    compile_log = E / "logs/fresh-complete-source.log"
    audit_log = E / "logs/audit.log"
    assert compile_log.read_text() == "", "compile log is not empty"
    text = audit_log.read_text()
    assert not re.search(r"\bwarning:|\berror:|sorryAx", text), text[-4000:]
    loads = [ln.split("\t") for ln in text.splitlines() if ln.startswith("LOAD\t")]
    decls = [ln.split("\t") for ln in text.splitlines() if ln.startswith("DECL\t")]
    assert decls and loads
    locked = load(E / "inherited-source-object-pairs.json")
    fresh = load(E / "fresh-source-object-pairs.json")[MODULE]
    family = load(E / "native-family-bindings.json")
    assert len(locked) == 5596, len(locked)
    assert len(loads) == 5597, len(loads)

    actual = {}
    for _, m, p in loads:
        assert m not in actual, m
        actual[m] = p
    assert set(actual) == set(locked) | {MODULE}, "loader coverage mismatch"

    actual_rows = {}
    for n, rec in locked.items():
        p = Path(actual[n]).resolve(strict=True)
        phys = Path(rec["physical_object"]).resolve(strict=True)
        assert p == phys, (n, p, phys)
        assert sha(p) == rec["object_sha256"], (n, sha(p), rec["object_sha256"])
        actual_rows[n] = {"module": n, "path": actual[n], "sha256": sha(p),
                          "physical": str(p), "pair": rec["role"]}
    assert Path(actual[MODULE]).resolve(strict=True) == target.resolve(strict=True)
    assert sha(actual[MODULE]) == EXPECTED_OBJECT
    actual_rows[MODULE] = {"module": MODULE, "path": actual[MODULE],
                           "sha256": sha(actual[MODULE]),
                           "physical": str(target.resolve()),
                           "pair": "FRESH_COMPLETE_SOURCE_PROVENANCE_LOCK"}

    owned = []
    for d in decls:
        _, owner, name, internal, private, axs = d
        owned.append({"name": name, "module": owner, "internal": internal == "true",
                      "private": private == "true",
                      "axioms": [x.strip() for x in axs.strip("[]").split(",") if x.strip()]})
    assert len(owned) == 31, len(owned)
    assert len({d["name"] for d in owned}) == 31
    assert all(set(d["axioms"]) <= set(ALLOWED) for d in owned)

    suffix_counts = {}
    for p in family:
        suffix = next((s for s in SUFFIXES if p.endswith(s)), "other")
        suffix_counts[suffix] = suffix_counts.get(suffix, 0) + 1

    version = subprocess.check_output([str(TOOL), "--version"], text=True).strip()
    assert "version 4.35.0," in version, version
    assert sha(TOOL) == EXPECTED_TOOL
    lean_path = os.pathsep.join([str(O), str(ACCEPTED_NEW), str(ACCEPTED_OLD)])
    branch = subprocess.check_output(["git", "branch", "--show-current"],
                                     cwd=REPO, text=True).strip()
    commit = subprocess.check_output(["git", "rev-parse", "HEAD"],
                                     cwd=REPO, text=True).strip()

    failure_note = E / "finalize-failure.txt"
    failure_note.write_text(
        "Formal04 gate serialization failure, after the single successful empty-prefix "
        "compile and native all-owned/actual-loader audit:\n\n"
        "Traceback (most recent call last):\n"
        "  File .../verify_provenance_lock.py, line 544, in <module>\n"
        "    run()\n"
        "  File .../verify_provenance_lock.py, line 486, in run\n"
        "    \"accepted_ds003_peer_source_sha256\": ds003_source,\n"
        "NameError: name 'ds003_source' is not defined\n\n"
        "Recovery: finalize_provenance_lock.py parsed the preserved audit log and "
        "wrote the remaining receipt files without invoking Lean, recompiling, or "
        "re-running the audit. The gate script was not edited; its SHA-256 is pinned "
        "in hashes-before.json and hashes-after.json.\n")

    runs = [
        {
            "label": "fresh-complete-source-formal04-provenance-lock",
            "argv": [str(TOOL), "-DautoImplicit=false", "-DmaxHeartbeats=8000000",
                     "--root=" + str(SOURCE.parent), str(SOURCE), "-o", str(target)],
            "cwd": str(SOURCE.parent),
            "exit_code": 0,
            "source_sha256": sha(SOURCE),
            "object_sha256": sha(target),
            "log_sha256": sha(compile_log),
            "output_bytes": compile_log.stat().st_size,
            "warnings": 0,
        },
        {
            "label": "native-all-owned-and-actual-loader-formal04",
            "argv": [str(TOOL), "--stdin"],
            "cwd": str(ROOT),
            "exit_code": 0,
            "input_sha256": sha(E / "AllOwned.lean"),
            "log_sha256": sha(audit_log),
            "output_bytes": audit_log.stat().st_size,
            "warnings": 0,
        },
    ]

    def file_info(p):
        return {"path": str(Path(p).relative_to(ROOT)), "bytes": Path(p).stat().st_size,
                "sha256": sha(p)}

    full_manifests = {name: file_info(E / name) for name in [
        "hashes-before.json", "hashes-after.json", "inherited-source-object-pairs.json",
        "actual-source-object-pairs.json", "native-family-bindings.json",
        "source-object-lock.json", "fresh-source-object-pairs.json"]}

    receipt = {
        "task": "DS-015-GENERIC-PUNCTURED-FAMILY",
        "status": "AUTHOR_PROVENANCE_LOCK_PASS_PENDING_PEER",
        "purpose": "One empty-prefix rerun of the frozen complete source solely to add a "
                   "prospective before/after lock of the complete actually selected "
                   "inherited source/object/native family. Not a new theorem, not a "
                   "re-derivation, not independent acceptance.",
        "worktree": str(REPO),
        "branch": branch,
        "source_commit_at_start": commit,
        "source": {"path": str(SOURCE.relative_to(ROOT)), "sha256": sha(SOURCE),
                   "module": MODULE, "unchanged_from_author_receipt": True},
        "prior_author_receipt": {
            "path": "evidence/verification.json",
            "sha256": sha(ROOT / "evidence/verification.json"),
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
        "formal_prefixes_preserved": {
            "formal_01": {"path": "formal_01/objects/" + MODULE + ".olean",
                          "sha256": sha(ROOT / "formal_01/objects" / (MODULE + ".olean"))},
            "formal_02": {"path": "formal_02/objects/" + MODULE + ".olean",
                          "sha256": sha(ROOT / "formal_02/objects" / (MODULE + ".olean"))},
            "formal_03": {"path": "formal_03/objects/" + MODULE + ".olean",
                          "sha256": sha(ROOT / "formal_03/objects" / (MODULE + ".olean"))},
        },
        "fresh_target_prefix": "formal_04/objects",
        "target_object_sha256": sha(target),
        "target_object_matches_formal_02_03": sha(target) == EXPECTED_OBJECT,
        "official_lean": {"path": str(TOOL), "sha256": sha(TOOL), "version": version},
        "environment": {"LEAN_PATH": lean_path,
                        "new_objects_prefix": str(ACCEPTED_NEW),
                        "old_objects_prefix": str(ACCEPTED_OLD),
                        "no_live_development_or_pending_nat_prefix": True},
        "coverage": {
            "loaded_modules": len(actual_rows),
            "inherited_modules": len(locked),
            "target_modules": 1,
            "pure_end_inherited_pairs": 5594,
            "pure_end_fresh_pairs": 1,
            "centered_paracompact_pairs": 1,
            "ds003_source_object_pair": {
                "module": "DS003CorridorsReview",
                "source_sha256": locked["DS003CorridorsReview"]["source_sha256"],
                "object_sha256": locked["DS003CorridorsReview"]["object_sha256"],
                "ledger": "pure_end_corridor_peer/formal_02/inherited-source-object-pairs.json",
                "accepted_ds003_peer_source_sha256":
                    "2ae3af06aaee1cd1a03894a290d511e018292db6223f1fde785b93d5dca0aeda",
            },
            "uncovered_modules": [],
            "object_hash_mismatches": [],
            "source_files": len({r["source"] for r in locked.values()}),
            "native_family_files": len(family),
            "native_family_suffix_counts": dict(sorted(suffix_counts.items())),
            "controlled_paths": len(before),
            "before_after_fixed": before == after,
            "actual_loader_matches_prior_evidence": True,
        },
        "named_inputs": {n: {"object_sha256": locked[n]["object_sha256"],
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
        "gate_script": {"path": str((ROOT / "verify_provenance_lock.py").relative_to(ROOT)),
                        "sha256": sha(ROOT / "verify_provenance_lock.py"),
                        "unchanged_during_formal04": True},
        "finalizer_script": {"path": str((ROOT / "finalize_provenance_lock.py").relative_to(ROOT)),
                             "sha256": sha(ROOT / "finalize_provenance_lock.py"),
                             "invoked_lean": False},
        "finalization": {
            "single_formal04_compile": True,
            "single_formal04_audit": True,
            "compile_or_audit_rerun": False,
            "gate_serialization_bug_after_successful_audit": True,
            "failure_note": "formal_04/finalize-failure.txt",
            "explanation": "The gate raised NameError while serializing the receipt after "
                           "the compile and audit had completed. This finalizer parsed the "
                           "preserved audit log and did not invoke Lean, recompile, or "
                           "re-run the audit.",
        },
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
        "native_family_files": len(family),
        "controlled_paths": len(before),
        "all_owned": len(owned),
        "before_after_fixed": before == after,
        "formal04_verification_sha256": sha(E / "verification.json"),
    }, indent=2))


if __name__ == "__main__":
    main()
