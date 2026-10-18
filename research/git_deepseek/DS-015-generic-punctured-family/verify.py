#!/usr/bin/env python3
"""Scope-owned author gate for DS-015.

Compiles the frozen complete source twice into EMPTY scope-owned target prefixes whose
only dependencies behind them are the frozen accepted prefixes (pure_end_corridor_peer
formal_02/objects and formal_01/old_objects), inspects the actual loader, and audits every
stored/indexed declaration owned by GenericPuncturedRayFamily for unsafe/partial/
implemented_by flags and standard-three transitive axioms.

This is an AUTHOR gate, not independent acceptance and not a PASS label for semantic
review.  It intentionally writes only inside this task scope.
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
SOURCE = ROOT / "sources/GenericPuncturedRayFamily.lean"
MODULE = "GenericPuncturedRayFamily"
ALLOWED = ["propext", "Classical.choice", "Quot.sound"]


def sha(path):
    h = hashlib.sha256()
    with open(path, "rb") as f:
        for chunk in iter(lambda: f.read(1 << 20), b""):
            h.update(chunk)
    return h.hexdigest()


def main():
    src_sha = sha(SOURCE)
    src_freeze = src_sha
    commit = subprocess.check_output(["git", "rev-parse", "HEAD"], cwd=REPO,
                                     text=True).strip()
    branch = subprocess.check_output(["git", "branch", "--show-current"], cwd=REPO,
                                     text=True).strip()
    env = os.environ.copy()
    env.pop("LEAN_SYSROOT", None)
    env.pop("LEAN_SRC_PATH", None)
    version = subprocess.check_output([TOOL, "--version"], text=True, env=env).strip()
    assert "version 4.35.0," in version, version

    runs = []
    prefixes = [ROOT / "formal_02/objects", ROOT / "formal_03/objects"]
    for out in prefixes:
        if out.exists():
            raise SystemExit(f"target prefix already exists, not empty: {out}")
        out.mkdir(parents=True)
        lean_path = os.pathsep.join([str(out), str(ACCEPTED_NEW), str(ACCEPTED_OLD)])
        env["LEAN_PATH"] = lean_path
        cmd = [str(TOOL), "-DautoImplicit=false", "-DmaxHeartbeats=8000000",
               "--root=" + str(SOURCE.parent), str(SOURCE),
               "-o", str(out / (MODULE + ".olean"))]
        pr = subprocess.run(cmd, cwd=SOURCE.parent, env=env, text=True,
                            capture_output=True)
        log = pr.stdout + pr.stderr
        (ROOT / "evidence" / f"{out.parent.name}-compile.log").write_text(log)
        if sha(SOURCE) != src_freeze:
            raise SystemExit("source changed during compile")
        if pr.returncode != 0 or "declaration uses 'sorry'" in log or "sorryAx" in log:
            print(log)
            raise SystemExit(f"compile failed for {out}")
        runs.append({"target_prefix": str(out.relative_to(ROOT)), "command": cmd,
                     "cwd": str(SOURCE.parent), "exit_code": pr.returncode,
                     "log_sha256": sha(ROOT / "evidence" / f"{out.parent.name}-compile.log"),
                     "warnings": [ln for ln in log.splitlines() if "warning" in ln],
                     "object_sha256": sha(out / (MODULE + ".olean"))})

    assert runs[0]["object_sha256"] == runs[1]["object_sha256"], runs

    # Audit every stored/indexed declaration owned by the new module.
    audit = f"""import {MODULE}
import Lean
open Lean Elab Command in
run_cmd do
 let env := (← getEnv).setExporting false
 let targets : Array Name := #[`{MODULE}]
 let allowed : Array Name := #[`propext, `Classical.choice, `Quot.sound]
 for m in env.header.moduleNames do
  liftIO <| IO.println s!"LOAD\\t{{m}}\\t{{← findOLean m}}"
 for (n,ci) in env.constants.toList do
  if let some i := env.getModuleIdxFor? n then
   let owner := env.header.moduleNames[i.toNat]!
   if targets.contains owner then
    if ci.isAxiom || ci.isUnsafe || ci.isPartial ||
        (Lean.Compiler.getImplementedBy? env n).isSome then
     throwError "Rejected declaration {{n}}"
    let axs ← collectAxioms n
    unless axs.all allowed.contains do throwError "Bad axioms {{n}}: {{axs}}"
    liftIO <| IO.println s!"DECL\\t{{owner}}\\t{{n}}\\t{{n.isInternalDetail}}\\t{{isPrivateName n}}\\t{{axs.toList}}"
"""
    (ROOT / "evidence/AllOwned.lean").write_text(audit)
    env["LEAN_PATH"] = os.pathsep.join(
        [str(prefixes[0]), str(ACCEPTED_NEW), str(ACCEPTED_OLD)])
    pr = subprocess.run([str(TOOL), "--stdin"], input=audit, cwd=REPO, env=env,
                        text=True, capture_output=True)
    log = pr.stdout + pr.stderr
    (ROOT / "evidence/axioms.txt").write_text(log)
    decls = [ln.split("\t") for ln in log.splitlines() if ln.startswith("DECL\t")]
    loads = [ln.split("\t") for ln in log.splitlines() if ln.startswith("LOAD\t")]
    if pr.returncode != 0 or not decls:
        print(log)
        raise SystemExit("axiom audit failed")

    loader = []
    for _, module, path in loads:
        p = Path(path)
        loader.append({"module": module, "path": path,
                       "sha256": sha(p) if p.exists() else None,
                       "accepted_new_prefix": str(ACCEPTED_NEW),
                       "accepted_old_prefix": str(ACCEPTED_OLD)})
    (ROOT / "evidence/actual-loader.json").write_text(
        json.dumps(loader, indent=2) + "\n")

    input_objects = {}
    for name in ["PureEndCorridor", "DS003CorridorsReview", "AnchoredTubeGeometry",
                 "PunctureRaySeedPrimitive", "CuspInOpenRay"]:
        cand = ACCEPTED_NEW / (name + ".olean")
        found = cand if cand.exists() else ACCEPTED_OLD / (name + ".olean")
        input_objects[name] = {"path": str(found), "sha256": sha(found)}

    owned = []
    for d in decls:
        _, owner, name, internal, private, axs = d
        owned.append({"name": name, "module": owner, "internal": internal == "true",
                      "private": private == "true",
                      "axioms": [x.strip() for x in axs.strip("[]").split(",") if x.strip()]})

    report = {
        "task": "DS-015-GENERIC-PUNCTURED-FAMILY",
        "status": "AUTHOR_KERNEL_PASS_PENDING_PEER",
        "worktree": str(REPO),
        "branch": branch,
        "source_commit_at_start": commit,
        "official_lean": {"path": str(TOOL), "sha256": sha(TOOL),
                          "version": version},
        "source": {"path": str(SOURCE.relative_to(ROOT)), "sha256": src_sha,
                   "module": MODULE},
        "target_prefixes_empty_at_start": [str(p.relative_to(ROOT)) for p in prefixes],
        "fresh_runs": runs,
        "dependency_environment": {
            "new_objects_prefix": str(ACCEPTED_NEW),
            "old_objects_prefix": str(ACCEPTED_OLD),
            "pure_end_corridor_receipt": "CX-PURE-END-CORRIDOR-INTEGRATION/L1_ACCEPTED.json",
            "ds003_receipt": "DS-003-DISJOINT-CORRIDORS/L1_ACCEPTED.json",
            "input_object_hashes": input_objects,
            "note": "Immutable accepted prefixes are read-only behind the two empty "
                    "own target prefixes; no live development or pending Nat-family "
                    "object prefix is on LEAN_PATH.",
        },
        "audit": {
            "all_owned_count": len(owned),
            "declarations": owned,
            "allowed_transitive_axioms": ALLOWED,
            "audit_exit": pr.returncode,
            "stored_or_indexed_declarations_audited": True,
            "private_and_internal_names_included": True,
        },
        "loaded_module_count": len(loader),
        "actual_loader_sha256": sha(ROOT / "evidence/actual-loader.json"),
        "warnings": [w for r in runs for w in r["warnings"]],
        "peer_review_complete": False,
        "independent_acceptance": False,
        "full_original_theorem_proved": False,
        "utc": datetime.datetime.now(datetime.timezone.utc).isoformat(),
    }
    (ROOT / "evidence/verification.json").write_text(json.dumps(report, indent=2) + "\n")
    print(json.dumps({"status": report["status"], "source_sha256": src_sha,
                      "object_sha256": runs[0]["object_sha256"],
                      "all_owned": len(owned), "loaded_modules": len(loader),
                      "evidence": str(ROOT / "evidence")}, indent=2))


if __name__ == "__main__":
    main()
