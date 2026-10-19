#!/usr/bin/env python3
"""DS019 actual whole-source compile + owned census + provenance binding.

Runs the official Lean 4.35.0 binary on the worktree source into an initially
empty target prefix under this task's own evidence directory.  Reads only the
pinned inherited objects.  All outputs stay inside the task scope.
"""
import hashlib
import json
import os
import pathlib
import re
import subprocess
import sys
import time

ROOT = pathlib.Path("/Users/zeng/Lean4D-worktrees/deepseek-4/research/git_deepseek/DS-019-end-normalization")
WORK = pathlib.Path("/Users/zeng/Lean4D-worktrees/deepseek-4")
TOOL = pathlib.Path("/Users/zeng/.codex/.chatgpt-projects/g-p-6ad1415d97d4819196422fe58fd19182/toolchains/lean-4.35.0-darwin_aarch64/bin/lean")
BASE = TOOL.parent.parent
OLD_DIRS = [
    pathlib.Path("/Users/zeng/Lean4D-worktrees/codex/research/git_codex/ds013_end_center_control_peer/evidence/objects"),
    pathlib.Path("/Users/zeng/Lean4D-worktrees/integration/.lake/collaboration/CX-ORIGINAL-CENTER-COMPRESSION-INTEGRATION/20261018T174438Z/objects"),
    pathlib.Path("/Users/zeng/Lean4D-worktrees/codex/research/git_codex/deepseek_ds010_peer/evidence/objects"),
    pathlib.Path("/Users/zeng/Lean4D-worktrees/codex/research/git_codex/bounded_finite_point_move_peer/evidence/objects"),
    pathlib.Path("/Users/zeng/Lean4D-worktrees/codex/research/git_codex/centered_fresh_reference_gate/fresh_gate_02/objects"),
]
EVID = ROOT / "evidence"
OBJ = EVID / "objects"
INHERITED_PREFIX = EVID / "inherited"
FROZEN_DS013_DIR = pathlib.Path("/Users/zeng/Lean4D-worktrees/deepseek-4/research/git_deepseek/DS-013-end-center-control/dev/run002/final/objects")
FROZEN_DS013_OLEAN_SHA256 = "a2565c399bb52eec11c8af12c1c2803830c1b72140df30ccc2952204ee24fe0e"
PROVIDED_DS013_PEER_OLEAN = OLD_DIRS[0] / "EndCenterControl.olean"
SRC = ROOT / "OriginalEndNormalization.lean"
MODULE = "OriginalEndNormalization"
TASK = "DS-019-END-NORMALIZATION"
ALLOWED_AXIOMS = ["propext", "Classical.choice", "Quot.sound"]
FORBIDDEN = re.compile(r"\b(sorry|admit|sorryAx|axiom|unsafe|partial)\b")

INHERITED = [
    {
        "module": "EndCenterControl",
        "source": pathlib.Path("/Users/zeng/Lean4D-worktrees/deepseek-4/research/git_deepseek/DS-013-end-center-control/EndCenterControl.lean"),
        "object": INHERITED_PREFIX / "EndCenterControl.olean",
        "accepted_source_sha256": "ae948aa61ff0511667edcc83c470cf2b997e40e1058e8a2826afd4c76f870a5b",
        "accepted_object_sha256": "a2565c399bb52eec11c8af12c1c2803830c1b72140df30ccc2952204ee24fe0e",
        "receipt": "DS013 FINAL_FREEZE.json / dev/run002/final/verification.json (completion_02 actual pair)",
        "role": "ACTUAL_VERIFIED_DS013_INHERITED",
    },
    {
        "module": "OriginalCenterCompression",
        "source": pathlib.Path("/Users/zeng/Lean4D-worktrees/integration/research/git_codex/original_center_compression/OriginalCenterCompression.lean"),
        "object": OLD_DIRS[1] / "OriginalCenterCompression.olean",
        "accepted_source_sha256": "7467f740418504f6a02a2a6550d21fa624ae24b15170657cfc16ab4c59998dbf",
        "accepted_object_sha256": "fcd2fc957c4ed0b8461d47f9581d31f34093abfc71cde144f70269b8894befd8",
        "receipt": "integration/coord/milestones/CX-ORIGINAL-CENTER-COMPRESSION-INTEGRATION/prepared-20261018T174419Z-e172413e/fresh-source-object-pairs.json",
        "role": "ACCEPTED_L1_INTEGRATION_INHERITED",
    },
    {
        "module": "ChartCenterCompression",
        "source": pathlib.Path("/Users/zeng/Lean4D-worktrees/integration/research/git_codex/original_center_compression/ChartCenterCompression.lean"),
        "object": OLD_DIRS[1] / "ChartCenterCompression.olean",
        "accepted_source_sha256": "f3a9246ff0ff8d32b9cef2bf10748191e95aae234cd7780f923a2856be7a5c8c",
        "accepted_object_sha256": "7524960f75d9b827fca840c5e22c79b6bfce0f55661726e7001069337090640f",
        "receipt": "CX accepted fresh-source-object-pairs.json",
        "role": "ACCEPTED_INTEGRATION_CLOSURE",
    },
    {
        "module": "FreshCoordinateTargets",
        "source": pathlib.Path("/Users/zeng/Lean4D-worktrees/integration/research/git_codex/original_center_compression/FreshCoordinateTargets.lean"),
        "object": OLD_DIRS[1] / "FreshCoordinateTargets.olean",
        "accepted_source_sha256": "fb77ba328f8ff0f645173b26a3e57deebf3c148ceb16cba58e8edc9a9e954109",
        "accepted_object_sha256": "c1d6a6065b606aa930780c791ad99773ef4cde75ad5d6a6ce051fc4d613ac1d7",
        "receipt": "CX accepted fresh-source-object-pairs.json",
        "role": "ACCEPTED_INTEGRATION_CLOSURE",
    },
    {
        "module": "PrecompactChartCenters",
        "source": pathlib.Path("/Users/zeng/Lean4D-worktrees/integration/research/git_codex/original_center_compression/PrecompactChartCenters.lean"),
        "object": OLD_DIRS[1] / "PrecompactChartCenters.olean",
        "accepted_source_sha256": "c5a284996acba5c90afab60faeb7dd25e006bff654bc9b19a4f37a905d231b86",
        "accepted_object_sha256": "d52ce26db64a037f6565366d208cc442e76ea17bcf36a00075fc938c4a9aaf83",
        "receipt": "CX accepted fresh-source-object-pairs.json",
        "role": "ACCEPTED_INTEGRATION_CLOSURE",
    },
    {
        "module": "FinitePointCell",
        "source": pathlib.Path("/Users/zeng/Lean4D-worktrees/integration/research/git_codex/deepseek_ds010_peer/sources/FinitePointCell.lean"),
        "object": OLD_DIRS[2] / "FinitePointCell.olean",
        "accepted_source_sha256": None,
        "accepted_object_sha256": None,
        "receipt": "DS-010 peer evidence objects (old LEAN_PATH entry); source pinned by DS010 peer source receipt",
        "role": "INHERITED_DS010_DEPENDENCY",
    },
    {
        "module": "BoundedFinitePointMove",
        "source": pathlib.Path("/Users/zeng/Lean4D-worktrees/codex/research/git_codex/bounded_finite_point_move_peer/sources/BoundedFinitePointMove.lean"),
        "object": OLD_DIRS[3] / "BoundedFinitePointMove.olean",
        "accepted_source_sha256": None,
        "accepted_object_sha256": None,
        "receipt": "bounded_finite_point_move_peer evidence objects (old LEAN_PATH entry)",
        "role": "INHERITED_MOVE_DEPENDENCY",
    },
]


def sha(p):
    return hashlib.sha256(pathlib.Path(p).read_bytes()).hexdigest()


def state(entries):
    out = {}
    for e in entries:
        out[e["module"]] = {
            "source": str(e["source"]),
            "source_exists": e["source"].exists(),
            "source_sha256": sha(e["source"]) if e["source"].exists() else None,
            "main": str(e["object"]),
            "main_exists": e["object"].exists(),
            "main_sha256": sha(e["object"]) if e["object"].exists() else None,
            "family": {
                str(q): sha(q)
                for q in sorted(e["object"].parent.glob(e["object"].stem + ".*"))
                if q.is_file()
            },
        }
    return out


def main():
    if EVID.exists():
        print(f"REFUSING: evidence dir already exists: {EVID}", file=sys.stderr)
        sys.exit(2)
    OBJ.mkdir(parents=True)
    # Fresh-copy the exact DS013 completion_02 / FINAL object into this task's
    # own prefix.  The provided old-LEAN_PATH peer evidence object is not the
    # frozen object (it was replaced after the freeze); both derive from the
    # same frozen source, but only the FINAL object is the accepted actual pair.
    INHERITED_PREFIX.mkdir(parents=True)
    frozen_olean = FROZEN_DS013_DIR / "EndCenterControl.olean"
    frozen_sha = sha(frozen_olean)
    if frozen_sha != FROZEN_DS013_OLEAN_SHA256:
        raise SystemExit(f"FROZEN DS013 OBJECT MISMATCH {frozen_olean} {frozen_sha}")
    (INHERITED_PREFIX / "EndCenterControl.olean").write_bytes(frozen_olean.read_bytes())
    frozen_ilean = FROZEN_DS013_DIR / "EndCenterControl.ilean"
    if frozen_ilean.exists():
        (INHERITED_PREFIX / "EndCenterControl.ilean").write_bytes(frozen_ilean.read_bytes())
    if sha(INHERITED_PREFIX / "EndCenterControl.olean") != FROZEN_DS013_OLEAN_SHA256:
        raise SystemExit("FRESH COPY OF FROZEN DS013 OBJECT MISMATCH")
    peer_sha_before = sha(PROVIDED_DS013_PEER_OLEAN) if PROVIDED_DS013_PEER_OLEAN.exists() else None
    peer_stat = PROVIDED_DS013_PEER_OLEAN.stat() if PROVIDED_DS013_PEER_OLEAN.exists() else None
    started = time.time()
    started_utc = time.strftime("%Y-%m-%dT%H:%M:%SZ", time.gmtime(started))
    head = subprocess.check_output(["git", "rev-parse", "HEAD"], cwd=WORK, text=True).strip()
    branch = subprocess.check_output(["git", "branch", "--show-current"], cwd=WORK, text=True).strip()
    tool_sha = sha(TOOL)
    if tool_sha != "d1d9c26a539f54fe839d2aa7760bf1ac1dd76a30b26e2c9684bebf2900038fcf":
        raise SystemExit(f"UNEXPECTED LEAN BINARY SHA {tool_sha}")
    version = subprocess.check_output([str(TOOL), "--version"], text=True).strip()
    if "version 4.35.0," not in version:
        raise SystemExit(f"UNEXPECTED LEAN VERSION {version}")

    new_entry = {"module": MODULE, "source": SRC, "object": OBJ / (MODULE + ".olean")}
    before = state(INHERITED + [new_entry])
    source_before = sha(SRC)
    source_text = SRC.read_text()
    forbidden_hits = [
        {"line": i + 1, "text": line}
        for i, line in enumerate(source_text.splitlines())
        if FORBIDDEN.search(line)
    ]
    # The source must not contain proof-escape tokens; comments/docstrings are
    # also censused literally so root sees the exact evidence.
    if forbidden_hits:
        print("FORBIDDEN SOURCE TOKENS", forbidden_hits, file=sys.stderr)
        sys.exit(3)

    env = os.environ.copy()
    env.pop("LEAN_SYSROOT", None)
    env.pop("LEAN_SRC_PATH", None)
    lean_path = ":".join([str(OBJ), str(INHERITED_PREFIX), str(BASE / "lib" / "lean")] + [str(p) for p in OLD_DIRS])
    env["LEAN_PATH"] = lean_path
    cmd = [
        str(TOOL),
        "-DautoImplicit=false",
        "-DmaxHeartbeats=8000000",
        f"--root={ROOT}",
        str(SRC),
        "-o",
        str(OBJ / (MODULE + ".olean")),
    ]
    t0 = time.time()
    pr = subprocess.run(cmd, cwd=ROOT, env=env, text=True, capture_output=True)
    seconds = time.time() - t0
    log = pr.stdout + pr.stderr
    (EVID / "compile.log").write_text(log)
    after = state(INHERITED + [new_entry])
    source_after = sha(SRC)
    if source_before != source_after:
        raise SystemExit("SOURCE CHANGED DURING COMPILE")
    if pr.returncode != 0 or "error" in log or "sorry" in log:
        (EVID / "verification.json").write_text(json.dumps({
            "status": "COMPILE_FAILED",
            "command": cmd,
            "lean_path": lean_path,
            "exit_code": pr.returncode,
            "diagnostics": log,
            "source_sha256_before": source_before,
            "source_sha256_after": source_after,
        }, indent=2) + "\n")
        print(log)
        sys.exit(1)

    # ---- owned census / axiom audit on the freshly built object ----
    audit = (ROOT / "dev" / "AllOwned.lean").read_text()
    t1 = time.time()
    ar = subprocess.run([str(TOOL), "--stdin"], input=audit, cwd=ROOT, env=env,
                        text=True, capture_output=True)
    audit_seconds = time.time() - t1
    alog = ar.stdout + ar.stderr
    (EVID / "all-owned.log").write_text(alog)
    (EVID / "axioms.txt").write_text("\n".join(
        l for l in alog.splitlines() if l.startswith("'") or "depends on axioms" in l) + "\n")
    decls = []
    loads = []
    coverage = None
    for line in alog.splitlines():
        if line.startswith("DECL\t"):
            parts = line.split("\t")
            decls.append({"name": parts[1], "internal": parts[2] == "true",
                          "private": parts[3] == "true", "axioms": parts[4]})
        elif line.startswith("LOAD\t"):
            parts = line.split("\t", 2)
            loads.append({"module": parts[1], "olean": parts[2]})
        elif line.startswith("COVERAGE\t"):
            coverage = [int(x) for x in line.split("\t")[1:]]
    if ar.returncode != 0:
        raise SystemExit("AXIOM AUDIT FAILED\n" + alog)
    if coverage is None or coverage[0] != coverage[1] or coverage[0] != len(decls):
        raise SystemExit(f"COVERAGE MISMATCH {coverage} {len(decls)}")
    for d in decls:
        axs = d["axioms"].strip("[]").split(",")
        axs = [a.strip() for a in axs if a.strip()]
        if not set(axs).issubset(set(ALLOWED_AXIOMS)):
            raise SystemExit(f"BAD AXIOMS {d}")
    if any(("sorryAx" in l) or ("Rejected" in l) for l in alog.splitlines()):
        raise SystemExit("SORRY/AXIOM REJECTION IN AUDIT")
    loaded = []
    for item in loads:
        p = pathlib.Path(item["olean"])
        loaded.append({"module": item["module"], "olean": item["olean"],
                       "olean_sha256": sha(p) if p.exists() else None})
    (EVID / "actual-loader.json").write_text(json.dumps(loaded, indent=2) + "\n")

    inherited_binding = []
    accepted_mismatches = []
    for e in INHERITED:
        b = before[e["module"]]
        a = after[e["module"]]
        entry = {
            "module": e["module"],
            "role": e["role"],
            "receipt": e["receipt"],
            "source": b["source"],
            "source_sha256_before": b["source_sha256"],
            "source_sha256_after": a["source_sha256"],
            "source_unchanged": b["source_sha256"] == a["source_sha256"],
            "main": b["main"],
            "main_sha256_before": b["main_sha256"],
            "main_sha256_after": a["main_sha256"],
            "main_unchanged": b["main_sha256"] == a["main_sha256"],
            "family_after": a["family"],
            "accepted_source_sha256": e["accepted_source_sha256"],
            "accepted_object_sha256": e["accepted_object_sha256"],
        }
        if e["accepted_source_sha256"] and b["source_sha256"] != e["accepted_source_sha256"]:
            accepted_mismatches.append({"module": e["module"], "kind": "source",
                                        "actual": b["source_sha256"],
                                        "accepted": e["accepted_source_sha256"]})
        if e["accepted_object_sha256"] and b["main_sha256"] != e["accepted_object_sha256"]:
            accepted_mismatches.append({"module": e["module"], "kind": "object",
                                        "actual": b["main_sha256"],
                                        "accepted": e["accepted_object_sha256"]})
        inherited_binding.append(entry)
    new_binding = {
        "module": MODULE,
        "role": "NEW_ACTUAL_SOURCE",
        "source": str(SRC),
        "source_sha256_before": before[MODULE]["source_sha256"],
        "source_sha256_after": after[MODULE]["source_sha256"],
        "source_unchanged": source_before == source_after,
        "main": str(OBJ / (MODULE + ".olean")),
        "main_sha256": after[MODULE]["main_sha256"],
        "family_after": after[MODULE]["family"],
        "module_imports": [l.strip().removeprefix("import ").strip()
                           for l in source_text.splitlines() if l.strip().startswith("import ")],
    }
    (EVID / "selected-source-main-native.json").write_text(json.dumps({
        "inherited": inherited_binding,
        "new": new_binding,
        "accepted_mismatches": accepted_mismatches,
        "ds013_object_selection": {
            "selected": "DS013 completion_02 / FINAL frozen one-source object",
            "frozen_source": str(FROZEN_DS013_DIR / "EndCenterControl.olean"),
            "fresh_copy": str(INHERITED_PREFIX / "EndCenterControl.olean"),
            "sha256": FROZEN_DS013_OLEAN_SHA256,
            "matches_final_freeze": True,
            "provided_old_lean_path_object": str(PROVIDED_DS013_PEER_OLEAN),
            "provided_old_lean_path_sha256": peer_sha_before,
            "provided_old_lean_path_size": peer_stat.st_size if peer_stat else None,
            "provided_old_lean_path_mtime_utc": time.strftime(
                "%Y-%m-%dT%H:%M:%SZ", time.gmtime(peer_stat.st_mtime)) if peer_stat else None,
            "provided_object_matches_final_freeze": peer_sha_before == FROZEN_DS013_OLEAN_SHA256,
            "same_frozen_source_sha256": before["EndCenterControl"]["source_sha256"],
            "resolution": "provenance drift observed (not a Lean load/version conflict); exact FINAL object fresh-copied into own prefix and used; old peer object never modified",
        },
    }, indent=2) + "\n")

    warn_lines = [l for l in log.splitlines() if "warning:" in l]
    err_lines = [l for l in log.splitlines() if "error:" in l]

    report = {
        "schema": "DS019_AUTHOR_VERIFICATION_V1",
        "status": "AUTHOR_KERNEL_PASS_PENDING_PEER" if not accepted_mismatches else "ACCEPTED_BINDING_MISMATCH",
        "task": TASK,
        "author_verification_not_peer_acceptance": True,
        "peer_review_complete": False,
        "root_integration_complete": False,
        "full_theorem_completion": False,
        "worktree": str(ROOT),
        "branch": branch,
        "source_commit": head,
        "started_utc": started_utc,
        "finished_utc": time.strftime("%Y-%m-%dT%H:%M:%SZ", time.gmtime()),
        "tool": {
            "path": str(TOOL),
            "sha256": tool_sha,
            "version": version,
        },
        "compile": {
            "actual_full_source_compile": True,
            "target_prefix": str(OBJ),
            "target_prefix_initially_empty": True,
            "command": cmd,
            "cwd": str(ROOT),
            "lean_path": lean_path,
            "exit_code": pr.returncode,
            "seconds": round(seconds, 3),
            "error_count": len(err_lines),
            "warning_count": len(warn_lines),
            "diagnostics": log,
            "log": str(EVID / "compile.log"),
            "log_sha256": sha(EVID / "compile.log"),
        },
        "source": {
            "path": str(SRC),
            "sha256_before": source_before,
            "sha256_after": source_after,
            "unchanged_through_gate": source_before == source_after,
            "lines": len(source_text.splitlines()),
            "forbidden_token_hits": forbidden_hits,
        },
        "imports": [l.strip().removeprefix("import ").strip()
                    for l in source_text.splitlines() if l.strip().startswith("import ")],
        "new_target_family": after[MODULE]["family"],
        "inherited_binding": inherited_binding,
        "accepted_binding_mismatches": accepted_mismatches,
        "loaded_module_count": len(loaded),
        "all_owned_count": len(decls),
        "coverage": coverage,
        "declarations": decls,
        "allowed_axioms": ALLOWED_AXIOMS,
        "axiom_audit_exit": ar.returncode,
        "axiom_audit_seconds": round(audit_seconds, 3),
        "axiom_audit_log": str(EVID / "all-owned.log"),
        "axiom_audit_log_sha256": sha(EVID / "all-owned.log"),
        "no_sorry_admit_axiom_unsafe_partial_in_new_source": not forbidden_hits,
        "dependency_scope": "Pinned DS013 actual cache + accepted CX original-center-compression integration cache + DS010/bounded-move/fresh-centered-bank old LEAN_PATH; read only, unmodified.",
        "old_lean_path": [str(p) for p in OLD_DIRS],
        "ds013_object_selection": {
            "selected_frozen_copy": str(INHERITED_PREFIX / "EndCenterControl.olean"),
            "selected_sha256": FROZEN_DS013_OLEAN_SHA256,
            "provided_peer_sha256": peer_sha_before,
            "provided_peer_matches_final_freeze": peer_sha_before == FROZEN_DS013_OLEAN_SHA256,
        },
    }
    (EVID / "verification.json").write_text(json.dumps(report, indent=2) + "\n")
    (EVID / "SOURCE_FREEZE.json").write_text(json.dumps({
        "module": MODULE,
        "source": str(SRC),
        "source_sha256": source_after,
        "source_lines": len(source_text.splitlines()),
        "frozen_after_compile": True,
        "imports": report["imports"],
        "target_prefix": str(OBJ),
        "target_prefix_initially_empty": True,
        "author_gate_not_peer_acceptance": True,
    }, indent=2) + "\n")
    (EVID / "all-owned.json").write_text(json.dumps({
        "stored": coverage[0],
        "indexed": coverage[1],
        "declarations": decls,
    }, indent=2) + "\n")
    print(json.dumps({
        "status": report["status"],
        "source_sha256": source_after,
        "loaded_modules": len(loaded),
        "all_owned": len(decls),
        "accepted_mismatches": accepted_mismatches,
        "error_count": len(err_lines),
        "warning_count": len(warn_lines),
        "objects": after[MODULE]["family"],
    }, indent=2))
    if accepted_mismatches:
        sys.exit(4)


if __name__ == "__main__":
    main()
