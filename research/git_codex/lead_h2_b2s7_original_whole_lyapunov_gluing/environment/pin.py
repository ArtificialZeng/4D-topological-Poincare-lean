#!/usr/bin/env python3
"""Verify the checked-out suppliers against their integrated blobs and build receipts."""
import hashlib
import json
from pathlib import Path
import subprocess
import sys

root = Path(__file__).resolve().parents[1]
worktree = root.parents[2]
worktrees = worktree.parent
config = json.loads((root / "environment/environment.json").read_text())
paths = [Path(p) for p in config["LEAN_PATH"].split(":")]
lower = worktrees / "codex-3/research/git_codex/lead_h2_b2s7_original_lower_lyapunov_piece"
upper = root.parent / "lead_h2_b2s7_original_upper_lyapunov_piece"
central = root.parent / "lead_h2_b2s7_original_central_lyapunov_gap"
ascent = lower.parent / "lead_h2_b2s7_original_common_height_ascent"
transit = worktrees / "integration/research/git_codex/lead_h2_b2s7_original_modified_flow_capture"

def sha(data):
    return hashlib.sha256(data).hexdigest()

def digest(p):
    return sha(Path(p).read_bytes())

def git(*args):
    return subprocess.check_output(["git", "-C", str(worktree), *args])

def selected(module, expected):
    suffix = Path(*module.split(".")).with_suffix(".olean")
    hits = [p / suffix for p in paths if (p / suffix).is_file()]
    assert hits and digest(hits[0]) == expected, (module, str(hits[0]) if hits else None)
    return {
        "selected_object": str(hits[0]), "olean_sha256": expected,
        "other_providers": [{"path": str(p), "sha256": digest(p)} for p in hits[1:]],
    }

def bind(scope, rev, module):
    git_path = f"research/git_codex/{scope.name}/source/{module}.lean"
    commit = git("rev-parse", rev).decode().strip()
    source = scope / "source" / (module + ".lean")
    source_hash = digest(source)
    assert sha(git("show", f"{commit}:{git_path}")) == source_hash, source
    real_object = scope / "objects" / (module + ".olean")
    object_hash = digest(real_object)
    for receipt in sorted((scope / "build").glob(module + "-*.json"), reverse=True):
        r = json.loads(receipt.read_text())
        if (r["exit_code"], r["source_sha256"], r.get("olean_sha256")) != (0, source_hash, object_hash):
            continue
        assert r["source_sha256_after"] == digest(r["source_snapshot"]) == source_hash, receipt
        assert r["watchdog_kill"] is None and r["command"][0] == config["lean"], receipt
        assert digest(r["log_path"]) == r["log_sha256"], receipt
        return {
            "module": module, "source": str(source), "source_sha256": source_hash,
            "commit": commit, "commit_path": git_path,
            "receipt": str(receipt), "receipt_sha256": digest(receipt),
            **selected(module, object_hash),
        }
    raise AssertionError((module, "no official source and object receipt"))

groups = [
    (lower, "20261e6692", ("B2SLowerPieceOrbit", "B2SLowerPieceRates", "B2SLowerPieceCutoff",
        "B2SLowerLyapunovPiece", "B2SLowerLyapunovConsumer", "B2SLowerCentralAscent",
        "B2SLowerRegularAscent"), "ORIGINAL-BINDINGS.json"),
    (upper, "25a9c0b775", ("B2SUpperLyapunovTarget", "B2SUpperLyapunovCore",
        "B2SUpperLyapunovGeometry", "B2SUpperLyapunovRates", "B2SUpperLyapunovDirection",
        "B2SUpperLyapunovPiece", "B2SUpperLyapunovSupport"), "supplier-bindings.json"),
    (central, "450d8d226a", ("B2SCentralLyapunovTarget", "B2SCentralLyapunovRates",
        "B2SCentralLyapunovRoom", "B2SCentralLyapunov"), "supplier-bindings.json"),
    (ascent, "35a2c695e5", ("B2SReferenceTransverseAscent", "B2SOriginalAscentKernel",
        "B2SOriginalAscentRates", "B2SOriginalCommonHeightAscent"), "ORIGINAL-BINDINGS.json"),
    (transit, "16f684fd05", ("B2SOriginalModifiedHeightCollars",
        "B2SOriginalModifiedFlowQuantitative", "B2SOriginalModifiedFlowComparison",
        "B2SOriginalModifiedFlowDeparture", "B2SOriginalModifiedFlowCapture"), "supplier-bindings.json"),
]
direct = [bind(scope, rev, m) for scope, rev, modules, _ in groups for m in modules]
manifests = []
for scope, rev, _, name in groups:
    local = scope / "environment" / name
    rel = f"research/git_codex/{scope.name}/environment/{name}"
    assert sha(git("show", f"{rev}:{rel}")) == digest(local), local
    manifests.append({"file": str(local), "sha256": digest(local), "revision": rev})

upper_manifest = upper / "environment/supplier-bindings.json"
assert upper_manifest.read_bytes() == subprocess.check_output(
    [sys.executable, str(upper / "environment/pin.py")]), upper_manifest
accepted = json.loads(upper_manifest.read_text())
shared = [{"module": row["module"], "source_sha256": row["source_sha256"],
           **selected(row["module"], row["olean_sha256"])}
          for row in accepted["suppliers"]]
capture = json.loads((transit / "environment/supplier-bindings.json").read_text())
flow = []
for row in capture["direct_selected_sources"]:
    if isinstance(row["source"], dict):
        src = row["source"]
        obj_hash = row["object"]["sha256"]
        if "receipt" in row:
            assert digest(row["receipt"]["path"]) == row["receipt"]["sha256"], row["module"]
        if "revision" in row:
            assert sha(git("show", row["revision"] + ":" + row["git_path"])) == src["sha256"]
    else:
        src = {"path": row["source"], "sha256": row["source_sha256"]}
        obj_hash = row["olean_sha256"]
        assert digest(row["receipt"]) == row["receipt_sha256"], row["module"]
    assert digest(src["path"]) == src["sha256"], src
    flow.append({"module": row["module"], "source": src, **selected(row["module"], obj_hash)})
print(json.dumps({"direct": direct, "shared_original": shared, "flow_imports": flow,
                  "integrated_manifests": manifests}, indent=2))
