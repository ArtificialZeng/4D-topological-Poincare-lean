#!/usr/bin/env python3
"""Resolve the accepted source and successful object receipt for each direct supplier."""
import hashlib
import json
from pathlib import Path
import subprocess

root = Path(__file__).resolve().parents[1]
integration = root.parents[2].parent / "integration"
config = json.loads((root / "environment/environment.json").read_text())
search = [Path(p) for p in config["LEAN_PATH"].split(":")]
groups = {
    "lead_casson_actual_unary_shell_bicollar": ("ActualUnaryShellRadialGuard",),
    "lead_casson_actual_whitehead_lifted_longitude": (
        "ActualWhiteheadLiftedTube", "ActualWhiteheadPrototypeExterior"),
    "lead_casson_actual_whitehead_exterior_cover": ("ActualWhiteheadExteriorCoverDomain",),
    "lead_casson_actual_branch_neighborhood_contraction": (
        "ActualBranchNeighborhoodContraction", "ActualBranchNeighborhoodContractionAudit"),
    "lead_casson_actual_multichild_inner_peripheral": (
        "ActualMultiChildShellSets", "ActualMultiChildShellHost"),
    "lead_casson_actual_end_punctured_neighborhoods": ("ActualEndStandardTubeBasis",),
}


def digest(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


def git(*args):
    return subprocess.check_output(["git", "-C", str(integration), *args])


rows = []
for scope, modules in groups.items():
    owner = integration / "research/git_codex" / scope
    for module in modules:
        source = owner / "source" / f"{module}.lean"
        rel = source.relative_to(integration)
        commit = git("log", "-1", "--format=%H", "--", str(rel)).decode().strip()
        assert git("show", f"{commit}:{rel}") == source.read_bytes(), module
        obj = owner / "objects" / f"{module}.olean"
        candidates = [p / obj.name for p in search if (p / obj.name).is_file()]
        assert candidates == [obj], (module, candidates, obj)
        source_hash, obj_hash = digest(source), digest(obj)
        for receipt_path in sorted((owner / "build").glob(f"{module}-*.json"), reverse=True):
            receipt = json.loads(receipt_path.read_text())
            if (receipt["exit_code"] == 0 and receipt["source_sha256"] == source_hash
                    and receipt.get("olean_sha256") == obj_hash):
                break
        else:
            raise RuntimeError(f"No successful source/object receipt for {module}")
        stem = receipt_path.with_suffix("")
        snapshot = stem.with_suffix(".source.lean.txt")
        log = stem.with_suffix(".log")
        assert source_hash == receipt["source_sha256_after"] == digest(snapshot)
        assert receipt["log_sha256"] == digest(log)
        assert str(obj) == receipt["command"][-1]
        assert receipt["command"][0] == config["lean"]
        assert "-DmaxHeartbeats=8000000" in receipt["command"]
        assert receipt["mode"] == "official" and receipt["guard"] is None
        assert 0 < receipt["elapsed_seconds"] <= 240
        assert 0 < receipt["peak_rss_bytes"] <= 8 * 1024**3
        rows.append({
            "module": module, "commit": commit, "commit_path": str(rel),
            "source": str(source), "source_sha256": source_hash,
            "snapshot": str(snapshot), "snapshot_sha256": digest(snapshot),
            "receipt": str(receipt_path), "receipt_sha256": digest(receipt_path),
            "log": str(log), "log_sha256": digest(log),
            "object": str(obj), "object_sha256": obj_hash,
        })
        print(module, commit, receipt_path.name, source_hash, obj_hash)

path = root / "environment/ORIGINAL-BINDINGS.json"
record = json.dumps(rows, indent=2) + "\n"
if not path.exists():
    path.write_text(record)
else:
    assert path.read_text() == record, "Original bindings changed"
