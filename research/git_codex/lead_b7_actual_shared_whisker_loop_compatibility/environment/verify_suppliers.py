"""Bind first-resolved local Lean objects to accepted Git sources and build receipts."""
import hashlib
import json
from pathlib import Path
import subprocess

scope = Path(__file__).resolve().parent.parent
worktree = scope.parents[2]
trees = worktree.parent
environment = json.loads((scope / "environment/environment.json").read_text())
accepted = [
    (worktree, "lead_b7_actual_positive_face_based_presentation",
     "7539e1c17cb0ef542393c09edb866de227e3e128", {
        "B7ActualBasedPresentation": "001",
        "B7BasedLeftRetraction": "001",
        "B7BasedRoofCocone": "001",
        "B7BasedBandGroups": "001",
        "B7BasedVerticalPaths": "001",
        "B7BasedRoofGroupoids": "001",
     }),
    (worktree, "lead_b7_actual_positive_face_two_object_cover",
     "9cef962406cb583a9b8ac10e7370fc6618b19a9a", {
        "B7OriginalPositiveFaceCover": "001",
        "B7PositiveFaceSelectedObjects": "001",
        "B7PositiveFaceGroupoid": "001",
        "B7PositiveFaceMotion": "001",
        "B7OutsideBasePaths": "001",
     }),
    (worktree, "lead_b7_actual_positive_root_face_adjunction",
     "a134b0dcbccc8e5d50dbeab752b2fb70f743e482", {"B7RoofPositiveFaceAdjunction": "001"}),
    (worktree, "lead_b7_root_complement_roof",
     "5bea4b68bf270e256396b5906d88d913d9f53695", {"B7ActualRoofRead": "001"}),
    (trees / "integration", "lead_b7_actual_vertical_end_relation",
     "0c0f66d2f2950e19ed30c5c0bec73183980addfc",
     {"B7VerticalEndRelation": "001", "B7VerticalEndGeometry": "003"}),
    (worktree, "lead_b7_roof_vankampen_cover",
     "9b27dbec5548e2fa9de064e187ace06338c6e5a4", {"B7RoofVanKampen": "001"}),
    (worktree, "lead_b7_roof_actual_left_port_longitude",
     "ce2ec4149ea7a8605a2bb088397b530860442077", {"B7ActualParentLongitude": "001"}),
    (trees / "codex-2", "lead_b7_actual_restricted_roof_annular_access",
     "feb7fd0eaf3db3625038f0e77fedc2b4bae4e542", {
        "B7AnnularOldRadial": "001",
        "B7AnnularRoofComparison": "001",
        "B7AnnularLegs": "001",
        "B7AnnularRootPaths": "001",
     }),
]

def digest(path):
    return hashlib.sha256(Path(path).read_bytes()).hexdigest()

paths = [Path(path) for path in environment["LEAN_PATH"].split(":")]
lean = Path(environment["lean"])
bindings = []
for provider, directory, commit, modules in accepted:
    provider_scope = provider / "research/git_codex" / directory
    for module, attempt in modules.items():
        source = provider_scope / "source" / f"{module}.lean"
        accepted_source = subprocess.check_output(
            ["git", "show", f"{commit}:{source.relative_to(provider)}"], cwd=worktree)
        source_hash = digest(source)
        assert hashlib.sha256(accepted_source).hexdigest() == source_hash, module
        obj = next(path / f"{module}.olean" for path in paths if (path / f"{module}.olean").is_file())
        assert obj.resolve() == (provider_scope / "objects" / f"{module}.olean").resolve(), obj
        receipt_file = provider_scope / "build" / f"{module}-{attempt}.json"
        receipt = json.loads(receipt_file.read_text())
        assert receipt["module"] == module and receipt["exit_code"] == 0
        assert receipt["watchdog_kill"] is None
        assert receipt["source_sha256"] == receipt["source_sha256_after"] == source_hash
        assert digest(receipt["source_snapshot"]) == receipt["source_snapshot_sha256"] == source_hash
        assert digest(receipt["log_path"]) == receipt["log_sha256"]
        assert Path(receipt["olean_path"]).resolve() == obj.resolve()
        obj_hash = digest(obj)
        assert obj_hash == receipt["olean_sha256"]
        bindings.append({
            "module": module,
            "accepted_revision": commit,
            "object": str(obj),
            "object_sha256": obj_hash,
            "source": str(source),
            "source_sha256": source_hash,
            "receipt": str(receipt_file),
            "receipt_sha256": digest(receipt_file),
        })

version = subprocess.check_output([str(lean), "--version"], text=True).strip()
assert "version 4.35.0" in version
manifest = {
    "author_base": subprocess.check_output(["git", "rev-parse", "HEAD"], cwd=worktree, text=True).strip(),
    "lean": str(lean),
    "lean_version": version,
    "lean_sha256": digest(lean),
    "suppliers": bindings,
}
assert manifest["author_base"] == "1e4fdfe01184fde1e0866fde113917d894a7ab5a"
(scope / "environment/supplier-bindings.json").write_text(json.dumps(manifest, indent=2) + "\n")
print(f"Verified {len(bindings)} accepted module sources and first-resolved objects.")
