#!/usr/bin/env python3
"""Bind the frozen B2S objects and build a collision-free local search path."""
import hashlib
import json
from pathlib import Path
import subprocess

root = Path(__file__).resolve().parents[1]
worktrees = root.parents[3]
author = worktrees / "codex/research/git_codex/lead_h2_b2_spike"
frozen = "1cca3d4883e41301dd4d890642d01b614a230ac2"
original_env = author / "environment/environment.json"
config = json.loads(original_env.read_text())
supplier_path = [Path(path) for path in config["LEAN_PATH"].split(":")]
canonical, = (path for path in supplier_path if path.name == "union_r2")
overlay = root / "supplier-objects"
core = Path(config["lean"]).parents[1] / "lib/lean"
packages = ("Aesop", "Batteries", "Cache", "ClassifyingBundles", "DifferentialGeometry",
            "ImportGraph", "LeanSearchClient", "Mathlib", "Plausible", "Poincare4D",
            "PoincareLib", "ProofWidgets", "Qq")


def digest(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


def link(dest, source):
    if not dest.is_symlink():
        dest.symlink_to(source)
    assert dest.resolve(strict=True) == source.resolve(strict=True)


def overlay_objects():
    overlay.mkdir(exist_ok=True)
    for name in packages:
        assert not (core / name).exists()
        link(overlay / name, canonical / name)
    selected = {}
    for supplier in supplier_path:
        for obj in sorted(supplier.glob("*.olean")):
            if not (core / obj.name).is_file():
                previous = selected.setdefault(obj.name, obj)
                assert previous.resolve() == obj.resolve(), (previous, obj)
    for name, obj in selected.items():
        link(overlay / name, obj)
        for path in (obj.with_suffix(".ir"), obj.with_name(name + ".private"),
                     obj.with_name(name + ".server")):
            if path.is_file():
                link(overlay / path.name, path)


def pin_receipt(name, source, receipt, obj, commit=None):
    record = json.loads(receipt.read_text())
    assert record["exit_code"] == 0 and digest(source) == record["source_sha256"]
    obj_hash = digest(obj)
    if "olean_sha256" in record:
        assert record["olean_sha256"] == obj_hash
    assert (overlay / f"{name}.olean").resolve(strict=True) == obj.resolve(strict=True)
    snapshot = receipt.with_suffix(".source.lean.txt")
    if snapshot.is_file():
        assert source.read_bytes() == snapshot.read_bytes()
    if commit:
        rel = f"research/git_codex/{source.parents[1].name}/source/{source.name}"
        accepted = subprocess.check_output(["git", "-C", worktrees / "integration",
                                            "show", f"{commit}:{rel}"])
        assert accepted == source.read_bytes()
    item = {"module": name, "source": str(source), "source_sha256": digest(source),
            "olean": str(overlay / f"{name}.olean"), "olean_sha256": obj_hash,
            "resolved_olean": str(obj.resolve()), "receipt": str(receipt),
            "receipt_sha256": digest(receipt), "integration_sha": commit}
    if snapshot.is_file():
        item.update(source_snapshot=str(snapshot), source_snapshot_sha256=digest(snapshot))
    return item


def pin_project(project, name, attempt, commit=None):
    return pin_receipt(name, project / "source" / f"{name}.lean",
                       project / "build" / f"{name}-{attempt:03}.json",
                       project / "objects" / f"{name}.olean", commit)


def main():
    overlay_objects()
    bindings = [pin_project(author, n, i, frozen) for n, i in
                (("B2SData", 3), ("B2SLocalStatements", 2), ("B2SStatements", 1))]
    geometry = worktrees / "codex-4/research/git_codex/lead_section10_skeleton"
    bindings.append(pin_project(geometry, "Section10Geometry", 3,
                                "3b34dbe3055959872347da4d83523d38e527dcdf"))
    export = worktrees / "claude-q/research/git_claude/lead_h2_export_r5"
    bindings.append(pin_project(export, "H2R5TargetR21", 1))
    swap = worktrees / "codex/research/git_codex/native_relative_critical_swap"
    n = "OriginalNativeRelativeSwap"
    bindings.append(pin_receipt(n, swap / f"{n}.lean", swap / "build" / f"{n}-002.json",
                                swap / "objects" / f"{n}.olean"))
    prior = json.loads((root.parent / "lead_h2_manifold_curve_avoidance/environment/ORIGINAL-BINDINGS.json").read_text())
    mathlib = Path(next(b["source"] for b in prior["shared_mathlib_bindings"]
                       if b["module"] == "Mathlib.MeasureTheory.Function.Jacobian")).parents[3]
    pinned_mathlib = "56a005855ea17e0b0958f73ec801ae140b0a1679"
    assert subprocess.check_output(["git", "-C", mathlib, "rev-parse", "HEAD"],
                                   text=True).strip() == pinned_mathlib
    shared = []
    for suffix in ("Geometry.Manifold.VectorBundle.ContMDiffSection",
                   "Geometry.Manifold.MFDeriv.SpecificFunctions", "Topology.UnitInterval"):
        path = "Mathlib/" + suffix.replace(".", "/")
        src, obj = mathlib / (path + ".lean"), overlay / (path + ".olean")
        shared.append({"module": "Mathlib." + suffix, "source": str(src),
                       "source_sha256": digest(src), "olean": str(obj),
                       "olean_sha256": digest(obj), "resolved_olean": str(obj.resolve())})
    env = {"lean": config["lean"], "max_seconds": 240, "max_rss_gb": 8,
           "LEAN_PATH": f"{root / 'objects'}:{overlay}"}
    manifest = {"author_environments": [{"path": str(original_env), "sha256": digest(original_env)}],
                "frozen_integration": frozen, "canonical_union": str(canonical),
                "mathlib_git_sha": pinned_mathlib, "bindings": bindings,
                "shared_mathlib_bindings": shared, "shared_dg_bindings": []}
    for name, data in (("environment.json", env), ("ORIGINAL-BINDINGS.json", manifest)):
        (root / "environment" / name).write_text(json.dumps(data, indent=2) + "\n")
    print("Verified frozen B2S declarations, actual RelTriad and pinned library bindings")


if __name__ == "__main__":
    main()
