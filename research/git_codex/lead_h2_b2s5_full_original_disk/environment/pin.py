#!/usr/bin/env python3
"""Check the author receipts and expose each supplier under one module path."""
from datetime import datetime
import hashlib
import json
from pathlib import Path
import subprocess

ROOT = Path(__file__).resolve().parents[1]
WORKTREES = ROOT.parents[3]
PROJECTS = Path("research/git_codex")
INTEGRATION = WORKTREES / "integration"
INTERIOR = WORKTREES / "codex-b7-smooth-collar" / PROJECTS / "lead_h2_manifold_interior_rank"
AVOIDANCE = ROOT.parent / "lead_h2_manifold_curve_avoidance"
RADIAL = ROOT.parent / "lead_h2_general_radial_source"
OVERLAY = ROOT / "supplier-objects"
AVOIDANCE_COMMIT = "5f51a91431e41792a4ce9585828693bb56793181"
ATLAS_COMMIT = "5e01cc0804"
RADIAL_COMMIT = "daaf2eb7b369b0146b8498af31e7871ba5753d8f"
FROZEN_COMMIT = "1cca3d4883e41301dd4d890642d01b614a230ac2"

RENAMES = {
    "B2SManifoldRankTarget": ("B2SInteriorManifoldRankTarget", 2),
    "B2SManifoldCircleTube": ("B2SInteriorManifoldCircleTube", 4),
    "B2SManifoldRank": ("B2SInteriorManifoldRank", 2),
    "B2SManifoldRankConsumer": ("B2SInteriorManifoldRankConsumer", 2),
}
PACKAGES = (
    "Aesop", "Batteries", "Cache", "ClassifyingBundles", "DifferentialGeometry",
    "ImportGraph", "LeanSearchClient", "Mathlib", "Plausible", "Poincare4D",
    "PoincareLib", "ProofWidgets", "Qq",
)


def digest(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


def load(path):
    return json.loads(path.read_text())


def git_source(commit, project, path):
    relative = PROJECTS / project / "source" / path.name
    return subprocess.check_output(["git", "-C", INTEGRATION, "show", f"{commit}:{relative}"])


def authored(name, project, attempt, commit=None):
    source = project / "source" / f"{name}.lean"
    object_path = project / "objects" / f"{name}.olean"
    receipt = project / "build" / f"{name}-{attempt:03}.json"
    snapshot = receipt.with_suffix(".source.lean.txt")
    log = receipt.with_suffix(".log")
    result = load(receipt)
    assert result["exit_code"] == 0 and not result.get("probe", False), receipt
    assert result["watchdog_kill"] is None and result["peak_rss_kb"] <= 8 * 1024 ** 2, receipt
    elapsed = datetime.fromisoformat(result["finished_at"]) - datetime.fromisoformat(result["started_at"])
    assert elapsed.total_seconds() <= 240 and "-DmaxHeartbeats=8000000" in result["command"], receipt
    assert digest(source) == result["source_sha256"] == result["source_sha256_after"] == digest(snapshot)
    assert digest(object_path) == result["olean_sha256"] and digest(log) == result["log_sha256"], receipt
    if commit:
        assert source.read_bytes() == git_source(commit, project.name, source), source
    binding = {"module": name}
    for label, p in (("source", source), ("olean", object_path), ("receipt", receipt),
                     ("source_snapshot", snapshot), ("log", log)):
        binding[label] = str(p)
        binding[label + "_sha256"] = digest(p)
    if commit:
        binding["integration_sha"] = commit
    return binding


def bind_interior_sources():
    owners = [authored(name, INTERIOR, attempt) for name, (_, attempt) in RENAMES.items()]
    audit = authored("B2SManifoldRankAudit", INTERIOR, 2)
    mapping = []
    for owner in owners:
        original = owner["module"]
        alias, _ = RENAMES[original]
        changes = {}
        source = Path(owner["source"]).read_bytes()
        lines = []
        for line in source.splitlines(keepends=True):
            if line.startswith(b"import "):
                old = line.split()[1].decode()
                if old in RENAMES:
                    new = RENAMES[old][0]
                    changes[old] = new
                    line = line.replace(old.encode(), new.encode(), 1)
            lines.append(line)
        local = ROOT / "source" / f"{alias}.lean"
        new_source = b"".join(lines)
        if not local.exists():
            local.write_bytes(new_source)
        assert local.read_bytes() == new_source, local
        mapping.append({"original": owner, "new_module": alias, "new_source": str(local),
                        "new_source_sha256": digest(local), "import_changes": changes})
    return mapping, audit


def link(path, supplier):
    if not path.is_symlink():
        path.symlink_to(supplier)
    assert path.resolve(strict=True) == supplier.resolve(strict=True), path


def build_overlay(configs):
    candidates = list(dict.fromkeys(Path(p) for c in configs for p in c["LEAN_PATH"].split(":")))
    canonical, = (p for p in candidates if p.name == "union_r2")
    candidates.remove(INTERIOR / "objects")
    core = Path(configs[0]["lean"]).parents[1] / "lib" / "lean"
    OVERLAY.mkdir(exist_ok=True)
    for name in PACKAGES:
        assert not (core / name).exists(), name
        link(OVERLAY / name, canonical / name)
    suppliers = {}
    for directory in candidates:
        for supplier in sorted(directory.glob("*.olean")):
            name = supplier.name
            if (core / name).is_file():
                continue
            previous = suppliers.setdefault(name, supplier)
            assert previous.resolve() == supplier.resolve(), (previous, supplier)
    for name, supplier in suppliers.items():
        link(OVERLAY / name, supplier)
        for extension in (".private", ".server"):
            sidecar = supplier.with_name(name + extension)
            if sidecar.is_file():
                link(OVERLAY / sidecar.name, sidecar)
        ir = supplier.with_suffix(".ir")
        if ir.is_file():
            link(OVERLAY / ir.name, ir)
    assert (OVERLAY / "B2SManifoldRankTarget.olean").resolve() == (
        WORKTREES / "codex-arc-assembly" / PROJECTS / "lead_h2_manifold_boundary_rank"
        / "objects/B2SManifoldRankTarget.olean").resolve()
    assert not (OVERLAY / "B2SManifoldRankConsumer.olean").exists()
    return canonical


def main():
    projects = (AVOIDANCE, INTERIOR, RADIAL)
    configurations = [p / "environment/environment.json" for p in projects]
    manifests = [AVOIDANCE / "environment/ORIGINAL-BINDINGS.json",
                 INTERIOR / "environment/supplier-bindings.json",
                 RADIAL / "environment/ORIGINAL-BINDINGS.json"]
    configs = [load(p) for p in configurations]
    assert len({c["lean"] for c in configs}) == 1
    renames, original_audit = bind_interior_sources()
    canonical = build_overlay(configs)
    curve, interior, radial = [load(p) for p in manifests]
    providers = {e["module"]: e for e in radial["bindings"] + curve["bindings"]}
    for name, binding in interior.items():
        if name in providers:
            assert binding["source_sha256"] == providers[name]["source_sha256"]
            assert binding["olean_sha256"] == providers[name]["olean_sha256"]
        else:
            providers[name] = dict(binding, module=name, olean=binding["resolved_olean"])

    local = providers["B2SLocalStatements"]
    assert Path(local["source"]).read_bytes() == git_source(
        FROZEN_COMMIT, "lead_h2_b2_spike", Path(local["source"]))
    for name in ("B2SManifoldCurveParameters", "B2SManifoldCurveTile", "B2SManifoldCurveIteration",
                 "B2SManifoldCurveAvoidance", "B2SManifoldCurveBoundaryRank"):
        attempt = 1 if name.endswith(("Parameters", "BoundaryRank")) else 2
        providers[name] = authored(name, AVOIDANCE, attempt, AVOIDANCE_COMMIT)
    for name in ("B2SGeneralRadialShift", "B2SGeneralRadialSource", "B2SGeneralRadialBridge"):
        attempt = 1 if name.endswith("Bridge") else 2
        providers[name] = authored(name, RADIAL, attempt, RADIAL_COMMIT)
    for name in ("B2SAtlasTarget", "B2SAtlasLocalCharts", "B2SAtlasBridge", "B2SAtlasDiskSelfFinite"):
        b = providers[name]
        assert Path(b["source"]).read_bytes() == git_source(
            ATLAS_COMMIT, "lead_h2_manifold_atlas_bridge", Path(b["source"]))

    shared = {e["module"]: e for m in (radial, curve)
              for k in ("shared_mathlib_bindings", "shared_dg_bindings") for e in m[k]}
    for entry in list(providers.values()) + list(shared.values()):
        supplier = Path(entry["olean"])
        lookup = OVERLAY / (entry["module"].replace(".", "/") + ".olean")
        assert lookup.resolve(strict=True) == supplier.resolve(strict=True), entry["module"]
        assert digest(supplier) == entry["olean_sha256"]
        assert digest(Path(entry["source"])) == entry["source_sha256"]
        if "receipt" in entry:
            assert digest(Path(entry["receipt"])) == entry["receipt_sha256"]
        entry["author_lookup_olean"] = entry["olean"]
        entry["olean"] = str(lookup)
        entry["resolved_olean"] = str(supplier.resolve(strict=True))

    environment = dict(configs[0], LEAN_PATH=f"{ROOT / 'objects'}:{OVERLAY}")
    manifest = {
        "frozen_integration_sha": FROZEN_COMMIT, "avoidance_integration_sha": AVOIDANCE_COMMIT,
        "radial_integration_sha": RADIAL_COMMIT, "canonical_union": str(canonical),
        "lean_version": curve["lean_version"], "mathlib_git_sha": curve["mathlib_git_sha"],
        "author_environments": [{"path": str(p), "sha256": digest(p)}
                                for p in configurations + manifests],
        "interior_rebinding": renames, "original_interior_audit": original_audit,
        "bindings": list(providers.values()), "shared_bindings": list(shared.values()),
    }
    for name, data in (("environment.json", environment), ("ORIGINAL-BINDINGS.json", manifest)):
        (ROOT / "environment" / name).write_text(json.dumps(data, indent=2) + "\n")
    print(f"Verified {len(providers)} receipt-bound providers and four source rebindings")


if __name__ == "__main__":
    main()
