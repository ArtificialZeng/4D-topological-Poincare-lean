#!/usr/bin/env python3
"""Bind the original Casson suppliers and the November smooth-stage closure."""
import hashlib
import json
from pathlib import Path
import re
import subprocess

root = Path(__file__).resolve().parents[1]
worktree = root.parents[2]
workspace = worktree.parent
nov_scope = workspace / "codex-desk/research/git_codex/lead_a2_nov18_smooth_stage"
whole_scope = root.parent / "lead_casson_actual_whole_child_strict_nesting"
base = json.loads((whole_scope / "environment/environment.json").read_text())
nov = json.loads((nov_scope / "environment/environment.json").read_text())
r3 = list(map(Path, base["LEAN_PATH"].split(":")[1:]))
nov_paths = list(map(Path, nov["LEAN_PATH"].split(":")))
overlay = root / "environment/imports"
overlay.mkdir(exist_ok=True)
base["LEAN_PATH"] = ":".join(map(str, [root / "objects", overlay, *r3]))
env_file = root / "environment/environment.json"
env_file.write_text(json.dumps(base, indent=2) + "\n")

def digest(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()

def object_in(module, paths):
    rel = Path(module.replace(".", "/") + ".olean")
    return next((p / rel for p in paths if (p / rel).is_file()), None)

def author_receipt(scope, name, source, obj):
    for receipt in sorted((scope / "build").glob(name + "-*.json"), reverse=True):
        data = json.loads(receipt.read_text())
        if data.get("exit_code") == 0 and data.get("olean_sha256") == digest(obj):
            assert digest(source) == data["source_sha256"] == digest(receipt.with_suffix(".source.lean.txt"))
            return receipt
    raise ValueError(f"No matching official source/object receipt for {name}: {obj}")

def git_source(commit, source):
    return subprocess.check_output(["git", "show", f"{commit}:{source.relative_to(worktree)}"], cwd=worktree)

records = {}
seen = set()
def bind(name, source, obj, receipt, alias, integrated=None):
    if integrated is not None:
        rel = source.resolve().relative_to(workspace)
        local_source = worktree.joinpath(*rel.parts[1:])
        assert source.read_bytes() == git_source(integrated, local_source)
    if alias:
        dest = overlay / (name.replace(".", "/") + ".olean")
        dest.parent.mkdir(parents=True, exist_ok=True)
        if not dest.is_symlink():
            dest.symlink_to(obj.resolve())
        assert dest.resolve() == obj.resolve()
    else:
        dest = obj
    records[name] = dict(module=name, source=str(source), source_sha256=digest(source),
                         object=str(dest), object_sha256=digest(obj),
                         receipt=str(receipt), receipt_sha256=digest(receipt),
                         integrated=integrated)

for module in ("ActualSignedCoface", "ActualWholeChildTarget", "ActualWholeChildCaps",
               "ActualWholeChildNesting", "ActualWholeChildInterior", "ActualWholeChildFiniteModel"):
    src = whole_scope / "source" / (module + ".lean")
    obj = whole_scope / "objects" / (module + ".olean")
    bind(module, src, obj, author_receipt(whole_scope, module, src, obj), True, "2d2aa02044")

allow_nov = set(nov_paths[:16])
allow_nov.add(workspace / "codex-2/research/git_codex/lead_smooth_stage_rim/objects")
def visit_nov(name):
    if name in seen:
        return
    seen.add(name)
    old = object_in(name, r3)
    author = object_in(name, nov_paths)
    if old is not None:
        if author is not None:
            assert digest(old) == digest(author), f"Canonical/author mismatch at {name}"
        return
    if author is None:
        prefix = Path(base["lean"]).parents[1] / "lib/lean"
        if object_in(name, [prefix]) is not None:
            return
    assert author is not None and author.parent in allow_nov, f"No explicit new supplier for {name}: {author}"
    scope = author.parent.parent
    src = scope / "source" / (name + ".lean")
    receipt = author_receipt(scope, name, src, author)
    integrated = "d358bad36d" if name in {
        "Nov18SmoothStageClosed", "PCA2AnnularOpen18", "PCA2CoreApproach18",
        "PCA2CoreClose18", "PCA2CoreAudit18"
    } else None
    bind(name, src, author, receipt, True, integrated)
    for imp in re.findall(r"^import\s+([^\s]+)", src.read_text(), flags=re.M):
        visit_nov(imp)

visit_nov("Nov18SmoothStageClosed")

for scope_name, name in [
    ("lead_placement_contract_r3", "CorrectedStageR3"),
    ("lead_placement_contract_r3", "PlacementGeometryR3"),
    ("lead_placement_contract_r3", "PlacementSuppliersR3"),
    ("lead_spines_r3_wrapper", "SpinesR3Instances"),
    ("lead_corrected_presentation", "CorrectedPresentationTarget"),
]:
    scope = root.parent / scope_name
    src = scope / "source" / (name + ".lean")
    obj = object_in(name, r3)
    assert src.read_bytes() == git_source("HEAD", src)
    bind(name, src, obj, author_receipt(scope, name, src, obj), False)

name = "DifferentialGeometry.Topology.Manifold.Homeomorph.Transport"
obj = object_in(name, r3)
receipt = obj.resolve().parents[5] / "dependency-build.json"
data = json.loads(receipt.read_text())
src = Path(next(arg for arg in data["command"] if arg.endswith(".lean")))
assert data["exit_code"] == 0 and Path(data["command"][-1]).resolve() == obj.resolve()
assert data["source_sha256"] == digest(src)
dg_repo = src.parents[4]
rev = "fd2f07fba4c6c102ba626c59153ad98da8f0d442"
assert src.read_bytes() == subprocess.check_output(
    ["git", "-C", str(dg_repo), "show", f"{rev}:{src.relative_to(dg_repo)}"])
bind(name, src, obj, receipt, False)
records[name]["dg_source_commit"] = rev

# Bind the original positive branching input in the existing R3 environment.
name = "CandidateTargets"
obj = object_in(name, r3)
receipt = obj.resolve().parent / "verification.json"
data = json.loads(receipt.read_text())
src = obj.resolve().parents[3] / data["source"]
assert data["pass"] and digest(src) == data["sha256"]
assert src.read_bytes() == git_source("HEAD", worktree / data["source"])
bind(name, src, obj, receipt, False)

# Reuse the verified stable435 source/object trace bindings from the whole-child packet.
prior = json.loads((whole_scope / "environment/dependencies.json").read_text())
for data in prior:
    name = data["module"]
    if not name.endswith((".ActualTreeRegions", ".ArbitraryChildReplacement")):
        continue
    src = Path(data["source"])
    obj = object_in(name, r3)
    trace = Path(data["lake_trace"])
    probe = whole_scope / data["lake_hash_probe"]
    assert digest(src) == data["source_sha256"] and digest(obj) == data["object_sha256"]
    assert digest(trace) == data["lake_trace_sha256"] and digest(probe) == data["lake_hash_probe_sha256"]
    assert src.read_bytes() == git_source("HEAD", worktree / data["git_source_path"])
    records[name] = dict(module=name, source=str(src), source_sha256=digest(src),
                         object=str(obj), object_sha256=digest(obj), trace=str(trace),
                         trace_sha256=digest(trace), trace_probe=str(probe), trace_probe_sha256=digest(probe))

manifest = root / "environment/dependencies.json"
manifest.write_text(json.dumps(list(records.values()), indent=2) + "\n")
print(f"Bound {sum(p.is_symlink() for p in overlay.rglob('*.olean'))} explicit aliases and "
      f"{len(records)} source and object receipts.")
