#!/usr/bin/env python3
"""Pin the accepted same-carrier collar and exact finite-dimensional index theorem."""
import hashlib
import json
from pathlib import Path
import subprocess

root = Path(__file__).resolve().parents[1]
worktrees = root.parents[3]
collar = root.parent / "lead_h2_b2s8_original_dual_collar"
index = worktrees / "codex/research/git_codex/actual_morse_index_reversal"
accepted = "d77e66155720477ecb4f2dacb12cdb7019e1a6bf"
index_commit = "497463968d9976e4e08b5040811200377bad7d70"


def sha(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


def load(path):
    return json.loads(path.read_text())


def frozen_source(commit, path):
    rel = path.relative_to(path.parents[next(i for i, p in enumerate(path.parents)
                                             if p.name == "research") + 1])
    return subprocess.check_output(["git", "-C", worktrees / "integration",
                                    "show", f"{commit}:{rel}"])


def pin(module, source, receipt, obj, lookup, commit=None):
    r = load(receipt)
    assert r["exit_code"] == 0 and sha(source) == r["source_sha256"], receipt
    assert lookup.resolve(strict=True) == obj.resolve(strict=True)
    if "olean_sha256" in r:
        assert sha(obj) == r["olean_sha256"], obj
    b = dict(module=module, source=str(source), source_sha256=sha(source),
             olean=str(lookup), olean_sha256=sha(obj), resolved_olean=str(obj.resolve()),
             receipt=str(receipt), receipt_sha256=sha(receipt))
    if commit:
        assert frozen_source(commit, source) == source.read_bytes(), source
        b["integration_sha"] = commit
    if "source_snapshot" in r:
        snap = Path(r["source_snapshot"])
        assert sha(snap) == r["source_sha256"]
        b.update(source_snapshot=str(snap), source_snapshot_sha256=sha(snap))
    return b


def link(local, author):
    local.parent.mkdir(parents=True, exist_ok=True)
    if not local.is_symlink():
        local.symlink_to(author)
    assert local.resolve(strict=True) == author.resolve(strict=True)


def extend_overlay(local, original, new_path, new_object):
    local.mkdir(parents=True, exist_ok=True)
    head, *tail = new_path.parts
    for child in original.iterdir():
        if child.name != head:
            link(local / child.name, child)
    if tail:
        extend_overlay(local / head, original / head, Path(*tail), new_object)
    else:
        assert not (original / head).is_file()
        link(local / head, new_object)


def reference_binding(module, source, lookup, evidence):
    return dict(module=module, source=str(source), source_sha256=sha(source),
                olean=str(lookup), olean_sha256=sha(lookup),
                resolved_olean=str(lookup.resolve()), receipt=str(evidence),
                receipt_sha256=sha(evidence))


def main():
    original_config = collar / "environment/environment.json"
    original_manifest = collar / "environment/ORIGINAL-BINDINGS.json"
    model_manifest = collar / "environment/NATIVE-MODELS.json"
    verification = index / "verification.json"
    cfg, manifest = load(original_config), load(original_manifest)
    for n, attempt in (("B2SOriginalDualTriad", 1), ("B2SOriginalDualBoundary", 2)):
        obj = collar / "objects" / f"{n}.olean"
        b = pin(n, collar / "source" / f"{n}.lean", collar / "build" / f"{n}-{attempt:03}.json",
                obj, obj, accepted)
        manifest["bindings"].append(b)
    extra = root / "supplier-objects"
    base_overlay = collar / "supplier-objects"
    n = "FiniteDimensionalIndexReversal"
    source = index / f"{n}.lean"
    obj = index / "objects" / f"{n}.olean"
    assert sha(source) == load(verification)["source_hashes"][n]
    lookup = extra / obj.name
    link(lookup, obj)
    p = pin(n, source, index / "build" / f"{n}-003.json", obj, lookup, index_commit)
    manifest["bindings"].append(p)
    ref_manifest = index / "REFERENCE_NEGDUAL.json"
    ref = load(ref_manifest)
    obj = Path(ref["object"])
    assert sha(obj) == ref["object_sha256"]
    relative = obj.relative_to(index / "dependency_objects")
    extend_overlay(extra, base_overlay, relative, obj)
    # The finite-dimensional theorem has a fresh top-level module.
    n_obj = index / "objects/FiniteDimensionalIndexReversal.olean"
    link(extra / n_obj.name, n_obj)
    lookup = extra / relative
    manifest["shared_dg_bindings"].append(pin(
        "DifferentialGeometry.Topology.Morse.Rearrangement.NegDual", Path(ref["source"]),
        index / ref["compilation"], obj, lookup))
    stable = Path(ref["source"]).parents[5]
    research = stable.parent / "research"
    parallel = research / "parallel_codex"
    handle = parallel / "proper_morse_handle_charts"
    peer = parallel / "proper_morse_handle_charts_peer_review/evidence"
    swap = worktrees / "codex/research/git_codex/native_relative_critical_swap/build"
    shift = worktrees / "codex/research/git_codex/actual_native_critical_value_shift/build"
    for name, receipt in (("Rearrangement.MonotoneShift", shift / "reference-MonotoneShift.json"),
                          ("Strip.Foundations.ModelField", swap / "Reference-ModelField-Compat.json"),
                          ("Strip.Foundations.GradientLike", swap / "Reference-GradientLike-Compat.json")):
        module = "DifferentialGeometry.Topology.Morse." + name
        r = load(receipt)
        lookup = extra / Path(module.replace(".", "/")).with_suffix(".olean")
        manifest["shared_dg_bindings"].append(pin(
            module, Path(r["source"]), receipt, Path(r["command"][-1]), lookup))
    cache = handle / "reference-cache-manifest.json"
    module = "DifferentialGeometry.Topology.Morse.Attachment.ModelCell"
    m = load(cache)[module]
    lookup = extra / Path(module.replace(".", "/")).with_suffix(".olean")
    source = stable.parent / m["source"]
    assert sha(source) == m["source_sha256"] and sha(lookup) == m["object_sha256"]
    manifest["shared_dg_bindings"].append(reference_binding(module, source, lookup, cache))
    module = "DifferentialGeometry.Topology.Morse.ModelTransport"
    runs = peer / "runs.json"
    r = next(run for run in load(runs) if run["stage"] == module)
    source = Path(r["command"][-3])
    lookup = extra / Path(module.replace(".", "/")).with_suffix(".olean")
    freeze = load(peer / "verification.json")
    hashes = load(peer / "fresh-object-hashes.json")
    assert r["exit_code"] == 0 and lookup.resolve() == Path(r["command"][-1])
    assert sha(source) == freeze["sources"][str(source.relative_to(stable.parent))]
    assert sha(lookup) == hashes[str(lookup.resolve().relative_to(stable.parent))]
    manifest["shared_dg_bindings"].append(reference_binding(module, source, lookup, runs))
    for module in ("DifferentialGeometry.Topology.Manifold.InteriorChart",):
        path = Path(module.replace(".", "/"))
        src = stable / "differential-geometry" / path.with_suffix(".lean")
        lookup = extra / path.with_suffix(".olean")
        manifest["shared_dg_bindings"].append(dict(
            module=module, source=str(src), source_sha256=sha(src),
            olean=str(lookup), olean_sha256=sha(lookup), resolved_olean=str(lookup.resolve())))
    manifest["author_environments"] += [
        dict(path=str(path), sha256=sha(path)) for path in
        (original_config, original_manifest, model_manifest, verification, ref_manifest,
         peer / "verification.json", peer / "fresh-object-hashes.json")]
    for b in manifest["bindings"] + manifest["shared_mathlib_bindings"] + manifest["shared_dg_bindings"]:
        bound = Path(b["olean"])
        if bound.is_relative_to(base_overlay):
            new = extra / bound.relative_to(base_overlay)
            assert new.resolve(strict=True) == bound.resolve(strict=True)
            b["olean"] = str(new)
    cfg["LEAN_PATH"] = f"{root / 'objects'}:{collar / 'objects'}:{extra}"
    for name, value in (("environment.json", cfg), ("ORIGINAL-BINDINGS.json", manifest)):
        destination = root / "environment" / name
        updated = json.dumps(value, indent=2) + "\n"
        if destination.exists() and destination.read_text() != updated:
            archive = destination.parent / "archive"
            archive.mkdir(exist_ok=True)
            (archive / (sha(destination) + ".json")).write_bytes(destination.read_bytes())
        destination.write_text(updated)
    print("Pinned accepted original collar, actual source of finite-dimensional index, and Morse APIs")


if __name__ == "__main__":
    main()
