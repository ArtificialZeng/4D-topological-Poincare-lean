#!/usr/bin/env python3
"""Unify the actual compiled reversal and accepted birth/disk providers."""
import hashlib
import json
import os
from pathlib import Path
import subprocess

root = Path(__file__).resolve().parents[1]
worktrees = root.parents[3]
project_root = Path("research/git_codex")
reversal = root.parent / "lead_h2_b2s8_original_morse_reversal"
collar = root.parent / "lead_h2_b2s8_original_dual_collar"
birth = root.parent / "lead_h2_literal_birth"
assembly = worktrees / "codex-desk" / project_root / "lead_h2_b2s5_literal_assembly"
overlay = root / "supplier-objects"
reversal_commit = "87c3369539c9f8e9301d123d68b73f16fb182814"
collar_commit = "d77e66155720477ecb4f2dacb12cdb7019e1a6bf"
birth_commit = "77c9981e2e2df4adfc4529690f8436e47ba995ec"
assembly_commit = "05b65c45f0aa2272052ae449f7755191f51d9243"


def sha(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


def load(path):
    return json.loads(path.read_text())


def link(local, supplier):
    resolved = supplier.resolve(strict=True)
    local.parent.mkdir(parents=True, exist_ok=True)
    if not local.is_symlink():
        local.symlink_to(resolved)
    assert local.resolve(strict=True) == resolved, (local, resolved)


def accepted_source(project, module, commit):
    path = project / "source" / f"{module}.lean"
    relative = project_root / project.name / "source" / path.name
    blob = subprocess.check_output(["git", "-C", worktrees / "integration",
                                    "show", f"{commit}:{relative}"])
    assert path.read_bytes() == blob
    return path


def author_binding(project, module, attempt, commit):
    source = accepted_source(project, module, commit)
    receipt = project / "build" / f"{module}-{attempt:03}.json"
    r = load(receipt)
    snapshot = Path(r["source_snapshot"])
    log = Path(r["log_path"])
    obj = project / "objects" / f"{module}.olean"
    assert r["exit_code"] == 0 and r["watchdog_kill"] is None
    assert r["elapsed_seconds"] <= 240 and r["peak_rss_kb"] <= 8 * 1024 ** 2
    assert sha(source) == sha(snapshot) == r["source_sha256"] == r["source_sha256_after"]
    assert sha(log) == r["log_sha256"] and sha(obj) == r["olean_sha256"]
    return dict(module=module, integration_sha=commit, source=str(source), source_sha256=sha(source),
                receipt=str(receipt), receipt_sha256=sha(receipt), olean=str(obj),
                olean_sha256=sha(obj), resolved_olean=str(obj.resolve()),
                source_snapshot=str(snapshot), source_snapshot_sha256=sha(snapshot))


def object_files(path, recursive):
    if not recursive:
        for f in path.glob("*.olean"):
            yield Path(f.name), f
        return
    for directory, _, names in os.walk(path, followlinks=True):
        for n in names:
            if n.endswith(".olean"):
                f = Path(directory) / n
                yield f.relative_to(path), f


def unify_objects(core):
    providers = {}
    identical = {}
    for path, recursive in ((assembly / "objects/imports", True),
                            (assembly / "objects", False),
                            (reversal / "objects", False),
                            (collar / "objects", False),
                            (reversal / "supplier-objects", True)):
        for module, supplier in object_files(path, recursive):
            assert not (core / module).is_file(), (path, module)
            if module in providers:
                winner = providers[module]
                if winner.resolve(strict=True) != supplier.resolve(strict=True):
                    assert sha(winner) == sha(supplier), (winner, supplier)
                    identical[str(module)] = [str(winner.resolve()), str(supplier.resolve())]
            else:
                providers[module] = supplier
    for module, supplier in sorted(providers.items()):
        link(overlay / module, supplier)
        # The established olean links can be paired with author sidecars.
        actual = supplier.resolve(strict=True)
        for sidecar in (actual.with_suffix(".ir"), actual.with_suffix(".ir.sig"),
                        actual.with_name(actual.name + ".private"),
                        actual.with_name(actual.name + ".server")):
            if sidecar.is_file():
                link(overlay / module.parent / sidecar.name, sidecar)
    return len(providers), identical


def main():
    parent_env = reversal / "environment/environment.json"
    parent_pins = reversal / "environment/ORIGINAL-BINDINGS.json"
    disk_env = assembly / "environment/environment.json"
    disk_pins = assembly / "environment/ORIGINAL-BINDINGS.json"
    disk_graph = assembly / "environment/import-resolution.json.gz"
    cfg, manifest = load(parent_env), load(parent_pins)
    assert load(disk_env)["lean"] == cfg["lean"]
    assert load(disk_pins)["import_archive_sha256"] == sha(disk_graph)
    direct = [author_binding(reversal, n, 2, reversal_commit) for n in
              ("B2SOriginalMorseBlocks", "B2SOriginalMorseScalars",
               "B2SOriginalMorseChart", "B2SOriginalMorseReversal")]
    direct += [author_binding(birth, "B2SLiteralLocalBirth", 2, birth_commit),
               author_binding(assembly, "B2S5LiteralAssembly", 1, assembly_commit)]
    for n in ("B2SOriginalDualTriad", "B2SOriginalDualBoundary"):
        accepted_source(collar, n, collar_commit)
    manifest["bindings"] += direct
    core = Path(cfg["lean"]).parents[1] / "lib/lean"
    count, coalesced = unify_objects(core)
    for group in ("bindings", "shared_mathlib_bindings", "shared_dg_bindings"):
        for b in manifest[group]:
            file = overlay / (b["module"].replace(".", "/") + ".olean")
            assert sha(Path(b["source"])) == b["source_sha256"]
            assert sha(file) == b["olean_sha256"]
            target = file.resolve(strict=True)
            assert target == Path(b["resolved_olean"])
            b["olean"] = str(file)
    manifest["author_environments"] += [
        dict(path=str(p), sha256=sha(p)) for p in
        (parent_env, parent_pins, disk_env, disk_pins, disk_graph)]
    manifest["coalesced_equal_objects"] = coalesced
    manifest["overlay_module_count"] = count
    cfg["LEAN_PATH"] = f"{root / 'objects'}:{overlay}"
    for name, value in (("environment.json", cfg), ("ORIGINAL-BINDINGS.json", manifest)):
        (root / "environment" / name).write_text(json.dumps(value, indent=2) + "\n")
    print(f"Verified {count} unique supplier paths and the actual accepted theorem bindings")


if __name__ == "__main__":
    main()
