#!/usr/bin/env python3
import hashlib
import json
import shutil
from pathlib import Path

ROOT = Path.cwd()
CLOSURE_JSON = ROOT / "coord_lead/W2/A9/closure.json"
DEST = ROOT / "vendor/layer_a2"
OAI_REF = ROOT / "vendor/oai_smooth_sphere"


def sha256_bytes(b: bytes) -> str:
    return hashlib.sha256(b).hexdigest()


def mod_to_rel(mod: str) -> Path:
    return Path(*mod.split(".")).with_suffix(".lean")


def main():
    manifest = json.loads(CLOSURE_JSON.read_text())
    assert len(manifest) > 0
    for entry in manifest:
        assert entry["lean"] is not None, f"Missing lean for {entry['module']}"

    DEST.mkdir(parents=True, exist_ok=True)
    (DEST / ".accept").mkdir(parents=True, exist_ok=True)

    # Copy lean-toolchain and lake-manifest.json from vendor/oai_smooth_sphere
    shutil.copy2(OAI_REF / "lean-toolchain", DEST / "lean-toolchain")
    shutil.copy2(OAI_REF / "lake-manifest.json", DEST / "lake-manifest.json")

    flat_mods = []
    copied_rows = []
    total_lines = 0

    for entry in manifest:
        mod = entry["module"]
        src = Path(entry["lean"])
        rel = mod_to_rel(mod)
        dst = DEST / rel
        dst.parent.mkdir(parents=True, exist_ok=True)
        data = src.read_bytes()
        digest = sha256_bytes(data)
        assert digest == entry["sha256"], f"SHA mismatch on {mod}: {src}"
        if not dst.exists() or dst.read_bytes() != data:
            dst.write_bytes(data)
        lines = len(data.splitlines())
        total_lines += lines
        top = mod.split(".")[0]
        if top not in ("DifferentialGeometry", "Poincare4D", "PoincareLib"):
            flat_mods.append(mod)
        copied_rows.append((mod, str(rel), str(src), lines, digest))

    flat_mods.sort()

    # Write lakefile.toml
    roots_lines = ",\n".join(f'  "{m}"' for m in flat_mods)
    lakefile = f'''name = "layer_a2"
version = "0.1.0"
defaultTargets = ["DifferentialGeometry", "PoincareLib", "Poincare4D", "LayerA"]
packagesDir = "../../../stable435/formal/.lake/packages"

[leanOptions]
pp.unicode.fun = true

[[require]]
name = "mathlib"
path = "../../../stable435/formal/.lake/packages/mathlib"

[[lean_lib]]
name = "DifferentialGeometry"
globs = ["DifferentialGeometry.+"]
leanOptions = {{ autoImplicit = false, maxSynthPendingDepth = 3 }}

[[lean_lib]]
name = "PoincareLib"
globs = ["PoincareLib.+"]
leanOptions = {{ autoImplicit = false }}

[[lean_lib]]
name = "Poincare4D"
globs = ["Poincare4D.+"]
leanOptions = {{ autoImplicit = false }}

[[lean_lib]]
name = "LayerA"
leanOptions = {{ maxHeartbeats = 8000000 }}
roots = [
{roots_lines}
]
'''
    (DEST / "lakefile.toml").write_text(lakefile)

    # Write SOURCES.md
    dg_cnt = sum(1 for r in copied_rows if r[0].startswith("DifferentialGeometry."))
    p4_cnt = sum(1 for r in copied_rows if r[0].startswith("Poincare4D."))
    pl_cnt = sum(1 for r in copied_rows if r[0].startswith("PoincareLib."))
    fl_cnt = len(flat_mods)

    src_lines = [
        "# Layer A2 Vendored Sources (`vendor/layer_a2/`)",
        "",
        "Complete transitive import closure (outside Lean core and Mathlib) of:",
        "- `UniverseActualPunctureSmoothing`",
        "- `Poincare4D.Freedman.Proper.ActualBareProductConsumer`",
        "",
        "## Summary",
        f"- Total copied Lean source files: **{len(copied_rows)}**",
        f"- Total source lines: **{total_lines}**",
        f"  - `DifferentialGeometry.*`: {dg_cnt} files",
        f"  - `Poincare4D.*`: {p4_cnt} files",
        f"  - `PoincareLib.*`: {pl_cnt} files",
        f"  - Flat top-level modules: {fl_cnt} files",
        "",
        "## Files",
        "",
        "| Module | Vendored Path | Source Path | Lines | SHA-256 |",
        "| :--- | :--- | :--- | ---: | :--- |",
    ]
    for mod, rel, src, lines, digest in copied_rows:
        src_lines.append(f"| `{mod}` | `{rel}` | `{src}` | {lines} | `{digest}` |")
    src_lines.append("")
    (DEST / "SOURCES.md").write_text("\n".join(src_lines))

    # Create empty PORT_PATCHES.diff initially
    (DEST / "PORT_PATCHES.diff").write_text(
        "# No port patches applied (all vendored sources are byte-for-byte copies).\n"
    )

    print(f"Staged {len(copied_rows)} files ({total_lines} lines) into {DEST}")
    print(f"Wrote {DEST / 'lakefile.toml'} and {DEST / 'SOURCES.md'}")


if __name__ == "__main__":
    main()
