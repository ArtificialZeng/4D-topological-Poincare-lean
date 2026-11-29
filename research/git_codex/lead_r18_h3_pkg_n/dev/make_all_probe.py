#!/usr/bin/env python3
import pathlib

ROOT = pathlib.Path(__file__).resolve().parent.parent
MODS = [
    "H3YModelNegHelper",
    "H3YModelNegDomains",
    "H3YModelNegligible",
    "H3YModelNegChain",
    "H3YModelBMono",
    "H3YModelBStage",
    "H3YModelBCompl",
    "H3YModelLift",
    "H3YModelMiddleR5F",
    "H3YModelPackageR5F",
]

out_lines = [
    "import H3YModelTower",
    "noncomputable section",
    "set_option autoImplicit false",
    "",
]

mapping = []
for m in MODS:
    src = (ROOT / "source" / f"{m}.lean").read_text().splitlines()
    start_line = len(out_lines) + 1
    out_lines.append(f"-- === BEGIN {m} ===")
    out_lines.append(f"section Mod_{m}")
    body_start = len(out_lines) + 1
    for idx, line in enumerate(src, 1):
        s = line.strip()
        if s.startswith("import ") or s == "noncomputable section" or s == "set_option autoImplicit false":
            out_lines.append(f"-- stripped: {line}")
        else:
            out_lines.append(line)
    out_lines.append(f"end Mod_{m}")
    out_lines.append("")
    mapping.append((m, body_start, len(src)))

dst = ROOT / "dev" / "probe" / "AllModels.lean"
dst.write_text("\n".join(out_lines) + "\n")
for m, b, n in mapping:
    print(f"{m}: AllModels lines {b}..{b+n-1} ({n} src lines)")
print(f"Total AllModels lines: {len(out_lines)}")
