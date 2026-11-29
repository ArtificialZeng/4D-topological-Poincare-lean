#!/usr/bin/env python3
import pathlib, sys

ROOT = pathlib.Path(__file__).resolve().parent.parent
out_name = sys.argv[1]
base_import = sys.argv[2]
mods = sys.argv[3:]

out_lines = [
    f"import {base_import}",
    "noncomputable section",
    "set_option autoImplicit false",
    "",
]
mapping = []
for m in mods:
    src = (ROOT / "source" / f"{m}.lean").read_text().splitlines()
    out_lines.append(f"-- === BEGIN {m} ===")
    out_lines.append(f"section Mod_{m}")
    body_start = len(out_lines) + 1
    for line in src:
        s = line.strip()
        if s.startswith("import ") or s == "noncomputable section" or s == "set_option autoImplicit false":
            out_lines.append(f"-- stripped: {line}")
        else:
            out_lines.append(line)
    out_lines.append(f"end Mod_{m}")
    out_lines.append("")
    mapping.append((m, body_start, len(src)))

dst = ROOT / "dev" / "probe" / out_name
dst.write_text("\n".join(out_lines) + "\n")
for m, b, n in mapping:
    print(f"{m}: {out_name} lines {b}..{b+n-1} ({n} src lines)")
print(f"Total {out_name} lines: {len(out_lines)}")
