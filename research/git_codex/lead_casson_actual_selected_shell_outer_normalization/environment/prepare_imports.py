#!/usr/bin/env python3
"""Fill missing DifferentialGeometry and Mathlib modules without replacing any baseline object."""
import json
from pathlib import Path

scope = Path(__file__).resolve().parents[1]
config = json.loads((scope / "environment/environment.json").read_text())
overlay = scope / "environment/imports"
for entry in config["LEAN_PATH"].split(":"):
    root = Path(entry)
    if root == overlay:
        continue
    for package in ("DifferentialGeometry", "Mathlib"):
        library = root / package
        if not library.is_dir():
            continue
        for src in library.rglob("*.olean"):
            target = overlay / src.relative_to(root)
            if target.is_symlink():
                if target.readlink() != src:
                    continue
            else:
                target.parent.mkdir(parents=True, exist_ok=True)
                target.symlink_to(src)
            for extension in (".olean.private", ".olean.server", ".ir", ".ir.sig", ".ilean"):
                adjunct = src.with_suffix(extension)
                if adjunct.is_file():
                    adjunct_target = target.with_suffix(extension)
                    if not adjunct_target.is_symlink():
                        adjunct_target.symlink_to(adjunct)
