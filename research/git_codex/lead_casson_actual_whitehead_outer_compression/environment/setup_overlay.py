"""Expose the existing Lean union plus locally rebuilt reference modules."""
import json
from pathlib import Path

root = Path(__file__).resolve().parents[1]
config = json.loads((root / "environment/environment.json").read_text())
overlay = root / "reference-objects"
union = next(Path(p) for p in config["LEAN_PATH"].split(":") if Path(p).name == "union_r3")
for prefix in ("DifferentialGeometry", "Mathlib"):
    for src in (union / prefix).rglob("*"):
        dest = overlay / src.relative_to(union)
        if src.name.endswith((".olean", ".olean.private", ".olean.server", ".ir", ".ir.sig")):
            dest.parent.mkdir(parents=True, exist_ok=True)
            if not dest.is_symlink() and not dest.exists():
                dest.symlink_to(src)
