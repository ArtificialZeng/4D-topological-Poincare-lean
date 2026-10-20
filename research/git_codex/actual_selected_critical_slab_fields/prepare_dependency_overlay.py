"""Reuse existing reference modules without rebuilding or editing their banks."""
from pathlib import Path
import json

scope = Path(__file__).resolve().parent
environment = json.loads((scope / "environment.json").read_text())
overlay = scope / "dependency_objects"
overlay.mkdir(exist_ok=True)
for bank in environment["LEAN_PATH"].split(":"):
    bank = Path(bank)
    if bank == overlay:
        continue
    package = bank / "DifferentialGeometry"
    if not package.is_dir():
        continue
    for obj in package.rglob("*.olean"):
        destination = overlay / obj.relative_to(bank)
        if destination.exists() or destination.is_symlink():
            continue
        destination.parent.mkdir(parents=True, exist_ok=True)
        destination.symlink_to(obj.resolve())
for obj in list(overlay.rglob("*.olean")):
    actual = obj.resolve()
    # Lean 4.35's companions must come from the SAME compiled module.
    for companion in actual.parent.glob(actual.name + "*"):
        destination = obj.with_name(companion.name)
        if companion.is_file() and not destination.exists() and not destination.is_symlink():
            destination.symlink_to(companion.resolve())
