"""Reconstruct this private union from the recorded read-only object banks."""
from pathlib import Path
import json

work = Path(__file__).resolve().parent
cfg = json.loads((work / "environment.json").read_text())
objects = work / "objects"
objects.mkdir(exist_ok=True)
for name in cfg["read_only_banks"]:
    bank = Path(name)
    if not bank.exists():
        raise FileNotFoundError(bank)
    for source in bank.rglob("*"):
        if not (".olean" in source.name or source.name.endswith(".ir.sig")
                or source.suffix in {".ir", ".ilean"}) or not source.is_file():
            continue
        target = objects / source.relative_to(bank)
        if target.exists() or target.is_symlink():
            continue
        target.parent.mkdir(parents=True, exist_ok=True)
        target.symlink_to(source.resolve(strict=True))
