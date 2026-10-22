#!/usr/bin/env python3
"""Recreate only this probe scope's sparse alias view; no foreign writes."""
from pathlib import Path
import json
root = Path(__file__).resolve().parent.parent
meta = json.loads((root / 'environment/integer-overlay.json').read_text())
base = Path(meta['base_Mathlib'])
overlay = root / 'integer_overlay' / 'Mathlib'
if overlay.exists():
    raise SystemExit('Overlay already exists; refusing to alter it')
overlay.mkdir(parents=True)
for item in base.iterdir():
    (overlay / item.name).symlink_to(item, target_is_directory=item.is_dir())
linear = overlay / 'LinearAlgebra'
linear.unlink()
linear.mkdir()
for item in (base / 'LinearAlgebra').iterdir():
    (linear / item.name).symlink_to(item, target_is_directory=item.is_dir())
for item in meta['files']:
    target = Path(item['target'])
    (linear / target.name).symlink_to(target)
