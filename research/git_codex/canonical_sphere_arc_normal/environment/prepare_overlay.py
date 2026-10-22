#!/usr/bin/env python3
"""Recreate only the local read-only namespace links; never modify a supplier."""
import json
from pathlib import Path
root = Path(__file__).resolve().parent.parent
cfg = json.loads((root / 'environment/dependency_overlay.json').read_text())
base = Path(cfg['inherited_mathlib_namespace'])
local = root / 'objects/Mathlib'
local.mkdir(parents=True, exist_ok=True)
(local / 'LinearAlgebra').mkdir(exist_ok=True)
def link(src, dst):
    if dst.is_symlink():
        assert dst.resolve() == src.resolve(), str(dst)
    elif dst.exists():
        raise RuntimeError('Refusing to overwrite ' + str(dst))
    else:
        dst.symlink_to(src)
for p in base.iterdir():
    if p.name == 'LinearAlgebra':
        for q in p.iterdir():
            if not q.name.startswith('CrossProduct.'):
                link(q, local / 'LinearAlgebra' / q.name)
    else:
        link(p, local / p.name)
print('Local namespace ready; inherited objects unchanged.')
