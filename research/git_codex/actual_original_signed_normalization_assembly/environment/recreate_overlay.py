#!/usr/bin/env python3
"""Recreate only local links to the two existing accepted object suppliers."""
from pathlib import Path
root=Path(__file__).resolve().parent.parent
base=root.parent
sources=[base/'actual_lens_isotopy_supplier/dependency_objects',base/'actual_canonical_plumbing_realization/reference_overlay']
for src in sources:
    for p in (src/'DifferentialGeometry').rglob('*'):
        if p.is_file():
            q=root/'reference_overlay'/p.relative_to(src)
            if not q.exists():
                q.parent.mkdir(parents=True,exist_ok=True)
                q.symlink_to(p.resolve())
