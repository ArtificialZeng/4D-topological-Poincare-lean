#!/usr/bin/env python3
"""Recreate the recorded read-only namespace union; never overwrite a real file."""
from pathlib import Path
import json
root=Path(__file__).resolve().parent.parent
links=json.loads((root/'environment/reference_overlay_links.json').read_text())
for rel,target in links.items():
 p=root/'reference_overlay/DifferentialGeometry'/rel
 t=Path(target)
 if not t.is_file():raise SystemExit('Missing recorded dependency: '+target)
 p.parent.mkdir(parents=True,exist_ok=True)
 if p.is_symlink():
  if p.resolve()!=t.resolve():raise SystemExit('Different existing link: '+str(p))
 elif p.exists():raise SystemExit('Refusing to replace existing file: '+str(p))
 else:p.symlink_to(t)
print('Verified read-only namespace links:',len(links))
