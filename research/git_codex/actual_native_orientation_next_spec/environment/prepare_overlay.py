#!/usr/bin/env python3
"""Read-only import union; no compilation, source edits or library hashing."""
from pathlib import Path
import json,os
b=Path(__file__).resolve().parent.parent;c=json.loads((b/'environment/environment.json').read_text());out=b/'supplier_overlay';counts={}
for package in ('DifferentialGeometry','Mathlib'):
 count=0
 for s in c['LEAN_PATH'].split(':'):
  root=Path(s)
  if root==out or root==b/'objects':continue
  p=root/package
  if not p.is_dir():continue
  for folder,_,files in os.walk(p):
   for f in files:
    if not f.endswith('.olean'):continue
    src=Path(folder)/f;dest=out/src.relative_to(root)
    if not dest.exists():
     dest.parent.mkdir(parents=True,exist_ok=True);dest.symlink_to(src);count+=1
    # Lean435 split object payloads must follow the SAME selected object.
    selected=dest.resolve()
    for extra in ('.server','.private'):
     cp=Path(str(selected)+extra);to=Path(str(dest)+extra)
     if cp.is_file() and not to.exists():to.symlink_to(cp)
    for extra in ('.ir','.ilean'):
     cp=selected.with_suffix(extra);to=dest.with_suffix(extra)
     if cp.is_file() and not to.exists():to.symlink_to(cp)
 # IR signatures are required by Lean435 before interpreter fallback.
 counts[package]=count
(b/'environment/OVERLAY_LINK_SUMMARY.json').write_text(json.dumps(dict(operation='read-only directory union for Lean package-prefix resolution',new_links=counts,compiled_dependencies=0,library_source_edits=0,library_hash_census=False),indent=2)+'\n')
print(counts)

for p in out.rglob('*.ir'):
 sig=Path(str(p.resolve())+'.sig');to=Path(str(p)+'.sig')
 if sig.is_file() and not to.exists():to.symlink_to(sig)
