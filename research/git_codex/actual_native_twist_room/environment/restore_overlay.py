#!/usr/bin/env python3
"""Restore only this scope's shallow overlay from existing compiled supplier objects."""
import json,pathlib
r=pathlib.Path(__file__).resolve().parent.parent
c=json.loads((r/'environment/environment.json').read_text());s=c['mathlib_supplement'];base=pathlib.Path(s['base']);m=r/'dependency_objects/Mathlib';m.mkdir(parents=True,exist_ok=True)
for p in base.iterdir():
 if p.name!='LinearAlgebra' and not (m/p.name).exists():(m/p.name).symlink_to(p,target_is_directory=p.is_dir())
la=m/'LinearAlgebra';la.mkdir(exist_ok=True)
for p in (base/'LinearAlgebra').iterdir():
 if not (la/p.name).exists():(la/p.name).symlink_to(p,target_is_directory=p.is_dir())
for obj in s['supplement'][:1]:
 for p in pathlib.Path(obj).parent.glob('CrossProduct.*'):
  if not (la/p.name).exists():(la/p.name).symlink_to(p)
print('Local compiled overlay restored; no supplier rebuild or foreign write')
