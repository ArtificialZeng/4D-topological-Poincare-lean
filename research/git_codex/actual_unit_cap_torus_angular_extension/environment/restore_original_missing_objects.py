#!/opt/anaconda3/bin/python3
"""Restore only explicitly pinned original project modules absent from repair env.
No existing first provider, source, global cache or alias is modified.
"""
from pathlib import Path
import hashlib,json,shutil
root=Path(__file__).resolve().parent.parent
sha=lambda p:hashlib.sha256(Path(p).read_bytes()).hexdigest()
parent=json.loads((root/'environment/parent_environment.json').read_text())
pins=json.loads((root/'environment/ORIGINAL_MISSING_OBJECTS.json').read_text())
for row in pins['objects']:
 rel=Path(row['module'].replace('.','/')+'.olean')
 assert not any((Path(p)/rel).exists() for p in parent['LEAN_PATH'].split(':')),('Would shadow repair module',row['module'])
 origin=Path(row['original_object']);dest=Path(row['copied_object'])
 assert dest.is_relative_to(root/'environment/original_missing_objects')
 assert sha(origin)==row['original_object_sha256'],('Original object changed',row['module'])
 if dest.exists():assert sha(dest)==row['original_object_sha256'],('Pinned local cache changed',row['module'])
 else:
  dest.parent.mkdir(parents=True,exist_ok=True)
  shutil.copyfile(origin,dest)
print('RESTORED_ONLY_EXPLICIT_MISSING_ORIGINAL_MODULES',len(pins['objects']))
