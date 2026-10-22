"""Recreate only the owned read-only namespace view; do not traverse its targets."""
import json,pathlib
root=pathlib.Path(__file__).resolve().parent.parent
for entry in json.loads((root/'environment/namespace-view.json').read_text())['symlinks']:
 p=root/entry['path'];p.parent.mkdir(parents=True,exist_ok=True)
 if p.is_symlink():assert str(p.readlink())==entry['target']
 else:
  assert not p.exists(),p
  p.symlink_to(entry['target'])
