from pathlib import Path
import json
p=Path(__file__).resolve().parent.parent
for row in json.loads((p/'environment/NAMESPACE_VIEW.json').read_text())['links']:
 dst=p/row['path']; target=Path(row['target'])
 dst.parent.mkdir(parents=True,exist_ok=True)
 if dst.is_symlink():
  assert dst.resolve()==target.resolve(),str(dst)
 elif dst.exists():raise RuntimeError('Refuse to overwrite '+str(dst))
 else:dst.symlink_to(target,target_is_directory=target.is_dir())
