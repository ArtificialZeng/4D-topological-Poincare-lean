from pathlib import Path
import json
p=Path(__file__).resolve().parent
e=json.loads((p/'environment.json').read_text())
out=p/'dependency_objects'
count=0
for segment in e['LEAN_PATH'].split(':'):
 base=Path(segment)
 if base.resolve()==out.resolve():continue
 d=base/'DifferentialGeometry'
 if not d.is_dir():continue
 for source in d.rglob('*.olean*'):
  target=out/source.relative_to(base)
  if target.exists() or target.is_symlink():continue
  target.parent.mkdir(parents=True,exist_ok=True)
  target.symlink_to(source.resolve())
  count+=1
print('Read-only existing predecessor object links:',count)
