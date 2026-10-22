from pathlib import Path
import os,json
p=Path(__file__).resolve().parent.parent
c=json.loads((p/'environment/namespace-union.json').read_text())
out=p/'reference_overlay'/'DifferentialGeometry'
for r in c['first_available_precedence_roots']:
 root=Path(r)
 for base,dirs,files in os.walk(root,followlinks=True):
  for name in files:
   src=Path(base)/name;dst=out/src.relative_to(root)
   if dst.exists() or dst.is_symlink():continue
   dst.parent.mkdir(parents=True,exist_ok=True);dst.symlink_to(src.resolve())
print('Recreated existing-object DG namespace union; no source compilation or foreign writes')
