#!/usr/bin/env python3
"""Read-only directory forwarding for the exact uncached Path API ancestors.
Lean resolves the DifferentialGeometry namespace from one root. Forward each
unchanged sibling directory to the existing official435 bank; only the Path
API objects themselves are newly compiled in this scope. No baseline writes.
"""
import json,pathlib
root=pathlib.Path(__file__).resolve().parent.parent
config=json.loads((root/'environment/environment.json').read_text())
base=next(pathlib.Path(p) for p in config['LEAN_PATH'].split(':') if pathlib.Path(p)!=root/'objects' and (pathlib.Path(p)/'DifferentialGeometry').is_dir())
created=[]
for parts,exclude in [(('DifferentialGeometry',),'Topology'),(('DifferentialGeometry','Topology'),'Manifold'),(('DifferentialGeometry','Topology','Manifold'),'Path')]:
 source=base.joinpath(*parts);target=(root/'objects').joinpath(*parts);target.mkdir(parents=True,exist_ok=True)
 for old in target.iterdir():
  if old.is_symlink():old.unlink()
 if source.is_dir():
  for p in source.iterdir():
   out=target/p.name
   if p.name==exclude:continue
   if not out.exists():out.symlink_to(p,target_is_directory=p.is_dir());created.append({'path':str(out),'target':str(p)})
(root/'environment/supplier_overlay.json').write_text(json.dumps({'policy':'forward unchanged sibling banks read-only; no baseline modification','base':str(base),'new_api_parent':str(root/'objects/DifferentialGeometry/Topology/Manifold/Path'),'created_symlinks':created},indent=2)+'\n')
print('Prepared read-only namespace forwarding at three exact ancestors; links='+str(len(created)))
