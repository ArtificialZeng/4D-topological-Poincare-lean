"""Bind only the used official/source suppliers, never a whole object bank."""
import hashlib,json,pathlib,shutil
root=pathlib.Path(__file__).resolve().parent.parent
load=lambda p:json.loads(p.read_text())
sha=lambda p:hashlib.sha256(p.read_bytes()).hexdigest()
cfg=load(root/'environment/environment.json')
dg=pathlib.Path(load(root/'environment/dependency-plan.json')['official_source_root'])
ml=dg.parent/'formal/.lake/packages/mathlib'
snap=root/'environment/upstream-snapshot'
modules=['DifferentialGeometry.Topology.Diffeomorph.Perturbation',
 'DifferentialGeometry.Topology.Diffeomorph.Translation',
 'DifferentialGeometry.Topology.Diffeomorph.LocalFlowExtension',
 'Mathlib.Geometry.Manifold.Diffeomorph','Mathlib.Analysis.Normed.Module.Connected',
 'Mathlib.Analysis.Normed.Module.Ball.Homeomorph','Mathlib.Analysis.Complex.Basic',
 'Mathlib.LinearAlgebra.Complex.FiniteDimensional']
records=[]
for m in modules:
 rel=m.replace('.','/')
 source=(dg if m.startswith('DifferentialGeometry.') else ml)/(rel+'.lean')
 obj=next(pathlib.Path(p)/(rel+'.olean') for p in cfg['LEAN_PATH'].split(':')
          if (pathlib.Path(p)/(rel+'.olean')).is_file())
 prefix=m.replace('.','__')
 if m in modules[:2]:
  rec=root/'build'/(prefix+'-001.json')
 elif m==modules[2]:
  rec=root.parent/'actual_supported_plumbing_isotopy/build'/(prefix+'-001.json')
 else:
  rec=root/'build'/('RoundTransportTopology-004.json' if m==modules[-1]
                     else 'RoundTransportTarget-001.json')
 r=load(rec);assert r['exit_code']==0
 mode='successful_source_object_compile' if m.startswith('DifferentialGeometry.') else 'official_mathlib_reuse_and_successful_import'
 if mode=='successful_source_object_compile':
  assert sha(source)==r['source_sha256'] and sha(obj)==r['olean_sha256'],m
 record=dict(module=m,mode=mode)
 for key,p in [('source',source),('olean',obj),('receipt',rec)]:
  dest=snap/(prefix+'-'+key+('.lean.txt' if key=='source' else '.olean' if key=='olean' else '.json'))
  shutil.copyfile(p,dest)
  record.update({key:str(p),key+'_sha256':sha(p),key+'_snapshot':str(dest)})
 records.append(record)
(root/'environment/reference-inputs.json').write_text(json.dumps(records,indent=2)+'\n')
links=[]
for p in (root/'dependency_objects').rglob('*'):
 if p.is_symlink():
  links.append(dict(path=str(p.relative_to(root)),target=str(p.readlink()),resolved=str(p.resolve())))
(root/'environment/namespace-view.json').write_text(json.dumps(dict(
 note='Read-only inherited namespace view; symlink targets are not owned files and are not traversed or bank-hashed.',
 symlinks=links),indent=2)+'\n')
print('Bound',len(records),'selected modules and',len(links),'namespace links')
