import hashlib,json,pathlib,shutil
root=pathlib.Path(__file__).resolve().parent.parent
sha=lambda p:hashlib.sha256(p.read_bytes()).hexdigest()
load=lambda p:json.loads(p.read_text())
cfg=load(root/'environment/environment.json');lp=cfg['LEAN_PATH'].split(':')
base=pathlib.Path('/Users/zeng/Lean4D-worktrees')
official=pathlib.Path('/Users/zeng/.codex/.chatgpt-projects/g-p-6ad1415d97d4819196422fe58fd19182/stable435')
selected=[
 ('WholeBoundarySectionConsumers',base/'codex-3/research/git_codex/actual_whole_whitney_boundary_section'),
 ('LensBoundaryFacts',base/'codex-4/research/git_codex/collar_filling_insertion'),
 ('LensSourceComparison',base/'codex-3/research/git_codex/whole_whitney_collar'),
 ('WholeCollarTarget',base/'codex-3/research/git_codex/whole_whitney_collar'),
 ('SourceCoordinates',base/'codex-4/research/git_codex/actual_collar_immersion_bridge'),
 ('WhitneyCircleGeometry',base/'codex-3/research/git_codex/actual_whitney_circle_filling'),
 ('RoundTransportRadius',root.parent/'actual_finite_round_room_transport'),
 ('RawRoundTransportConsumer',root.parent/'actual_finite_round_room_transport'),
 ('RoundTransportTrace',root.parent/'actual_finite_round_room_transport')]
records=[]
for m,scope in selected:
 src=scope/'source'/(m+'.lean');obj=next(pathlib.Path(p)/(m+'.olean') for p in lp if (pathlib.Path(p)/(m+'.olean')).exists())
 matches=[]
 for p in (scope/'build').glob(m+'-*.json'):
  r=load(p)
  if r['exit_code']==0 and r['source_sha256']==sha(src) and r['olean_sha256']==sha(obj):matches.append(p)
 assert matches,m
 rec=sorted(matches)[-1];record=dict(module=m,mode='successful_source_object_compile')
 for key,p in [('source',src),('receipt',rec)]:
  dest=root/'environment/upstream-snapshot'/(m+'-'+key+('.lean.txt' if key=='source' else '.json'))
  shutil.copyfile(p,dest);record.update({key:str(p),key+'_sha256':sha(p),key+'_snapshot':str(dest)})
 record.update(olean=str(obj),olean_sha256=sha(obj));records.append(record)
for m in ['Poincare4D.FiniteKinkPorts','Poincare4D.GlobalSelfPlumbing','Mathlib.Analysis.InnerProductSpace.PiL2','Mathlib.Analysis.SpecialFunctions.Sqrt','Mathlib.Geometry.Manifold.LocalDiffeomorph','Mathlib.LinearAlgebra.Complex.Module','Mathlib.LinearAlgebra.CrossProduct','Mathlib.Analysis.Complex.Basic','Mathlib.LinearAlgebra.Determinant']:
 rel=m.replace('.','/')
 src=(official/'formal' if m.startswith('Poincare4D.') else official/'formal/.lake/packages/mathlib')/(rel+'.lean')
 obj=next(pathlib.Path(p)/(rel+'.olean') for p in lp if (pathlib.Path(p)/(rel+'.olean')).exists())
 dest=root/'environment/upstream-snapshot'/(m.replace('.','__')+'-source.lean.txt');shutil.copyfile(src,dest)
 records.append(dict(module=m,mode='inherited_object_and_successful_current_import_not_fresh_recompile',source=str(src),source_sha256=sha(src),source_snapshot=str(dest),olean=str(obj),olean_sha256=sha(obj),import_receipt=str(root/'build/OriginalLensRoomsTarget-004.json')))
(root/'environment/reference-inputs.json').write_text(json.dumps(records,indent=2)+'\n')
links=[dict(path=str(p.relative_to(root)),target=str(p.readlink())) for p in (root/'dependency_objects').rglob('*') if p.is_symlink()]
(root/'environment/namespace-view.json').write_text(json.dumps(dict(symlinks=links,host_commit=False,note='Read-only inherited namespace. No targets traversed or bank-hashed.'),indent=2)+'\n')
# Only enumerate the genuinely missing transitive source closure of the named planned API.
dg=official/'differential-geometry';seen=set();missing=[]
def visit(m):
 if m in seen:return
 seen.add(m);rel=m.replace('.','/')
 if any((pathlib.Path(p)/(rel+'.olean')).exists() for p in lp):return
 src=dg/(rel+'.lean')
 for l in src.read_text().splitlines():
  if l.startswith('import DifferentialGeometry.'):visit(l.split()[1])
 missing.append(dict(module=m,source=str(src),source_sha256=sha(src),status='NOT_BUILT_NOT_CONSUMED'))
visit('DifferentialGeometry.Topology.Manifold.ManifoldIsotopyExtension')
(root/'environment/pending-isotopy-closure.json').write_text(json.dumps(dict(status='PENDING_DEPENDENCY_CLOSURE_NOT_A_PROOF',modules=missing,whole_bank_rebuild_performed=False),indent=2)+'\n')
print('Bound',len(records),'used modules;',len(missing),'pending DG modules')
