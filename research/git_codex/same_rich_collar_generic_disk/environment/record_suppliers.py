#!/usr/bin/env python3
"""Bind the named APIs actually used; do not rebuild or scan dependency closure."""
import pathlib,json,hashlib
root=pathlib.Path(__file__).resolve().parent.parent
sha=lambda p:hashlib.sha256(p.read_bytes()).hexdigest()
read=lambda p:json.loads(p.read_text())
e=read(root/'environment/environment.json');banks=[pathlib.Path(p) for p in e['LEAN_PATH'].split(':')]
base=pathlib.Path('/Users/zeng/Lean4D-worktrees')
spec={
'codex-desk/research/git_codex/actual_open_edge_whitney_class':['OriginalOpenEdgeFinal','OriginalOpenEdgeGeometryTarget','SourceRangeTransport','OpenEdgeWhitneyTarget'],
'codex-3/research/git_codex/open_eqon_whitney_collar':['OpenEqOnTarget','OpenEqOnWhole','OpenEqOnRestrictions'],
'codex-3/research/git_codex/actual_matched_whitney_collar':['GenericMatchedCollar','LensPatchGeometry'],
'codex-3/research/git_codex/whole_whitney_collar':['WholeCollarTarget'],
'codex-4/research/git_codex/actual_embedded_collar_generic_disk':['EmbeddedGenericDiskConsumers','EmbeddedGenericDiskTarget'],
'codex-4/research/git_codex/original_raw_generic_whitney_filling':['ProtectedNoTripleStep','FiniteIsolatedDoublePoints','IsolatedDoublePointTarget'],
'codex-4/research/git_codex/original_boundary_clean_whitney_filling':['BoundaryCleanStep','ProtectedBoundaryPreparation','InteriorSelfPairs'],
'codex-4/research/git_codex/collar_filling_insertion':['WholeCollarInsertion','LensBoundaryFacts'],
'codex-4/research/git_codex/actual_collar_immersion_bridge':['SourceCoordinates']}
out=[];limits=[]
for scope,modules in spec.items():
 for module in modules:
  src=base/scope/'source'/(module+'.lean');obj=next(b/(module+'.olean') for b in banks if (b/(module+'.olean')).is_file())
  matches=[]
  for p in sorted((base/scope/'build').glob(module+'-*.json')):
   d=read(p)
   if d.get('exit_code')!=0 or d.get('source_sha256')!=sha(src):continue
   oh=d.get('olean_sha256') or d.get('object_sha256')
   if oh and oh!=sha(obj):continue
   lp=pathlib.Path(d.get('log_path',str(p.with_suffix('.log'))))
   if not lp.is_file():lp=p.with_suffix('.txt')
   matches.append({'path':str(p),'sha256':sha(p),'historical_object_hash_present':oh is not None,
      'log':{'path':str(lp),'sha256_now':sha(lp)} if lp.is_file() else None})
  if not matches:limits.append(module)
  out.append({'module':module,'source':{'path':str(src),'sha256':sha(src)},'selected_object':{'path':str(obj),'sha256':sha(obj)},'matching_success_receipts':matches})
(root/'environment/supplier_bindings.json').write_text(json.dumps({'kind':'named_actual_API_selected_object_pins','suppliers':out,'historical_receipt_limits':limits,'no_rebuild':True,'no_overlay':True,'prior_host_commit_user_reported':'6e0503002','current_commit_sha':None},indent=2)+'\n')
print('Bound',len(out),'named suppliers; historical receipt limits:',limits)
