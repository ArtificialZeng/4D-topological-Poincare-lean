#!/usr/bin/env python3
"""Pin only the exact rich collar, joins and source-coordinate APIs used here."""
import hashlib,json,pathlib
root=pathlib.Path(__file__).resolve().parent.parent
sha=lambda p:hashlib.sha256(p.read_bytes()).hexdigest()
read=lambda p:json.loads(p.read_text())
e=read(root/'environment/environment.json');paths=[pathlib.Path(p) for p in e['LEAN_PATH'].split(':')]
base=pathlib.Path('/Users/zeng/Lean4D-worktrees/codex-3/research/git_codex')
spec={
 'open_eqon_whitney_collar':['OpenEqOnTarget','OpenEqOnWhole','OpenEqOnRestrictions'],
 'actual_matched_whitney_collar':['ActualJoins','ActualJoinRank','FourActualJoins','RibbonSourceCoordinates','LensPatchGeometry','WholeMatchedCollar','CompleteEdgeRibbons','TwoMatchedEdges'],
 'whole_whitney_collar':['CornerSourceCoordinates','WholeCollarTarget']}
suppliers=[];limits=[]
for scope,modules in spec.items():
 for module in modules:
  source=base/scope/'source'/(module+'.lean')
  obj=next(p/(module+'.olean') for p in paths if (p/(module+'.olean')).is_file())
  matches=[]
  for p in sorted((base/scope/'build').glob(module+'-*.json')):
   d=read(p)
   if d.get('exit_code')!=0 or d.get('source_sha256')!=sha(source):continue
   oh=d.get('olean_sha256') or d.get('object_sha256')
   if oh and oh!=sha(obj):continue
   lp=pathlib.Path(d.get('log_path',str(p.with_suffix('.log'))))
   if not lp.is_file():lp=p.with_suffix('.txt')
   assert lp.is_file(),lp
   matches.append({'path':str(p),'sha256':sha(p),'format_has_object_hash':oh is not None,
    'format_has_log_hash':'log_sha256' in d,'format_has_snapshot':'source_snapshot' in d,
    'log_path':str(lp),'log_sha256_now':sha(lp)})
  if not matches:limits.append(module)
  suppliers.append({'module':module,'source':str(source),'source_sha256':sha(source),
   'object':str(obj),'object_sha256':sha(obj),'matching_actual_success_receipts':matches})
interface=base/'open_eqon_whitney_collar/CP2_INTERFACE.json';cp=read(interface)
for entry in cp['accepted']:
 if entry['module'] not in spec['open_eqon_whitney_collar']:continue
 s=next(s for s in suppliers if s['module']==entry['module'])
 assert s['source_sha256']==entry['source_sha256']
 assert s['object_sha256']==entry['immutable']['object']['sha256']
 assert s['matching_actual_success_receipts'],s['module']
out={'kind':'named_actual_source_and_selected_object_bindings','suppliers':suppliers,
 'schema_note':'Exact current source/object hashes; actual source-matching successful receipts retained where available. Missing historical hash fields are never invented; current hashes are labeled current.',
 'inherited_binding_limits':limits,'inherited_interface':{'path':str(interface),'sha256':sha(interface)},
 'current_packet_policy':'No supplier rebuild, no new namespace overlay, no sealed-source writes.',
 'prior_host_commit_user_reported':'8ca07781e0abb4020f3403e2066dd69445e2872f','commit_sha':None}
(root/'environment/supplier_bindings.json').write_text(json.dumps(out,indent=2)+'\n')
print('Bound named suppliers:',len(suppliers),'limits:',limits)
