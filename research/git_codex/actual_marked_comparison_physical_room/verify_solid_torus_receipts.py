#!/usr/bin/env python3
"""Bind the actual full-parameter solid-torus factory to its frozen raw and official receipts."""
import hashlib, json, pathlib, re, subprocess
root=pathlib.Path(__file__).resolve().parent
sha=lambda p:hashlib.sha256(p.read_bytes()).hexdigest()
owned=['MarkedBoundarySolidTorusTarget','MarkedBoundarySolidTorusCore','MarkedBoundarySolidTorusMain','MarkedBoundarySolidTorusAudit']
epath=root/'environment/environment.json';e=json.loads(epath.read_text())
wrapper=root/'environment/build.py'
prefix='research/git_codex/actual_marked_comparison_physical_room/'
def frozen(commit,name):
 assert subprocess.check_output(['git','show',commit+':'+prefix+name],cwd=root)==(root/name).read_bytes(),(commit,name)
frozen('330c818ff','source/MarkedBoundarySolidTorusTarget.lean')
# Retain both earlier gates, all their sources, receipts and objects exactly.
for commit,manifest in [('400c45923','VERIFICATION.json'),('0744e70be','INVERSE-VERIFICATION.json')]:
 frozen(commit,manifest)
prior=json.loads((root/'VERIFICATION.json').read_text())
for x in prior['final_builds']:
 p=root/'source'/(x['module']+'.lean');assert sha(p)==x['source_sha256']
 r=root/x['receipt'];assert sha(r)==x['receipt_sha256']
 d=json.loads(r.read_text());assert sha(pathlib.Path(d['olean_path']))==x['object_sha256']
for x in prior['source_bound_existing_inputs']:
 source=pathlib.Path(x['source']);receipt=pathlib.Path(x['receipt']);obj=pathlib.Path(x['object'])
 assert sha(source)==x['source_sha256'] and sha(receipt)==x['receipt_sha256'] and sha(obj)==x['object_sha256']
 d=json.loads(receipt.read_text())
 assert sha(source)==d['source_sha256']==d['source_sha256_after']==sha(pathlib.Path(d['source_snapshot']))
 assert sha(pathlib.Path(d['log_path']))==d['log_sha256']
 effective=next(pathlib.Path(p)/(x['module']+'.olean') for p in e['LEAN_PATH'].split(':') if (pathlib.Path(p)/(x['module']+'.olean')).exists())
 assert effective==obj
inverse=json.loads((root/'INVERSE-VERIFICATION.json').read_text())
ir=root/inverse['receipt'];ij=json.loads(ir.read_text())
assert sha(ir)==inverse['receipt_sha256']
assert sha(root/'source/MarkedComparisonInverseContinuity.lean')==inverse['source_sha256']
assert sha(pathlib.Path(ij['olean_path']))==inverse['object_sha256']
for n in ['environment/environment.json','environment/build.py','environment/verify_receipts.py']:
 frozen('400c45923',n)
for n in ['verify_inverse_receipt.py']:
 frozen('0744e70be',n)
parent=json.loads((root/'environment/parent_environment.json').read_text())
assert e['LEAN_PATH']==str(root/'objects')+':'+parent['LEAN_PATH']
assert {k:v for k,v in e.items() if k!='LEAN_PATH'}=={k:v for k,v in parent.items() if k!='LEAN_PATH'}
assert e['watchdog']['timeout_seconds']==240 and e['watchdog']['rss_limit_bytes']==8589934592
final=[];attempts=[]
for m in owned:
 receipts=sorted((root/'build').glob(m+'-*.json'));assert receipts,m
 for f in receipts:
  d=json.loads(f.read_text())
  assert d['source_sha256']==d['source_sha256_after']==d['source_snapshot_sha256']==sha(pathlib.Path(d['source_snapshot']))
  assert sha(pathlib.Path(d['log_path']))==d['log_sha256']
  assert sha(epath)==d['environment_sha256']==d['environment_sha256_after']==sha(pathlib.Path(d['environment_snapshot']))
  assert sha(wrapper)==d['wrapper_sha256']
  assert d['command'][0]==e['lean'] and '-DmaxHeartbeats=8000000' in d['command']
  attempts.append({'receipt':str(f.relative_to(root)),'receipt_sha256':sha(f),'exit_code':d['exit_code'],'source_snapshot_log_environment_wrapper_bound':True})
 f=receipts[-1];d=json.loads(f.read_text())
 assert d['exit_code']==0 and not d.get('watchdog_reason'),m
 assert sha(root/'source'/(m+'.lean'))==d['source_sha256']
 assert sha(pathlib.Path(d['olean_path']))==d['olean_sha256']
 log=pathlib.Path(d['log_path']).read_text();assert not re.search(r'warning:|error:|sorryAx',log),m
 final.append({'module':m,'receipt':str(f.relative_to(root)),'receipt_sha256':sha(f),'source_sha256':d['source_sha256'],'object_sha256':d['olean_sha256'],'exit_code':0,'warnings':0,'source_snapshot_log_environment_wrapper_object_bound':True})
log=pathlib.Path(json.loads((root/final[-1]['receipt']).read_text())['log_path']).read_text()
mat=re.search(r'ALL (\d+) private (\d+) generated (\d+) CLOSURE (\d+) STD3',log);assert mat
assert 'NO_REJECTED_NATIVE_INTERIOR_ALIAS' in log
assert 'SUPPLIED Poincare4D.ActualMarkedComparisonPhysicalRoom.markedBoundarySolidTorusTarget_holds Poincare4D.ActualMarkedComparisonPhysicalRoom.markedBoundarySolidTorusTarget' in log
ml=pathlib.Path('/Users/zeng/.codex/.chatgpt-projects/g-p-6ad1415d97d4819196422fe58fd19182/stable435/formal/.lake/packages/mathlib')
libs=[]
for m in ['Mathlib/Geometry/Manifold/LocalDiffeomorph','Mathlib/Geometry/Manifold/Diffeomorph','Mathlib/Geometry/Manifold/ChartedSpace','Mathlib/Geometry/Manifold/IsManifold/Basic','Mathlib/Topology/MetricSpace/Thickening','Mathlib/Topology/Maps/Basic','Mathlib/Topology/Separation/Hausdorff','Mathlib/Topology/MetricSpace/ProperSpace','Mathlib/Analysis/SpecialFunctions/Complex/Circle']:
 p=ml/(m+'.lean');obj=next(pathlib.Path(s)/(m+'.olean') for s in e['LEAN_PATH'].split(':') if (pathlib.Path(s)/(m+'.olean')).exists())
 libs.append({'module':m,'source':str(p),'source_sha256':sha(p),'effective_object':str(obj),'resolved_object':str(obj.resolve()),'object_sha256':sha(obj),'fresh_compile':False,'existing_official_435_library':True})
out={'verifier_sha256':sha(pathlib.Path(__file__)), 'status':'AUTHOR_VERIFIED_ACTUAL_FULL_PARAMETER_MARKED_BOUNDARY_SOLID_TORUS','raw_freeze':'330c818ff','raw_unchanged':True,'producer':'Poincare4D.ActualMarkedComparisonPhysicalRoom.markedBoundarySolidTorusTarget_holds','all_owned':'ALL'+mat[1]+'/private'+mat[2]+'/generated'+mat[3]+'/closure'+mat[4]+'/std3','actual_supplier_edges':len(re.findall(r'^USES ',log,re.M)),'exact_frozen_targets':1,'allowed_axioms':['propext','Classical.choice','Quot.sound'],'final_builds':final,'preserved_attempts':attempts,'library_bindings':libs,'reused_source_bound_existing_inputs':prior['source_bound_existing_inputs'],'inherited_room_binding_gate_unchanged':True,'inherited_inverse_binding_gate_unchanged':True,'environment_and_wrapper_unchanged':True,'provider_order_and_aliases_preserved':True,'resource_limits':e['watchdog'],'whole_parameter_source_valid':True,'native_product_ContMDiffOn':True,'every_parameter_point_local_diffeomorphism':True,'entire_open_product_open_embedding':True,'literal_marked_cap_equality_throughout_annulus':True,'all_parameter_closed_solid_torus_closed_embedding':True,'compact_physical_range':True,'successful_room_or_embedding_premise':False,'arbitrary_reparametrization':False,'Whitney_framing_or_full_original_consumer_claimed':False,'remaining':'Root specializes to the exact original marked chart/collar/source inputs. No prescribed Whitney framing, zero framing, or complete Freedman4D theorem is supplied by this generic parameter geometry.','independent_review':'pending root acceptance; author validation only'}
(root/'SOLID-TORUS-VERIFICATION.json').write_text(json.dumps(out,indent=2)+'\n')
print(out['all_owned'],len(final),'zero-warning modules',out['actual_supplier_edges'],'actual suppliers',len(libs),'primary source/object bindings')
