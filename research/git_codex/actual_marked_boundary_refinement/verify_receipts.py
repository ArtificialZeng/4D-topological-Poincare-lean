#!/usr/bin/env python3
"""Exact frozen strict refinement, official objects, actual whole-obstacle/source suppliers."""
import pathlib,json,hashlib,re,subprocess,gzip
root=pathlib.Path(__file__).resolve().parent
sha=lambda p:hashlib.sha256(p.read_bytes()).hexdigest()
epath=root/'environment/environment.json';e=json.loads(epath.read_text())
parent=root.parent/'actual_original_marked_boundary_isolation';pe=json.loads((root/'environment/parent_environment.json').read_text())
parent_room_receipt=json.loads((parent/'build/MarkedBoundaryAvoidanceRoomCore-002.json').read_text())
assert (root/'environment/parent_environment.json').read_bytes()==pathlib.Path(parent_room_receipt['environment_snapshot']).read_bytes()
assert e['LEAN_PATH']==str(root/'objects')+':'+pe['LEAN_PATH']
assert {k:v for k,v in e.items() if k!='LEAN_PATH'}=={k:v for k,v in pe.items() if k!='LEAN_PATH'}
assert sha(root/'environment/build.py')==parent_room_receipt['wrapper_sha256']
assert e['watchdog']['timeout_seconds']==240 and e['watchdog']['rss_limit_bytes']==8589934592
raw='2a2a0b9cdd00fe0281f64bfc4700aeff7e3980de'
rawpath='research/git_codex/actual_original_marked_boundary_isolation/source/MarkedBoundaryIsolationTarget.lean'
assert subprocess.check_output(['git','show',raw+':'+rawpath],cwd=root)==(parent/'source/MarkedBoundaryIsolationTarget.lean').read_bytes()
mods=['BoundaryRefinementCore','BoundaryRefinementMain','BoundaryRefinementAudit'];final=[];attempts=[]
for m in mods:
 rs=sorted((root/'build').glob(m+'-*.json'));assert rs,m
 for f in rs:
  d=json.loads(f.read_text())
  assert d['source_sha256']==d['source_sha256_after']==d['source_snapshot_sha256']==sha(pathlib.Path(d['source_snapshot']))
  lp=pathlib.Path(d['log_path']);gz=lp.with_suffix('.log.gz')
  if lp.exists():assert sha(lp)==d['log_sha256']
  else:assert gz.exists() and hashlib.sha256(gzip.decompress(gz.read_bytes())).hexdigest()==d['log_sha256']
  if gz.exists():assert hashlib.sha256(gzip.decompress(gz.read_bytes())).hexdigest()==d['log_sha256']
  assert sha(epath)==d['environment_sha256']==d['environment_sha256_after']==sha(pathlib.Path(d['environment_snapshot']))
  assert sha(root/'environment/build.py')==d['wrapper_sha256']
  assert d['command'][0]==e['lean'] and '-DmaxHeartbeats=8000000' in d['command']
  attempts.append({'receipt':str(f.relative_to(root)),'receipt_sha256':sha(f),'exit_code':d['exit_code'],'source_snapshot_log_environment_wrapper_bound':True,'lossless_compressed_log':str(gz.relative_to(root)) if gz.exists() else None,'compressed_log_sha256':sha(gz) if gz.exists() else None})
 f=rs[-1];d=json.loads(f.read_text());assert d['exit_code']==0 and not d.get('watchdog_reason'),m
 assert sha(root/'source'/(m+'.lean'))==d['source_sha256']
 assert sha(pathlib.Path(d['olean_path']))==d['olean_sha256']
 log=pathlib.Path(d['log_path']).read_text();assert not re.search(r'warning:|error:|sorryAx',log),m
 final.append({'module':m,'receipt':str(f.relative_to(root)),'receipt_sha256':sha(f),'source_sha256':d['source_sha256'],'object_sha256':d['olean_sha256'],'warnings':0,'exit_code':0})
log=pathlib.Path(json.loads((root/final[-1]['receipt']).read_text())['log_path']).read_text()
g=re.search(r'ALL (\d+) private (\d+) generated (\d+) CLOSURE (\d+) STD3',log);assert g
assert 'NO_REJECTED_NATIVE_INTERIOR_ALIAS' in log
assert 'SUPPLIED Poincare4D.ActualMarkedBoundaryRefinement.markedBoundaryRefinementTarget_holds Poincare4D.ActualOriginalMarkedBoundaryIsolation.markedBoundaryRefinementTarget' in log
bindings=[]
for m in ['MarkedBoundaryIsolationTarget','BoundaryObstacleCore','MarkedBoundaryAvoidanceRoomCore']:
 f=sorted((parent/'build').glob(m+'-*.json'))[-1];d=json.loads(f.read_text());src=parent/'source'/(m+'.lean')
 assert d['exit_code']==0 and not d.get('watchdog_reason')
 assert sha(src)==d['source_sha256']==d['source_sha256_after']==sha(pathlib.Path(d['source_snapshot']))
 assert sha(pathlib.Path(d['log_path']))==d['log_sha256']
 assert sha(pathlib.Path(d['environment_snapshot']))==d['environment_sha256']==sha(root/'environment/parent_environment.json')
 assert sha(root/'environment/build.py')==d['wrapper_sha256']
 assert not re.search(r'warning:|error:|sorryAx',pathlib.Path(d['log_path']).read_text())
 obj=next(pathlib.Path(p)/(m+'.olean') for p in e['LEAN_PATH'].split(':') if (pathlib.Path(p)/(m+'.olean')).exists())
 assert obj==pathlib.Path(d['olean_path']) and sha(obj)==d['olean_sha256']
 bindings.append({'module':m,'source':str(src),'source_sha256':sha(src),'receipt':str(f),'receipt_sha256':sha(f),'object':str(obj),'object_sha256':sha(obj),'fresh_compile':False,'source_snapshot_log_object_bound':True})
# Read-only binding to the already accepted actual marked solid-torus producer/raw.
old=root.parent/'actual_marked_comparison_physical_room'
for n in ['source/MarkedBoundarySolidTorusTarget.lean','source/MarkedBoundarySolidTorusCore.lean','source/MarkedBoundarySolidTorusMain.lean','source/MarkedBoundarySolidTorusAudit.lean','SOLID-TORUS-VERIFICATION.json']:
 assert subprocess.check_output(['git','show','b14ab12ab:'+str(pathlib.Path('research/git_codex/actual_marked_comparison_physical_room')/n)],cwd=root)==(old/n).read_bytes()
prior=json.loads((old/'SOLID-TORUS-VERIFICATION.json').read_text())
for x in prior['final_builds']:
 src=old/'source'/(x['module']+'.lean');r=old/x['receipt'];d=json.loads(r.read_text())
 assert sha(src)==x['source_sha256'] and sha(r)==x['receipt_sha256']
 obj=next(pathlib.Path(p)/(x['module']+'.olean') for p in e['LEAN_PATH'].split(':') if (pathlib.Path(p)/(x['module']+'.olean')).exists())
 assert sha(obj)==x['object_sha256']==d['olean_sha256']
ml=pathlib.Path('/Users/zeng/.codex/.chatgpt-projects/g-p-6ad1415d97d4819196422fe58fd19182/stable435/formal/.lake/packages/mathlib');libs=[]
for m in ['Mathlib/Logic/Equiv/PartialEquiv','Mathlib/Topology/MetricSpace/Thickening','Mathlib/Topology/Maps/Basic','Mathlib/Topology/Separation/Hausdorff','Mathlib/Geometry/Manifold/ContMDiff/Basic','Mathlib/Geometry/Manifold/ContMDiff/Defs','Mathlib/Analysis/SpecialFunctions/Complex/Circle']:
 src=ml/(m+'.lean');obj=next(pathlib.Path(p)/(m+'.olean') for p in e['LEAN_PATH'].split(':') if (pathlib.Path(p)/(m+'.olean')).exists())
 libs.append({'module':m,'source':str(src),'source_sha256':sha(src),'effective_object':str(obj),'resolved_object':str(obj.resolve()),'object_sha256':sha(obj),'fresh_compile':False})
out={'status':'AUTHOR_VERIFIED_ACTUAL_SAME_MARKING_STRICT_BOUNDARY_REFINEMENT','raw_freeze':raw,'raw_unchanged':True,'producer':'Poincare4D.ActualMarkedBoundaryRefinement.markedBoundaryRefinementTarget_holds','all_owned':'ALL'+g[1]+'/private'+g[2]+'/generated'+g[3]+'/closure'+g[4]+'/std3','actual_supplier_edges':len(re.findall(r'^USES ',log,re.M)),'exact_frozen_targets':1,'allowed_axioms':['propext','Classical.choice','Quot.sound'],'final_builds':final,'preserved_attempts':attempts,'source_bound_actual_inputs':bindings,'native_library_bindings':libs,'prior_solid_torus_scope_unchanged':True,'parent_environment_snapshot_sha256':sha(root/'environment/parent_environment.json'),'parent_aliases_provider_order_and_guards_preserved':True,'resource_limits':e['watchdog'],'same_stored_S_cap_chart_beta_and_function':True,'strict_delta_lt_old_half_and_radius_lt_old':True,'whole_product_avoids_whole_cap_and_opposing_obstacles':True,'genuine_child_open_embedding_and_closed_parameter_embedding':True,'whole_cap_zero_axis_recognition_via_true_chart_source_injectivity':True,'closed_parameter_range_clear':True,'successful_refinement_or_finite_avoidance_premise':False,'original_T_hT_w_or_Whitney_framing_or_full_theorem_claimed':False,'independent_review':'root pending; author validation only','verifier_sha256':sha(pathlib.Path(__file__))}
(root/'VERIFICATION.json').write_text(json.dumps(out,indent=2)+'\n');print(out['all_owned'],len(final),'zero-warning modules',out['actual_supplier_edges'],'actual suppliers',len(bindings),'source-bound actual inputs')
