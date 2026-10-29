#!/usr/bin/env python3
"""Exact frozen room factory, all owned objects, inherited environment, actual input bindings."""
import hashlib,json,pathlib,re,subprocess
root=pathlib.Path(__file__).resolve().parent.parent
sha=lambda p:hashlib.sha256(p.read_bytes()).hexdigest()
epath=root/'environment/environment.json';e=json.loads(epath.read_text())
parent_path=root/'environment/parent_environment.json';parent=json.loads(parent_path.read_text())
parent_scope=root.parent/'actual_original_same_cap_boundary_frame'
assert e['LEAN_PATH']==str(root/'objects')+':'+parent['LEAN_PATH']
assert {k:v for k,v in e.items() if k!='LEAN_PATH'}=={k:v for k,v in parent.items() if k!='LEAN_PATH'}
assert (root/'environment/build.py').read_bytes()==(parent_scope/'environment/build.py').read_bytes()
assert e['watchdog']['timeout_seconds']==240 and e['watchdog']['rss_limit_bytes']==8589934592
mods=['MarkedComparisonRoomTarget','MarkedComparisonRoomCore','MarkedComparisonRoomMain','MarkedComparisonRoomAudit']
assert set(mods)=={p.stem for p in (root/'source').glob('*.lean')}
final=[]
for m in mods:
 f=sorted((root/'build').glob(m+'-*.json'))[-1];d=json.loads(f.read_text())
 assert d['exit_code']==0 and not d.get('watchdog_reason'),f
 assert '-DmaxHeartbeats=8000000' in d['command'] and d['command'][0]==e['lean']
 for key,path in [('source_sha256',root/'source'/(m+'.lean')),('source_sha256_after',root/'source'/(m+'.lean')),('source_snapshot_sha256',pathlib.Path(d['source_snapshot'])),('log_sha256',pathlib.Path(d['log_path'])),('olean_sha256',pathlib.Path(d['olean_path'])),('environment_sha256',epath),('environment_sha256_after',epath),('environment_sha256',pathlib.Path(d['environment_snapshot'])),('wrapper_sha256',root/'environment/build.py')]:
  assert sha(path)==d[key],(m,key)
 log=pathlib.Path(d['log_path']).read_text();assert not re.search(r'warning:|error:|sorryAx',log),m
 final.append({'module':m,'receipt':str(f.relative_to(root)),'receipt_sha256':sha(f),'source_sha256':d['source_sha256'],'object_sha256':d['olean_sha256'],'exit_code':0,'warnings':0,'source_snapshot_log_environment_wrapper_object_bound':True})
raw='research/git_codex/actual_marked_comparison_physical_room/source/MarkedComparisonRoomTarget.lean'
assert subprocess.check_output(['git','show','e0d19ea08:'+raw],cwd=root)==(root/'source/MarkedComparisonRoomTarget.lean').read_bytes()
normalized='research/git_codex/actual_original_same_cap_boundary_frame/source/NormalizedMarkedComparisonTarget.lean'
assert subprocess.check_output(['git','show','6108889289:'+normalized],cwd=root)==(parent_scope/'source/NormalizedMarkedComparisonTarget.lean').read_bytes()
log=(root/'build/MarkedComparisonRoomAudit-001.log').read_text()
mat=re.search(r'ALL (\d+) private (\d+) generated (\d+) CLOSURE (\d+) STD3',log);assert mat
assert 'NO_REJECTED_NATIVE_INTERIOR_ALIAS' in log
assert 'SUPPLIED Poincare4D.ActualMarkedComparisonPhysicalRoom.markedComparisonRoomTarget_holds Poincare4D.ActualMarkedComparisonPhysicalRoom.markedComparisonRoomTarget' in log
bindings=[]
providers=[(parent_scope,['NormalizedMarkedComparisonTarget','MarkedBoundaryFrameTarget','NativeFreeBoundaryJetTarget','OriginalMarkedBoundaryTarget']),
 (pathlib.Path('/Users/zeng/Lean4D-worktrees/codex/research/git_codex/actual_global_plumbing_compatibility'),['GlobalPlumbingTarget'])]
for base,ms in providers:
 for m in ms:
  source=base/'source'/(m+'.lean');f=sorted((base/'build').glob(m+'-*.json'))[-1];d=json.loads(f.read_text())
  assert d['exit_code']==0 and not d.get('watchdog_reason')
  assert sha(source)==d['source_sha256']==d['source_sha256_after']==sha(pathlib.Path(d['source_snapshot']))
  obj=next(pathlib.Path(p)/(m+'.olean') for p in e['LEAN_PATH'].split(':') if (pathlib.Path(p)/(m+'.olean')).exists())
  assert obj==pathlib.Path(d['olean_path']) and sha(obj)==d['olean_sha256']
  lp=pathlib.Path(d['log_path']);assert sha(lp)==d['log_sha256'] and not re.search(r'warning:|error:|sorryAx',lp.read_text())
  bindings.append({'module':m,'source':str(source),'source_sha256':sha(source),'receipt':str(f),'receipt_sha256':sha(f),'object':str(obj),'object_sha256':sha(obj),'fresh_compile':False,'source_snapshot_log_object_bound':True})
ml=pathlib.Path('/Users/zeng/.codex/.chatgpt-projects/g-p-6ad1415d97d4819196422fe58fd19182/stable435/formal/.lake/packages/mathlib')
libs=[]
for m in ['Mathlib/Geometry/Manifold/LocalDiffeomorph','Mathlib/Geometry/Manifold/ContMDiff/Basic','Mathlib/Geometry/Manifold/ChartedSpace','Mathlib/Geometry/Manifold/IsManifold/Basic','Mathlib/Topology/MetricSpace/Thickening']:
 src=ml/(m+'.lean')
 obj=next(pathlib.Path(p)/(m+'.olean') for p in e['LEAN_PATH'].split(':') if (pathlib.Path(p)/(m+'.olean')).exists())
 libs.append({'module':m,'source':str(src),'source_sha256':sha(src),'effective_object':str(obj),'resolved_object':str(obj.resolve()),'object_sha256':sha(obj),'fresh_compile':False,'existing_official_435_library':True})
out={'task':'CX-MARKED-COMPARISON-PHYSICAL-ROOM','status':'AUTHOR_VERIFIED_ACTUAL_MARKED_COMPARISON_PHYSICAL_ROOM','raw_freeze':'e0d19ea08','raw_unchanged':True,'full_comparison_raw':'6108889289','full_comparison_raw_unchanged':True,'producer':'Poincare4D.ActualMarkedComparisonPhysicalRoom.markedComparisonRoomTarget_holds','all_owned':'ALL'+mat[1]+'/private'+mat[2]+'/generated'+mat[3]+'/closure'+mat[4]+'/std3','actual_supplier_edges':len(re.findall(r'^USES ',log,re.M)),'exact_raw_targets':1,'allowed_axioms':['propext','Classical.choice','Quot.sound'],'final_builds':final,'source_bound_existing_inputs':bindings,'native_library_bindings':libs,'parent_environment_snapshot_sha256':sha(parent_path),'parent_provider_order_and_aliases_preserved':True,'wrapper_identical_to_parent':True,'resource_limits':e['watchdog'],'ordinary_real_ContDiffOn':True,'actual_G_zero_and_marked_boundary_eq_used':True,'all_circle_source_membership_used':True,'uniform_positive_whole_circle_ball_radius':True,'differentiation_outside_actual_partial_map_domains':False,'successful_room_or_smoothness_input':False,'hd_or_hfree_extra_input':False,'full_normalized_comparison_proved':False,'original_theorem_proved':False,'remaining':'Root full comparison still must supply the actual real normal transition/quotient diagram and marked-section comparison; this room leaf supplies all eight physical room fields.','independent_review':'pending root acceptance; author validation only'}
(root/'VERIFICATION.json').write_text(json.dumps(out,indent=2)+'\n')
print(out['all_owned'],len(final),'zero-warning modules',out['actual_supplier_edges'],'suppliers',len(bindings),'input bindings','ROOM FACTORY SUPPLIED')
