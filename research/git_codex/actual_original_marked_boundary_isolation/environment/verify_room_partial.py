#!/usr/bin/env python3
"""The compact whole cap/g obstacle leaf only; refinement/original remain unproved."""
from pathlib import Path
import json,hashlib,re,subprocess
root=Path(__file__).resolve().parent.parent
h=lambda p:hashlib.sha256(p.read_bytes()).hexdigest()
e=json.loads((root/'environment/environment.json').read_text());parent=root.parent/'actual_original_marked_boundary_solid_torus';pe=json.loads((parent/'environment/environment.json').read_text())
assert e['LEAN_PATH']==str(root/'objects')+':'+pe['LEAN_PATH'] and e['explicit_module_aliases']==pe['explicit_module_aliases'] and e['watchdog']==pe['watchdog']
final=[]
for m in ['MarkedBoundaryIsolationTarget','BoundaryObstacleCore','MarkedBoundaryAvoidanceRoomCore','AuditBoundaryAvoidanceRoom']:
 p=sorted((root/'build').glob(m+'-*.json'))[-1];d=json.loads(p.read_text());assert d['exit_code']==0 and not d.get('watchdog_reason')
 for k,q in [('source_sha256',root/'source'/(m+'.lean')),('source_sha256_after',root/'source'/(m+'.lean')),('source_snapshot_sha256',Path(d['source_snapshot'])),('log_sha256',Path(d['log_path'])),('olean_sha256',Path(d['olean_path'])),('environment_sha256',root/'environment/environment.json'),('environment_sha256_after',root/'environment/environment.json'),('environment_sha256',Path(d['environment_snapshot'])),('wrapper_sha256',root/'environment/build.py')]:assert h(q)==d[k],(m,k)
 log=Path(d['log_path']).read_text();assert not re.search(r'warning:|error:|sorryAx',log),m
 obj=next(Path(p)/(m+'.olean') for p in e['LEAN_PATH'].split(':') if (Path(p)/(m+'.olean')).exists());assert h(obj)==d['olean_sha256']
 final.append(dict(module=m,receipt=str(p),source_sha256=d['source_sha256'],object_sha256=d['olean_sha256'],effective_object=str(obj),warnings=0))
sha='2a2a0b9cdd00fe0281f64bfc4700aeff7e3980de';src='research/git_codex/'+root.name+'/source/MarkedBoundaryIsolationTarget.lean';assert subprocess.check_output(['git','show',sha+':'+src],cwd=root)==(root/'source/MarkedBoundaryIsolationTarget.lean').read_bytes()
pv=parent/'VERIFICATION.json';assert subprocess.check_output(['git','show','b0d7621798ca3725e8e206895fb20bfdeee063cd:research/git_codex/'+parent.name+'/VERIFICATION.json'],cwd=root)==pv.read_bytes();assert json.loads(pv.read_text())['independent_semantic_review'].startswith('PASS_WITH_SCOPE')
gate=Path(json.loads(sorted((root/'build').glob('AuditBoundaryAvoidanceRoom-*.json'))[-1].read_text())['log_path']).read_text();g=re.search(r'ALL (\d+) private (\d+) generated (\d+) CLOSURE (\d+) STD3',gate);assert g
assert 'SUPPLIED boundaryObstacleTarget' in gate and 'UNSUPPLIED markedBoundaryRefinementTarget' in gate and 'ORIGINAL_CONSUMER_NOT_YET_FROZEN' in gate
v=dict(status='AUTHOR_COMPILED_REAL_COMPACT_OBSTACLE_AND_STRICT_PHYSICAL_ROOM_CHECKPOINT',all_owned=f'ALL{g[1]}/private{g[2]}/generated{g[3]}/closure{g[4]}/std3/no_unsafe',final_zero_warning_modules=final,actual_supplier_count=len(re.findall(r'^USES ',gate,re.M)),raw_freeze=sha,actual_compact_whole_cap_g_obstacle_and_boundary_disjointness_proved=True,actual_strict_smaller_whole_product_clear_room_proved=True,strict_marked_refinement_producer_supplied=False,whole_cap_zero_axis_recognition_supplied=False,original_consumer_supplied_in_this_checkpoint=False,current_original_raw='b21022a0167cc35413201a624f147312f28ce2d7',current_external_full_refinement_proof_available='75ead4c67bd367c0ef61f8827b1e460fa9d405f6',full_task_complete=False,original_poincare_complete=False,parent_handoff='b0d7621798ca3725e8e206895fb20bfdeee063cd',parent_verification_sha256=h(pv),scope_note='ALL includes raw record projections; real obstacle and strict whole-product room supplied here. New external generic refinement75ead4c and conditional originalcaa53d4 are now available for root final assembly; this room checkpoint is not that final original assembly.',failed_attempts_preserved=True,finite_guards_unchanged=True)
(root/'ROOM_PARTIAL_VERIFICATION.json').write_text(json.dumps(v,indent=2)+'\n');print(v['all_owned'],'4 clean modules;',v['actual_supplier_count'],'actual suppliers; FULL REFINEMENT AND ORIGINAL CONSUMER UNSUPPLIED')
