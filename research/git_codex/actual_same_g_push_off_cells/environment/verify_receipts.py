#!/usr/bin/env python3
"""Source-bound actual SAME-G whole-source push-off validation."""
from pathlib import Path
import hashlib
import json
import re
import subprocess

root=Path(__file__).resolve().parent.parent
h=lambda p:hashlib.sha256(p.read_bytes()).hexdigest()
config=json.loads((root/'environment/environment.json').read_text())
parent=json.loads((root/'environment/parent_environment.json').read_text())
assert config['watchdog']==parent['watchdog']
assert config['LEAN_PATH'].split(':')[1:]==parent['LEAN_PATH'].split(':')
paths=[Path(p) for p in config['LEAN_PATH'].split(':')]
modules=['SameGPushOffCellsTarget','SameGPushOffRadius','SameGPushOffGeometry',
         'SameGPushOffCore','SameGPushOffMain','AuditSameGPushOffCells']
rows=[]
for module in modules:
    source=root/'source'/(module+'.lean')
    receipt=sorted((root/'build').glob(module+'-*.json'))[-1]
    d=json.loads(receipt.read_text())
    assert d['exit_code']==0 and not d.get('watchdog_reason') and not d.get('timed_out')
    assert d['source_sha256']==d['source_sha256_after']==h(source)
    assert h(Path(d['source_snapshot']))==d['source_snapshot_sha256']==d['source_sha256']
    assert h(Path(d['log_path']))==d['log_sha256']
    assert h(root/'environment/build.py')==d['wrapper_sha256']
    assert h(Path(d['environment_snapshot']))==d['environment_sha256']
    assert h(root/'environment/environment.json')==d['environment_sha256_after']==d['environment_sha256']
    effective=next(p/(module+'.olean') for p in paths if (p/(module+'.olean')).exists())
    assert h(effective)==d['olean_sha256']==h(Path(d['olean_path']))
    assert not re.search(r'warning:|error:|sorryAx',Path(d['log_path']).read_text())
    assert subprocess.run(['git','check-ignore','--quiet',d['log_path']],cwd=root).returncode==1
    rows.append(dict(module=module,receipt=str(receipt),source_sha256=d['source_sha256'],
        object_sha256=d['olean_sha256'],log_sha256=d['log_sha256'],warnings=0))

providers=[]
for module in ['GlobalPlumbingTarget','FinitePlumbingRoomsTarget','FiniteRoomRadius',
               'DoublePointPlumbingTarget','IsolatedDoublePointTarget']:
    effective=next(p/(module+'.olean') for p in paths if (p/(module+'.olean')).exists())
    scope=effective.parent.parent
    source=scope/'source'/(module+'.lean')
    receipt=sorted((scope/'build').glob(module+'-*.json'))[-1]
    d=json.loads(receipt.read_text())
    assert d['exit_code']==0 and not d.get('watchdog_reason')
    assert h(source)==d['source_sha256']==d['source_sha256_after']
    assert h(Path(d['source_snapshot']))==d['source_snapshot_sha256']==d['source_sha256']
    assert h(effective)==d['olean_sha256']
    providers.append(dict(module=module,source=str(source),source_sha256=h(source),receipt=str(receipt),
        effective_object=str(effective),object_sha256=h(effective),existing_provider_replaced=False))
(root/'environment/explicit_providers.json').write_text(json.dumps(providers,indent=2)+'\n')
raw='ec4423fd5736072c0ae6eae2fd80f65da296d29b'
raw_path='research/git_codex/'+root.name+'/source/SameGPushOffCellsTarget.lean'
assert subprocess.check_output(['git','show',raw+':'+raw_path],cwd=root)==(root/'source/SameGPushOffCellsTarget.lean').read_bytes()
audit=json.loads(sorted((root/'build').glob('AuditSameGPushOffCells-*.json'))[-1].read_text())
log=Path(audit['log_path']).read_text();g=re.search(r'ALL (\d+) private (\d+) generated (\d+) CLOSURE (\d+) STD3',log);assert g
uses=re.findall(r'^USES (.+)$',log,re.M);assert len(uses)==26 and len(set(uses))==26
assert 'SUPPLIED Poincare4D.ActualSameGPushOffCells.sameGPushOffCellsTarget_holds Poincare4D.ActualSameGPushOffCells.sameGPushOffCellsTarget' in log
v=dict(status='AUTHOR_COMPILED_ACTUAL_SAME_G_WHOLE_SOURCE_PUSH_OFF_CELLS',task_id='CX-SAME-G-ACTUAL-PUSH-OFF-CELLS-20261101',
 final_zero_warning_module_count=6,final_modules=rows,owned=int(g[1]),private=int(g[2]),generated=int(g[3]),actual_closure=int(g[4]),
 actual_suppliers=uses,exact_raw_supplier_count=1,raw_freeze=raw,explicit_source_bound_providers=providers,
 same_current_cap_S_P_G_H_and_original_labels=True,same_P_chart_and_G_jets_rooms_used=True,
 actual_uniform_s_and_epsilon_chosen_internally_from_finite_actual_A_B_norms=True,
 empty_representative_family_allowed=True,successful_radius_collision_or_count_input=False,
 actual_original_source_interiors=True,entire_u_closed_disk_control=True,entire_original_cap_source_collision_iff=True,
 left_unique_offset_source='(-A_left delta, y+B_left delta)',right_unique_offset_source='(-A_right delta, x+B_right delta)',
 incidence_set_pair_order='(original cap source z, actual push offset u)',
 actual_source_pair_sets_singleton_and_ncard_one=True,
 two_same_room_physical_points_distinct_for_nonzero_delta=True,
 different_original_labels_physical_points_disjoint_by_actual_room_pairwise=True,
 actual_point_chart_coordinates_left='(0,B_left delta)',actual_point_chart_coordinates_right='(B_right delta,0)',
 Qself_or_Pcap_chart_reselection_used=False,native_sign_or_ambient_orientation_identification_claimed=False,
 global_off_cell_or_diagonal_zero_accounting_claimed=False,
 prescribed_Gamma_boundary_push_off_or_Euler_integer_zero_claimed=False,original_poincare_complete=False,
 independent_semantic_review='PENDING',all_logs_unignored_and_bound=True,
 only_new_own_prefix_added=True,finite_guards_unchanged=True,whole_library_recompiled=False,all_failed_attempts_preserved=True)
(root/'VERIFICATION.json').write_text(json.dumps(v,indent=2)+'\n')
print('6 finalZERO; ALL'+str(v['owned'])+'/private'+str(v['private'])+'/generated'+str(v['generated'])+
 '/std3; closure'+str(v['actual_closure'])+';26suppliers/1exactraw; actual whole-S collisions; original theorem UNPROVED')
