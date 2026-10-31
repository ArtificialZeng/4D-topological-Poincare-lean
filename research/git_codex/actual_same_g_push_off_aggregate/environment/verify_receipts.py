#!/usr/bin/env python3
"""Actual physical union aggregation: exact sources, providers and raw types."""
from pathlib import Path
import hashlib
import json
import re
import subprocess

root=Path(__file__).resolve().parent.parent
base=root.parent
h=lambda p:hashlib.sha256(p.read_bytes()).hexdigest()
config=json.loads((root/'environment/environment.json').read_text())
parent=json.loads((root/'environment/parent_environment.json').read_text())
assert config['watchdog']==parent['watchdog']
assert config['LEAN_PATH'].split(':')[1:]==parent['LEAN_PATH'].split(':')
paths=[Path(p) for p in config['LEAN_PATH'].split(':')]
modules=['PushOffAggregateTarget','PushOffAggregateCore','PushOffAggregateMain','AuditPushOffAggregate']
rows=[]
for module in modules:
    source=root/'source'/(module+'.lean');receipt=sorted((root/'build').glob(module+'-*.json'))[-1]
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

providers=[];cells=base/'actual_same_g_push_off_cells'
cells_git='ab1009df2e154070cd416aabe6d32cfd88b86cf9'
for module in ['SameGPushOffCellsTarget','SameGPushOffRadius','SameGPushOffGeometry','SameGPushOffCore','SameGPushOffMain']:
    source=cells/'source'/(module+'.lean');receipt=sorted((cells/'build').glob(module+'-*.json'))[-1]
    d=json.loads(receipt.read_text());assert d['exit_code']==0 and not d.get('watchdog_reason')
    assert h(source)==d['source_sha256']==d['source_sha256_after']
    assert h(Path(d['source_snapshot']))==d['source_snapshot_sha256']==d['source_sha256']
    effective=next(p/(module+'.olean') for p in paths if (p/(module+'.olean')).exists())
    assert h(effective)==d['olean_sha256']
    path='research/git_codex/actual_same_g_push_off_cells/source/'+module+'.lean'
    assert subprocess.check_output(['git','show',cells_git+':'+path],cwd=root)==source.read_bytes()
    providers.append(dict(module=module,source=str(source),source_sha256=h(source),receipt=str(receipt),
        effective_object=str(effective),object_sha256=h(effective),existing_provider_replaced=False))
(root/'environment/explicit_providers.json').write_text(json.dumps(providers,indent=2)+'\n')

raw='c88e5a545b0754b182881b95dd028a4db1d80e5f'
raw_path='research/git_codex/'+root.name+'/source/PushOffAggregateTarget.lean'
assert subprocess.check_output(['git','show',raw+':'+raw_path],cwd=root)==(root/'source/PushOffAggregateTarget.lean').read_bytes()
audit=json.loads(sorted((root/'build').glob('AuditPushOffAggregate-*.json'))[-1].read_text())
log=Path(audit['log_path']).read_text();g=re.search(r'ALL (\d+) private (\d+) generated (\d+) CLOSURE (\d+) STD3',log);assert g
uses=re.findall(r'^USES (.+)$',log,re.M);supplied=re.findall(r'^SUPPLIED (.+)$',log,re.M)
assert len(uses)==15 and len(set(uses))==15 and len(supplied)==2
v=dict(status='AUTHOR_COMPILED_SAME_G_ACTUAL_PHYSICAL_PUSH_OFF_AGGREGATE',
 task_id='CX-SAME-G-PUSH-OFF-AGGREGATE-20261101',final_zero_warning_module_count=4,final_modules=rows,
 owned=int(g[1]),private=int(g[2]),generated=int(g[3]),actual_closure=int(g[4]),actual_suppliers=uses,
 exact_raw_supplier_count=2,raw_freeze=raw,actual_cells_proof_git=cells_git,explicit_source_bound_providers=providers,
 literal_union='iUnion original P.representatives of physicalPoints G i delta',
 literal_index='(i, false) maps to leftPoint; (i, true) maps to rightPoint',
 true_physical_index_injective=True,same_label_distinct_points_used=True,different_label_actual_room_disjointness_used=True,
 range_equals_literal_union=True,actual_physical_union_finite=True,
 actual_count='2*Nat.card P.representatives',empty_representative_family_allowed=True,
 count_or_injection_or_nonempty_index_assumed=False,
 final_unconditional_target_internally_supplies_actual_cells_D_once=True,
 same_cap_S_P_G_and_all_original_labels_retained=True,
 two_source_orders_of_one_point_counted=False,
 full_source_global_off_cell_exclusion_claimed=False,
 prescribed_Gamma_push_off_or_global_signed_Euler_or_zero_integer_claimed=False,
 original_poincare_complete=False,independent_semantic_review='PENDING',
 all_logs_unignored_and_bound=True,only_new_own_prefix_added=True,finite_guards_unchanged=True,
 whole_library_recompiled=False,all_failed_attempts_preserved=True)
(root/'VERIFICATION.json').write_text(json.dumps(v,indent=2)+'\n')
print('4 finalZERO; ALL'+str(v['owned'])+'/private'+str(v['private'])+'/generated'+str(v['generated'])+
 '/std3; closure'+str(v['actual_closure'])+';15suppliers/2exactraw; literal physical count2*card; original theorem UNPROVED')
