#!/usr/bin/env python3
"""Exact-source, native/global provider and full-owned gate bindings."""
from pathlib import Path
import hashlib,json,re,subprocess
root=Path(__file__).resolve().parent.parent
base=root.parent
h=lambda p:hashlib.sha256(p.read_bytes()).hexdigest()
cfg=json.loads((root/'environment/environment.json').read_text())
parent=json.loads((root/'environment/parent_environment.json').read_text())
paths=[Path(x) for x in cfg['LEAN_PATH'].split(':')]
assert cfg['watchdog']==parent['watchdog']
assert cfg['watchdog']['timeout_seconds']==240 and cfg['watchdog']['rss_limit_bytes']==8589934592
assert cfg['LEAN_PATH'].split(':')[0]==str(root/'objects')
assert cfg['LEAN_PATH'].split(':')[1:]==parent['LEAN_PATH'].split(':')
assert cfg['explicit_module_aliases']==parent['explicit_module_aliases']
modules=['VariablePushOffTarget','VariablePushOffZeros','VariablePushOffClassification',
         'VariablePushOffCount','VariablePushOffMain','AuditVariablePushOff']
rows=[]
for module in modules:
    source=root/'source'/(module+'.lean')
    receipt=sorted((root/'build').glob(module+'-*.json'))[-1]
    d=json.loads(receipt.read_text())
    assert d['exit_code']==0 and not d.get('watchdog_reason') and not d.get('timed_out')
    assert h(source)==d['source_sha256']==d['source_sha256_after']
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

provider_scopes={
 'actual_same_g_global_push_off':['SameGGlobalPushOffTarget','SameGGlobalPushOffAlgebra','SameGGlobalPushOffCore','SameGGlobalPushOffMain'],
 'actual_same_g_push_off_cells':['SameGPushOffCellsTarget','SameGPushOffRadius','SameGPushOffGeometry','SameGPushOffCore','SameGPushOffMain'],
 'actual_same_g_push_off_aggregate':['PushOffAggregateTarget','PushOffAggregateCore','PushOffAggregateMain'],
 'actual_compression_cap_pairing':['CapPairingCompletionCharts'],
}
providers=[]
def bind_provider(module,source,receipt):
    d=json.loads(receipt.read_text())
    assert d['exit_code']==0 and not d.get('watchdog_reason')
    assert h(source)==d['source_sha256']==d['source_sha256_after']
    assert h(Path(d['source_snapshot']))==d['source_snapshot_sha256']==d['source_sha256']
    assert h(Path(d['log_path']))==d['log_sha256']
    effective=next(q/(module+'.olean') for q in paths if (q/(module+'.olean')).exists())
    assert h(effective)==d['olean_sha256']
    providers.append(dict(module=module,source=str(source),source_sha256=h(source),receipt=str(receipt),
        effective_object=str(effective),object_sha256=h(effective)))
for scope,names in provider_scopes.items():
    p=base/scope
    for module in names:
        bind_provider(module,p/'source'/(module+'.lean'),sorted((p/'build').glob(module+'-*.json'))[-1])
# Preserve the already selected modern NativeInteriorCharts alias; do not put
# the older same-name module first or rebuild a replacement.
native=Path('/Users/zeng/Lean4D-worktrees/codex/research/git_codex/actual_native_interior_pair')
legacy_receipt=sorted((native/'build').glob('NativeInteriorCharts-*.json'))[-1]
legacy=json.loads(legacy_receipt.read_text())
assert legacy['exit_code']==0 and h(native/'NativeInteriorCharts.lean')==legacy['source_sha256']
native_effective=next(q/'NativeInteriorCharts.olean' for q in paths if (q/'NativeInteriorCharts.olean').exists())
assert h(native_effective)==h(native/'objects/NativeInteriorCharts.olean')=='a264341c3d86c0f57a17b25b8e5cc9beafac3cc7855f291ec7ade6827588a49e'
legacy_alias=dict(module='NativeInteriorCharts',source=str(native/'NativeInteriorCharts.lean'),
    source_sha256=h(native/'NativeInteriorCharts.lean'),historical_receipt=str(legacy_receipt),
    effective_object=str(native_effective),object_sha256=h(native_effective),
    provenance='Inherited modern alias preserved exactly; historical receipt has source hash and success only, no post-source/snapshot/object hashes. Not relabeled as a new source-bound compile.')
(root/'environment/preserved_legacy_alias.json').write_text(json.dumps(legacy_alias,indent=2)+'\n')
(root/'environment/explicit_providers.json').write_text(json.dumps(providers,indent=2)+'\n')

raw='b3a401a037801bc44f7bf38d233acff406e4466c'
rawpath='research/git_codex/'+root.name+'/source/VariablePushOffTarget.lean'
assert subprocess.check_output(['git','show',raw+':'+rawpath],cwd=root)==(root/'source/VariablePushOffTarget.lean').read_bytes()
git_pins={
 'actual_same_g_global_push_off':'d134d62fd2eb09b3fd41e1be10a54239908dbe5a',
 'actual_same_g_push_off_cells':'ab1009df2e154070cd416aabe6d32cfd88b86cf9',
 'actual_same_g_push_off_aggregate':'9492fbfc6ddfe11d9ad27b57591dd7d9013b236e',
}
for scope,commit in git_pins.items():
    for module in provider_scopes[scope]:
        path='research/git_codex/'+scope+'/source/'+module+'.lean'
        assert subprocess.check_output(['git','show',commit+':'+path],cwd=root)==(base/scope/'source'/(module+'.lean')).read_bytes()
(root/'environment/provider_git_pins.json').write_text(json.dumps(git_pins,indent=2)+'\n')

ad=json.loads(sorted((root/'build').glob('AuditVariablePushOff-*.json'))[-1].read_text())
log=Path(ad['log_path']).read_text()
g=re.search(r'ALL (\d+) private (\d+) generated (\d+) CLOSURE (\d+) STD3',log);assert g
uses=re.findall(r'^USES (.+)$',log,re.M);supplied=re.findall(r'^SUPPLIED (.+)$',log,re.M)
assert len(uses)==44 and len(supplied)==2
failed=[]
for f in sorted((root/'build').glob('*.json')):
    d=json.loads(f.read_text())
    if d['exit_code']!=0:
        assert Path(d['source_snapshot']).exists() and Path(d['log_path']).exists()
        failed.append(str(f))
assert len(failed)==2 and any('VariablePushOffZeros-001.json' in f for f in failed) and any('VariablePushOffClassification-001.json' in f for f in failed)
v=dict(status='AUTHOR_COMPILED_ACTUAL_VARIABLE_FIELD_PUSH_OFF_COLLISIONS',task_id='CX-SAME-G-VARIABLE-PUSH-OFF-COLLISIONS-20261101',
    final_zero_warning_module_count=6,final_modules=rows,owned=int(g[1]),private=int(g[2]),generated=int(g[3]),
    actual_dependency_closure=int(g[4]),actual_suppliers=uses,exact_raw_supplier_count=2,raw_freeze=raw,
    explicit_source_bound_providers=providers,preserved_legacy_alias=legacy_alias,provider_git_pins=git_pins,
    literal_entire_source_variable_hits_classified=True,
    source_exact_diagonal_zero_image_union_existing_fixed_delta_indexed_range=True,
    source_parts_proved_disjoint=True,zero_cap_injectivity_proved_from_original_complete_pair_orbits=True,
    physical_exact_literal_zero_cap_image_union_actual_fixed_delta_global_physical_hits=True,
    physical_parts_proved_disjoint_using_entire_cap_collision_and_opposite_Gdelta_foot=True,
    source_and_physical_finiteness_only_conditional_on_actual_zero_source_finite=True,
    actual_source_and_physical_counts_equal_zero_ncard_plus_twice_original_representative_card=True,
    SAME_G_D_h_delta_retained=True,primitive_fields_small_on_entire_S=True,
    both_closed_source_feet_use_Gdelta_not_smaller_cell_s=True,
    empty_representatives_and_empty_zero_sets_allowed=True,
    actual_global_supplier_consumed_no_success_collision_injection_or_count_input=True,
    original_whole_disk_field_existence_claimed=False,absolute_ambient_sign_claimed=False,
    prescribed_Gamma_Euler_or_boundary_linking_zero_claimed=False,original_poincare_complete=False,
    independent_mathematical_semantic_review='PENDING',
    explicit_existing_CapPairingCompletionCharts_import=True,modern_NativeInteriorCharts_preserved=True,
    no_missing_closure_constant_skipped=True,all_logs_explicitly_unignored_and_bound=True,
    finite_guards_unchanged=True,whole_library_rebuild=False,failed_attempts_preserved=failed,
    failure_diagnosis=['Zeros001: Not-equality .symm elaboration, fixed explicit reversed equality function',
      'Classification001: rintro rfl eliminated the variable name u, fixed keep equality then rewrite goal'])
(root/'VERIFICATION.json').write_text(json.dumps(v,indent=2)+'\n')
print('6finalZERO/ALL'+str(v['owned'])+'/private'+str(v['private'])+'/generated'+str(v['generated'])+
      '/closure'+str(v['actual_dependency_closure'])+'/std3;44actualsuppliers/2exactraw; TRUE variable-field physical/source counts; original theorem UNPROVED')
