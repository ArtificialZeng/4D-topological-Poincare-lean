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
extra=cfg['explicit_extra_provider_prefixes']
assert cfg['LEAN_PATH'].split(':')==[str(root/'objects')]+extra+parent['LEAN_PATH'].split(':')
assert len(extra)==6 and len(set(extra))==6 and not set(extra).intersection(parent['LEAN_PATH'].split(':'))
assert cfg['explicit_module_aliases']==parent['explicit_module_aliases']
# New module names are checked against every inherited prefix, without
# scanning/hashing the whole library or replacing any older same-name object.
new_names=[]
for provider in extra:
    for obj in Path(provider).rglob('*.olean'):
        relative=obj.relative_to(provider)
        assert not any((Path(old)/relative).exists() for old in parent['LEAN_PATH'].split(':'))
        new_names.append(str(relative))
assert len(new_names)==29 and len(set(new_names))==29
(root/'environment/new_provider_module_names.json').write_text(json.dumps({'count':len(new_names),'names':new_names,'inherited_name_collisions':[]},indent=2)+'\n')
modules=['ActualVariableEulerTarget','ActualVariableEulerTranslation','ActualVariableEulerOperators',
         'ActualVariableEulerSplit','ActualVariableEulerSum','ActualVariableEulerMain','AuditActualVariableEuler']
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
 'actual_same_g_push_off_native_sign':['SameGPushNativeCalculus','SameGPushNativePlaneCalculus','SameGPushNativeJet',
    'SameGPushNativeQuotient','SameGPushNativeCoordinates','SameGPushNativeTarget','SameGPushNativeRooms',
    'SameGPushNativeFreeDifferential','SameGPushNativePushDifferential','SameGPushNativeCore','SameGPushNativeSign','SameGPushNativeMain'],
 'actual_same_g_global_signed_push_off':['GlobalSignedPushOffTarget','GlobalSignedPushOffBounds','GlobalSignedPushOffHits','GlobalSignedPushOffSum','GlobalSignedPushOffMain'],
 'actual_same_g_variable_push_off_collisions':['VariablePushOffTarget','VariablePushOffZeros','VariablePushOffClassification','VariablePushOffCount','VariablePushOffMain'],
 'actual_same_g_variable_push_off_diagonal':['VariableDiagonalTarget','VariableDiagonalCore','VariableDiagonalTransverse','VariableDiagonalMain'],
 'actual_boundary_integer_degree_bridge':['BoundaryIntegerDegreeTarget','BoundaryIntegerDegreeCore','BoundaryIntegerDegreeMain'],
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

raw='f5a66b7edb97d9ed330d93ef4c7677e9eb9fa5b2'
rawpath='research/git_codex/'+root.name+'/source/ActualVariableEulerTarget.lean'
assert subprocess.check_output(['git','show',raw+':'+rawpath],cwd=root)==(root/'source/ActualVariableEulerTarget.lean').read_bytes()
git_pins={
 'actual_same_g_global_push_off':'d134d62fd2eb09b3fd41e1be10a54239908dbe5a',
 'actual_same_g_push_off_cells':'ab1009df2e154070cd416aabe6d32cfd88b86cf9',
 'actual_same_g_push_off_aggregate':'9492fbfc6ddfe11d9ad27b57591dd7d9013b236e',
 'actual_same_g_push_off_native_sign':'19cde79b340b8bcdb27c004d13fcca8234bbd7ff',
 'actual_same_g_global_signed_push_off':'ec3851c6c1e142719ea3f5bddb65da9bb3353563',
 'actual_same_g_variable_push_off_collisions':'76c4ea2761a2bc7b9e7ec84dda3b8b89cbc015fe',
 'actual_same_g_variable_push_off_diagonal':'29cdf3b70a4e3cc8ded68e9626da4b5c3f7fdedb',
 'actual_boundary_integer_degree_bridge':'283eb6632a0a7ac8e0b8591c18a3c7bf3f05b5b6',
}
for scope,commit in git_pins.items():
    for module in provider_scopes[scope]:
        path='research/git_codex/'+scope+'/source/'+module+'.lean'
        assert subprocess.check_output(['git','show',commit+':'+path],cwd=root)==(base/scope/'source'/(module+'.lean')).read_bytes()
(root/'environment/provider_git_pins.json').write_text(json.dumps(git_pins,indent=2)+'\n')

# Preserve the root's explicit inherited cached-library provenance. Verify
# current effective objects and archived manifest, but do not manufacture
# fresh source-to-object compilation receipts for those old library objects.
legacy_file=base/'actual_boundary_integer_degree_bridge/environment/inherited_library_providers.json'
inherited=json.loads(legacy_file.read_text())
assert len(inherited)==3
for item in inherited:
    module=item['module'];relative=Path(*module.split('.')).with_suffix('.olean')
    effective=next(q/relative for q in paths if (q/relative).exists())
    assert h(effective)==item['object_sha256']
    assert h(Path(item['archived_manifest']))==item['archived_manifest_sha256']
    assert h(Path(item['current_source_inspected']))==item['current_source_sha256']
    assert not item['provider_changed_this_run']
    assert 'No fresh source' in item['compile_receipt_scope']
(root/'environment/inherited_library_providers.json').write_text(json.dumps(inherited,indent=2)+'\n')

ad=json.loads(sorted((root/'build').glob('AuditActualVariableEuler-*.json'))[-1].read_text())
log=Path(ad['log_path']).read_text()
g=re.search(r'ALL (\d+) private (\d+) generated (\d+) CLOSURE (\d+) STD3',log);assert g
uses=re.findall(r'^USES (.+)$',log,re.M);supplied=re.findall(r'^SUPPLIED (.+)$',log,re.M)
assert len(uses)==53 and len(supplied)==2
assert 'INTRINSIC_ACTUAL_OPERATOR true_fieldPush_mfderiv actual_tangentTransport quotient actualNormalRead NO_LABEL_TAG' in log
assert 'ACTUAL_HIT_TOTAL literal_variableSourceHits nativeSign_actualVariableHitOperator' in log
failed=[];warning_attempts=[]
for f in sorted((root/'build').glob('*.json')):
    d=json.loads(f.read_text());text=Path(d['log_path']).read_text()
    if d['exit_code']!=0:
        assert Path(d['source_snapshot']).exists() and Path(d['log_path']).exists()
        failed.append(str(f))
    elif 'warning:' in text:
        warning_attempts.append(str(f))
v=dict(status='AUTHOR_COMPILED_TRUE_VARIABLE_FIELD_NATIVE_EULER_IDENTITY',task_id='CX-SAME-G-ACTUAL-VARIABLE-FIELD-EULER-20261101',
    final_zero_warning_module_count=7,final_modules=rows,owned=int(g[1]),private=int(g[2]),generated=int(g[3]),
    actual_dependency_closure=int(g[4]),actual_suppliers=uses,exact_raw_supplier_count=2,raw_freeze=raw,
    explicit_source_bound_providers=providers,preserved_legacy_alias=legacy_alias,provider_git_pins=git_pins,
    added_provider_module_name_count=29,no_new_provider_shadows_inherited_module=True,
    inherited_cached_library_providers=inherited,fresh_source_receipts_for_inherited_libraries_claimed=False,
    actual_hit_operator_defined_intrinsically_from_TRUE_fieldPush_mfderiv=True,
    actual_tangentTransport_cap_normal_quotient_and_actualNormalRead_retained=True,
    no_label_tag_old_operator_in_actual_operator_definition=True,
    true_left_right_fieldPush_derivatives_from_full_Gdelta_eventuallyEq_and_native_source_translation=True,
    diagonal_consumes_actual_preexisting_variable_diagonal_chain_rule=True,
    actual_literal_zero_plus_fixed_hit_bijection_proved_from_complete_collision_geometry=True,
    actual_hit_finsum_equals_native_normalIndex_plus_actual_twice_original_sign_sum=True,
    actual_hit_finsum_equals_actual_boundaryLoop_integer_plus_actual_twice_original_sign_sum=True,
    each_TRUE_actual_hit_operator_det_nonzero_from_explicit_regular_zeros_and_real_native_sign_supplier=True,
    nativeDifference_surjectivity_defined_as_det_or_unproved_transverse_claim=False,
    actual_global_collision_native_diagonal_and_boundary_integer_suppliers_consumed=True,
    SAME_G_D_h_delta_original_source_parameters_preserved=True,
    explicit_smooth_finite_regular_zero_and_boundary_nonzero_field_inputs_retained=True,
    empty_zero_and_original_double_point_families_allowed=True,
    absolute_ambient_sign_without_free_frame_factor_claimed=False,
    original_whole_disk_field_existence_Gamma_same_source_graph_ambient_linking_or_integer_zero_claimed=False,
    Whitney_DET_Casson_or_original_poincare_complete=False,
    independent_mathematical_semantic_review='PENDING',
    explicit_existing_CapPairingCompletionCharts_import=True,modern_NativeInteriorCharts_preserved=True,
    no_missing_closure_constant_skipped=True,all_logs_explicitly_unignored_and_bound=True,
    finite_guards_unchanged=True,whole_library_rebuild=False,failed_attempts_preserved=failed,
    warning_attempts_preserved=warning_attempts)
(root/'VERIFICATION.json').write_text(json.dumps(v,indent=2)+'\n')
print('7finalZERO/ALL'+str(v['owned'])+'/private'+str(v['private'])+'/generated'+str(v['generated'])+
      '/closure'+str(v['actual_dependency_closure'])+'/std3;53actualsuppliers/2exactraw; TRUE derivative hit sum = normalIndex + offdiag = boundary integer + offdiag; original theorem UNPROVED')
