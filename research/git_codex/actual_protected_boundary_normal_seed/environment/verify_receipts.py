#!/usr/bin/env python3
"""Exact local-germ seed raw, owned compiler and selected Mathlib bindings."""
from pathlib import Path
import hashlib,json,re,subprocess
root=Path(__file__).resolve().parent.parent
h=lambda p:hashlib.sha256(p.read_bytes()).hexdigest()
cfg=json.loads((root/'environment/environment.json').read_text())
parent=json.loads((root/'environment/parent_environment.json').read_text())
assert cfg['watchdog']==parent['watchdog']
assert cfg['watchdog']['timeout_seconds']==240 and cfg['watchdog']['rss_limit_bytes']==8589934592
assert cfg['LEAN_PATH'].split(':')==[str(root/'objects')]+parent['LEAN_PATH'].split(':')
assert cfg['explicit_module_aliases']==parent['explicit_module_aliases']
paths=[Path(x) for x in cfg['LEAN_PATH'].split(':')]
modules=['ProtectedBoundarySeedTarget','ProtectedBoundarySeedCutoff','ProtectedBoundarySeedExtension',
         'ProtectedBoundarySeedMain','AuditProtectedBoundarySeed']
rows=[]
for module in modules:
    source=root/'source'/(module+'.lean');receipt=sorted((root/'build').glob(module+'-*.json'))[-1]
    d=json.loads(receipt.read_text())
    assert d['exit_code']==0 and not d.get('watchdog_reason') and not d.get('timed_out')
    assert h(source)==d['source_sha256']==d['source_sha256_after']
    assert h(Path(d['source_snapshot']))==d['source_snapshot_sha256']==d['source_sha256']
    assert h(Path(d['log_path']))==d['log_sha256']
    assert h(root/'environment/build.py')==d['wrapper_sha256']
    assert h(Path(d['environment_snapshot']))==d['environment_sha256']
    assert h(root/'environment/environment.json')==d['environment_sha256_after']==d['environment_sha256']
    effective=next(q/(module+'.olean') for q in paths if (q/(module+'.olean')).exists())
    assert h(effective)==d['olean_sha256']==h(Path(d['olean_path']))
    assert not re.search(r'warning:|error:|sorryAx',Path(d['log_path']).read_text())
    assert subprocess.run(['git','check-ignore','--quiet',d['log_path']],cwd=root).returncode==1
    assert not any((Path(q)/(module+'.olean')).exists() for q in parent['LEAN_PATH'].split(':'))
    rows.append(dict(module=module,receipt=str(receipt),source_sha256=d['source_sha256'],
        object_sha256=d['olean_sha256'],log_sha256=d['log_sha256'],warnings=0))
raw='ecdbd85da321a161f77e6f646d39d79379c129b8'
rawpath='research/git_codex/'+root.name+'/source/ProtectedBoundarySeedTarget.lean'
assert subprocess.check_output(['git','show',raw+':'+rawpath],cwd=root)==(root/'source/ProtectedBoundarySeedTarget.lean').read_bytes()

mathlib=Path('/Users/zeng/.codex/.chatgpt-projects/g-p-6ad1415d97d4819196422fe58fd19182/stable435/formal/.lake/packages/mathlib')
mathlib_head=subprocess.check_output(['git','rev-parse','HEAD'],cwd=mathlib,text=True).strip()
selected=['Mathlib.Geometry.Manifold.PartitionOfUnity','Mathlib.Analysis.Complex.Basic',
 'Mathlib.Analysis.Complex.Norm','Mathlib.Analysis.Normed.Group.Bounded',
 'Mathlib.Topology.Algebra.Support','Mathlib.Topology.Compactness.Compact',
 'Mathlib.Analysis.Calculus.ContDiff.Defs']
providers=[]
for name in selected:
    relative=Path(*name.split('.'))
    source=(mathlib/relative).with_suffix('.lean')
    effective=next((q/relative).with_suffix('.olean') for q in paths if (q/relative).with_suffix('.olean').exists())
    providers.append(dict(module=name,current_source=str(source),source_sha256=h(source),
       effective_object=str(effective),object_sha256=h(effective),mathlib_git_head=mathlib_head,
       provenance='Existing validated Mathlib import; current selected source/object bytes pinned. No fresh Mathlib source rebuild or fresh library source-to-object receipt claimed.'))
(root/'environment/mathlib_selected_providers.json').write_text(json.dumps(providers,indent=2)+'\n')

ad=json.loads(sorted((root/'build').glob('AuditProtectedBoundarySeed-*.json'))[-1].read_text())
log=Path(ad['log_path']).read_text()
g=re.search(r'ALL (\d+) private (\d+) generated (\d+) CLOSURE (\d+) STD3',log);assert g
uses=re.findall(r'^USES (.+)$',log,re.M);supplied=re.findall(r'^SUPPLIED (.+)$',log,re.M)
assert len(uses)==12 and len(supplied)==1
assert 'LOCAL_GERM_ONLY ContDiffOn O; NO_GLOBAL_SMOOTH_F_INPUT; EXISTING_MATHLIB_SMOOTH_URYSOHN' in log
failed=[]
for f in sorted((root/'build').glob('*.json')):
    d=json.loads(f.read_text())
    if d['exit_code']!=0:
        assert Path(d['source_snapshot']).exists() and Path(d['log_path']).exists()
        failed.append(str(f))
assert len(failed)==3
v=dict(status='AUTHOR_COMPILED_ACTUAL_PROTECTED_LOCAL_GERM_BOUNDARY_NORMAL_SEED',
    task_id='CX-PROTECTED-BOUNDARY-NORMAL-SEED-20261101',final_zero_warning_module_count=5,
    final_modules=rows,owned=int(g[1]),private=int(g[2]),generated=int(g[3]),
    actual_dependency_closure=int(g[4]),actual_suppliers=uses,exact_raw_supplier_count=1,raw_freeze=raw,
    selected_mathlib_providers=providers,mathlib_git_head=mathlib_head,
    raw_only_local_ContDiffOn_f_O_no_global_smooth_f_input=True,
    actual_cutoff_from_existing_Mathlib_smooth_Urysohn=True,
    closed_tsupport_actually_compact_inside_O_minus_whole_Kfoot=True,
    actual_local_to_global_masked_germ_smoothness_from_support_neighbourhood_zero=True,
    actual_global_M_bound_internally_from_compact_image=True,
    actual_delta_choice='((epsilon/8 : Real) : Complex)',
    actual_positive_r_choice='min (rBound/2) ((epsilon/8)/(M+1))',
    actual_global_h0_smooth_uniform_norm_le_epsilon_quarter=True,
    whole_protected_foot_constant_nonzero_delta=True,literal_original_theta_boundary_eq_positive_r_smul_f=True,
    protected_union_nonzero=True,empty_Kfoot_allowed=True,zeros_away_from_protected_set_allowed=True,
    no_success_cutoff_M_seed_mask_regular_field_or_Euler_input=True,
    original_Dov_germ_adapter_or_full_regular_field_claimed_supplied_by_this_packet=False,
    integer_obstruction_zero_Whitney_DET_Casson_or_original_poincare_complete=False,
    current_external_physical_Gamma_original_source_graph_complement_homotopy_already_completed='f9348f9f58e6564ea37a7b433a282fc923b521a2',
    independent_mathematical_semantic_review='PENDING',
    only_new_own_prefix_added=True,no_new_provider_shadows_inherited_module=True,
    no_missing_closure_constant_skipped=True,all_logs_explicitly_unignored_and_bound=True,
    finite_guards_unchanged=True,whole_library_rebuild=False,failed_attempts_preserved=failed)
(root/'VERIFICATION.json').write_text(json.dumps(v,indent=2)+'\n')
print('5finalZERO/ALL'+str(v['owned'])+'/private'+str(v['private'])+'/generated'+str(v['generated'])+
      '/closure'+str(v['actual_dependency_closure'])+'/std3;12actualsuppliers/1exactraw; LOCAL germ only -> true global smooth uniformly-small protected seed; original theorem UNPROVED')
