#!/usr/bin/env python3
"""Seal source-bound author builds and the exact named C4/C3 supplier receipts."""
from pathlib import Path
import datetime, hashlib, json, platform, re, subprocess

R = Path(__file__).resolve().parent.parent
I = Path('/Users/zeng/.codex/.chatgpt-projects/g-p-6ad1415d97d4819196422fe58fd19182')
C4 = Path('/Users/zeng/Lean4D-worktrees/codex-4/research/git_codex/actual_global_normal_frame')
C3 = Path('/Users/zeng/Lean4D-worktrees/codex-3/research/git_codex')
H = lambda p: hashlib.sha256(Path(p).read_bytes()).hexdigest()
now = datetime.datetime.now(datetime.timezone.utc).isoformat()
config = json.loads((R/'environment/environment.json').read_text())

def resolved_object(module):
    rel = Path(module.replace('.', '/')).with_suffix('.olean')
    for directory in config['LEAN_PATH'].split(':'):
        p = Path(directory)/rel
        if p.is_file():
            return p
    raise RuntimeError(module)

def record(p, local=False):
    d = json.loads(p.read_text())
    source = Path(next(a for a in d['command'] if a.endswith('.lean')))
    assert d['exit_code'] == 0 and not d['watchdog_reason'] and not d['timed_out']
    assert H(source) == d['source_sha256'] == d['source_sha256_after']
    assert H(d['source_snapshot']) == d['source_snapshot_sha256'] == H(source)
    assert H(d['olean_path']) == d['olean_sha256']
    assert H(d['log_path']) == d['log_sha256']
    assert H(d['environment_snapshot']) == d['environment_sha256'] == d['environment_sha256_after']
    assert H(resolved_object(d['module'])) == d['olean_sha256']
    if local:
        log = Path(d['log_path']).read_text()
        assert 'warning:' not in log and 'error:' not in log
        wrapper = R/'environment'/('build_dependency.py' if d['module'].startswith('Mathlib.') else 'build.py')
        assert H(wrapper) == d['wrapper_sha256']
    return {'name':p.stem,'module':d['module'],'receipt':str(p),'receipt_sha256':H(p),
            'source':str(source),'source_sha256':H(source),'snapshot':d['source_snapshot'],
            'log':d['log_path'],'log_sha256':d['log_sha256'],
            'object':d['olean_path'],'object_sha256':d['olean_sha256'],
            'first_resolved_object':str(resolved_object(d['module'])),
            'environment_snapshot':d['environment_snapshot'],'environment_sha256':d['environment_sha256'],
            'source_object_receipt_match':True,'exit_code':0}

accepted = ['SmoothNormalFrameTarget-002','ConvexSectionApproximation-002','NativePullbackSmooth-003',
            'NativeFrameOnCompact-003','BundleFrameOpenness-001','SmoothNormalFrameFinal-002',
            'SmoothNormalFrameConsumer-001','AuditSmoothNativeFrame-001']
records = [record(R/'build'/f'{name}.json',True) for name in accepted]
new_dependency = record(R/'build/Mathlib_Geometry_Manifold_VectorBundle_Pullback-001.json',True)
freeze_sha,freeze_path = (R/'TARGET_FREEZE.sha256').read_text().split()
assert H(R/freeze_path) == freeze_sha
gate = Path(records[-1]['log']).read_text()
counts = {m:int(n) for m,n in re.findall(r'^OWNED_MODULE\t([^\t]+)\t(\d+)$',gate,re.M)}
assert len(counts) == 7 and sum(counts.values()) == 22
assert 'OWNED_COUNT\t22' in gate and 'UPSTREAM_COUNT\t1' in gate
assert 'STD3\t#[propext, Classical.choice, Quot.sound]' in gate
audit_lines = [x.split('\t') for x in gate.splitlines() if x.startswith('AUDIT\t')]
assert len(audit_lines) == 23
for p in (R/'source').glob('*.lean'):
    if p.stem.startswith('Audit'): continue
    text = p.read_text()
    assert not re.search(r'\b(sorry|admit|native_decide|implemented_by)\b',text)
    assert not re.search(r'^\s*(axiom|unsafe|partial)\s',text,re.M)

c4modules = ['GlobalNormalFrameTarget-006','GlobalQuotientBasis-002','GlobalQuotientConsumers-001',
             'QuotientChartContinuity-002','GlobalChartCore-001','GlobalChartConsumers-001','GlobalNativeCore-001']
suppliers = [record(C4/'build'/f'{name}.json') for name in c4modules]
for scope,name in [('actual_smooth_normal_quotient_bundle','SmoothNormalTarget-003'),
                   ('actual_smooth_normal_quotient_bundle','OpenRegularRoom-003'),
                   ('actual_normal_quotient_bundle','NormalBundleConsumers-003')]:
    suppliers.append(record(C3/scope/'build'/f'{name}.json'))
cp3 = json.loads((C4/'CP3.json').read_text())
for rec in suppliers[:7]:
    pin = cp3['records'][rec['module']]
    assert pin['receipt_sha256'] == rec['receipt_sha256']
    assert pin['source_sha256'] == rec['source_sha256']
    assert pin['olean_sha256'] == rec['object_sha256']
named_sources = {
    'Mathlib.Geometry.Manifold.PartitionOfUnity': I/'stable435/formal/.lake/packages/mathlib/Mathlib/Geometry/Manifold/PartitionOfUnity.lean',
    'Mathlib.Analysis.Normed.Module.FiniteDimension': I/'stable435/formal/.lake/packages/mathlib/Mathlib/Analysis/Normed/Module/FiniteDimension.lean',
    'DifferentialGeometry.Bundle.Section': I/'stable435/differential-geometry/DifferentialGeometry/Bundle/Section.lean',
}
separate_pins = [{'module':m,'source':str(p),'source_sha256':H(p),
                 'first_resolved_object':str(resolved_object(m)),'object_sha256':H(resolved_object(m)),
                 'binding_status':'Inherited source and object pinned separately; not rebuilt or independently source-bound in this task.'}
                for m,p in named_sources.items()]
compiler = {'path':config['lean'],'sha256':H(config['lean']),
            'version':subprocess.check_output([config['lean'],'--version'],text=True).strip()}
assert '4.35.0' in compiler['version']
remaining = ['Prescribed Whitney boundary/corner frame compatibility and relative extension',
             'Injectivity of an actual native tubular neighbourhood map',
             'DET', 'The full original Freedman theorem']
def write(name,data):
    (R/name).write_text(json.dumps(data,indent=2,ensure_ascii=False)+'\n')

write('SUPPLIER_PINS.json',{'at':now,'source_bound_named_suppliers':suppliers,
                          'C4_CP3':{'path':str(C4/'CP3.json'),'sha256':H(C4/'CP3.json'),
                                    'reported_audited_declarations':cp3['audited_declarations']},
                          'separately_pinned_inherited_APIs':separate_pins,
                          'one_missing_upstream_module_built_exactly_unchanged':new_dependency,
                          'no_C3_smooth_quotient_atlas_reimplementation':True,
                          'no_broad_dependency_rebuild':True})
verification = {'at':now,'status':'AUTHOR_RAW_OPEN_NATIVE_SMOOTH_NORMAL_FRAME_PASS','compiler':compiler,
                'raw_target':'Poincare4D.ActualSmoothNormalFrameApproximation.actualSmoothNormalFrameTarget',
                'raw_target_source':freeze_path,'raw_target_sha256':freeze_sha,'frozen_target_unchanged':True,
                'theorem':'Poincare4D.ActualSmoothNormalFrameApproximation.actualSmoothNormalFrameTarget_holds',
                'consumer':'Poincare4D.ActualSmoothNormalFrameApproximation.original_smooth_native_frame_consumer',
                'same_native_X_and_same_d':True,'output_base_point_exactly_d_z':True,
                'output_open_neighbourhood_contains_S':True,'literal_quotient_basis_on_all_output_neighbourhood':True,
                'native_interior_and_original_derivative_rank_on_all_output_neighbourhood':True,
                'global_native_E4_trivialization_or_continuous_norm_assumed':False,
                'successful_smooth_frame_or_approximation_raw_input':False,
                'all_owned_count':22,'logical_module_count':7,'module_counts':counts,
                'private_generated_included':True,
                'internal_generated_owned_count':sum(x[4]=='true' for x in audit_lines if x[1] in counts),
                'additional_exact_upstream_count':1,'gate':'AuditSmoothNativeFrame-001',
                'allowed_axioms':['propext','Classical.choice','Quot.sound'],'std3_safety':'PASS',
                'owned_axiom_unsafe_partial_implementedBy_found':False,'accepted_warnings':0,
                'receipts':records,'exact_new_upstream_receipt':new_dependency,
                'independent_peer_review':'NOT_PERFORMED_IN_THIS_AUTHOR_TASK',
                'human_full_freedman_semantics':'NOT_REVIEWED','full_original_freedman_complete':False,
                'remaining_outside_scope':remaining}
write('VERIFICATION.json',verification)
attempts=[]
for p in sorted((R/'build').glob('*.json')):
    d=json.loads(p.read_text())
    attempts.append({'receipt':str(p),'sha256':H(p),'exit_code':d['exit_code'],
                     'watchdog_reason':d['watchdog_reason'],
                     'accepted':p.stem in accepted or p.stem==Path(new_dependency['receipt']).stem})
links=[]
for p in sorted((R/'dependency_objects').rglob('*')):
    if p.is_symlink(): links.append({'path':str(p.relative_to(R)),'target':str(p.readlink())})
write('HOST_MANIFEST.json',{'at':now,'platform':platform.platform(),'compiler':compiler,'scope':str(R),
                          'accepted_source_object_bindings':records,'new_dependency_binding':new_dependency,
                          'environment_path':str(R/'environment/environment.json'),
                          'environment_sha256':H(R/'environment/environment.json'),
                          'all_attempts_retained':attempts,
                          'failed_attempt_count':sum(x['exit_code']!=0 for x in attempts),
                          'dependency_namespace_symlinks':links,
                          'namespace_overlay_reason':'Reuse existing C4 namespace, add only the exact missing Pullback object without shadowing other Mathlib modules.',
                          'no_git_operations':True,'no_foreign_writes':True})
write('CHECKPOINT_FINAL.json',{'at':now,'status':'READY_FOR_PARENT_REVIEW_AND_COMMIT',
                             'source_writes_complete':True,'raw_target_unchanged':True,
                             'all_owned_count':22,'logical_modules':7,'additional_upstream_declarations':1,
                             'warnings':0,'std3_safety':'PASS','gate':records[-1],
                             'verification':'VERIFICATION.json','handoff':'HANDOFF.md',
                             'remaining_outside_scope':remaining})
print(json.dumps({'status':verification['status'],'all_owned':22,'modules':counts,
                  'upstream_declarations':1,'accepted_local_builds':len(records),
                  'source_bound_suppliers':len(suppliers),'gate_receipt_sha256':records[-1]['receipt_sha256'],
                  'failed_attempts_retained':sum(x['exit_code']!=0 for x in attempts)},indent=2))
