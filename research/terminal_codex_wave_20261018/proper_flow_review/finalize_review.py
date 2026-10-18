"""Freeze the bounded review; this script writes only in proper_flow_review."""
from pathlib import Path
from datetime import datetime, timezone
import difflib, hashlib, json

R = Path(__file__).resolve().parent
A = R.parent/'proper_joint_handles/resume-005'
ROOT = R.parents[2]
EV = R/'evidence'
sha = lambda p: hashlib.sha256(Path(p).read_bytes()).hexdigest()
def save(p, x): p.write_text(json.dumps(x, indent=2, ensure_ascii=False)+'\n')
def now(): return datetime.now(timezone.utc).isoformat()

v = json.loads((EV/'native-verification.json').read_text())
assert v['status']=='PASS' and v['full_source_compilations']==22
assert v['all_compiled_declarations']==223 and v['before_after_hashes_equal']
sig = json.loads((EV/'inspect-signatures.json').read_text())
assert sig['exit_code']==0 and sig['errors']==0 and sig['warnings']==0
assert sha(R/'inspect-signatures.input')==sig['source_sha256']
af = json.loads((A/'final-freeze.json').read_text())
for n,h in af['files'].items(): assert sha(A/n)==h, ('author final freeze drift',n)
sources=json.loads((R/'SOURCE_FREEZE.json').read_text())
for n,d in sources['sources'].items(): assert sha(d['source'])==d['sha256']

readings=[]
math=json.loads((A/'source-order.json').read_text())
refs=json.loads((A/'reference-order.json').read_text())
for n,d in sources['sources'].items():
    readings.append(dict(module=n,source=d['source'],sha256=d['sha256'],
        total_lines=d['lines'],read_ranges=[[1,d['lines']]],
        category='own mathematics' if n in math else 'fresh unchanged reference' if n in refs else 'compiled command audit'))
resolution=json.loads((EV/'source-resolution.json').read_text())
additional={
    'NativeFlowUniqueness': [[1,148]],
    'NativeEndFlow': [[1,120]],
    'CappedNativeLocalFlow': [[1,125]],
    'CappedNativeInvariance': [[1,131]],
    'NativeSlabDynamics': [[1,91]],
    'ActualNativeLocalDynamics': [[1,109]],
    'CompactRegularSlabField': [[178,240]],
    'CappedBoundary': [[1,75]],
    'StandardCappedCylinder': [[1,80]],
    'ControlledExhaustion': [[1,96]],
    'DifferentialGeometry.Analysis.ODE.TimeDependentFlow.SmoothDependence.Manifold': [[1,456]],
    'DifferentialGeometry.Analysis.ODE.TimeDependentFlow.SmoothInSpace.VariationalODE.BanachIC': [[1,152]],
    'Mathlib.Geometry.Manifold.IsManifold.ExtChartAt': [[480,551]],
    'Mathlib.Geometry.Manifold.MFDeriv.Atlas': [[300,413]],
    'Mathlib.Geometry.Manifold.IsManifold.InteriorBoundary': [[72,160],[285,316]],
    'Mathlib.Geometry.Manifold.IntegralCurve.Basic': [[47,100]],
    'Mathlib.Geometry.Manifold.IntegralCurve.Transform': [[154,169]],
}
for n,ranges in additional.items():
    p=Path(resolution[n]['source'])
    readings.append(dict(module=n,source=str(p),sha256=sha(p),
        total_lines=len(p.read_text().splitlines()),read_ranges=ranges,
        category='critical reused statement and implementation; not freshly rebuilt here'))
save(EV/'source-readings.json',dict(own_total_lines=1423,own_mathematical_lines=1380,
    own_command_audit_lines=43,fresh_reference_total_lines=2394,readings=readings,
    limitations='This ledger records the actual bounded source reading; other reused prerequisites are locked by receipts, not claimed individually re-proved.'))

old=Path(resolution['ActualNativeLocalDynamics']['source']).read_text()
new=(A/'ActualNativeCompleteDynamics.lean').read_text()
old_sig=old[old.index('    {M :'):old.index(' := by')]
new_sig=new[new.index('    {M :'):new.index(' := by')]
needle='HasAllNativeRegularSlabDynamics U g f₀ f₁ ∧\n                    HasAllNativeRegularSlabCompleteDynamics U g f₀ f₁'
assert needle in new_sig
assert new_sig.replace(needle,'HasAllNativeRegularSlabDynamics U g f₀ f₁')==old_sig
(EV/'consumer-signature.diff').write_text(''.join(difflib.unified_diff(
    (old_sig+'\n').splitlines(True),(new_sig+'\n').splitlines(True),
    fromfile='root-accepted resume-004 consumer signature',tofile='frozen resume-005 consumer signature')))
reference=Path(resolution['Mathlib.Geometry.Manifold.IntegralCurve.UniformTime']['source']) if 'Mathlib.Geometry.Manifold.IntegralCurve.UniformTime' in resolution else ROOT/'stable435/formal/.lake/packages/mathlib/Mathlib/Geometry/Manifold/IntegralCurve/UniformTime.lean'
original=reference.read_text(); adapted=(A/'NativeUniformTime.lean').read_text()
original=original[original.index('lemma eqOn_of_isMIntegralCurveOn_Ioo'):]
adapted=adapted[adapted.index('lemma eqOn_of_isMIntegralCurveOn_Ioo'):]
(EV/'uniformtime-reference.diff').write_text(''.join(difflib.unified_diff(
    original.splitlines(True),adapted.splitlines(True),fromfile=str(reference),tofile='NativeUniformTime.lean')))
normalized=adapted.replace('Poincare4D.NativeFlow.integralCurveOn_Ioo_eqOn',
    'isMIntegralCurveOn_Ioo_eqOn_of_contMDiff_boundaryless').replace(
    '\nend Poincare4D.NativeBoundaryFlow.NativeUniformTime','')
assert normalized.strip()==original.replace(' [BoundarylessManifold I M]','').strip()
save(EV/'semantic-comparisons.json',dict(consumer_old_signature_preserved_with_sole_appended_complete_conjunct=True,
    uniformtime_body_changes_only_two_uniqueness_calls_plus_removed_boundaryless_parameters=True,
    reference_uniformtime_source=str(reference),reference_uniformtime_sha256=sha(reference),
    actual_native_exported_signatures_inspected=True,
    signature_display_limit='The very long final conclusion is abbreviated by Lean pretty printing; its full source signature was read and compared exactly.'))

rows=json.loads((EV/'all-owned-declarations.json').read_text())
assert len(rows)==223
lines=['module\tdeclaration\tprivate\tinternal_or_generated\taxioms']
for r in sorted(rows,key=lambda x:(x['module'],x['name'])):
    lines.append('\t'.join([r['module'],r['name'],str(r['private']).lower(),str(r['internal']).lower(),','.join(r['axioms'])]))
(R/'ALL_OWNED_DECLARATIONS.tsv').write_text('\n'.join(lines)+'\n')

steering={}
for d in [R,R.parent,A.parent]:
    p=d/'STEERING.md'
    if p.is_file(): steering[str(p)]=dict(sha256=sha(p),content=p.read_text())
save(EV/'handoff-steering.json',steering)

print('Final read-only integrity recheck',v['tracked_hash_count'],'paths',flush=True)
before=json.loads((EV/'hashes-before.json').read_text())
after={p:sha(p) for p in before}
assert before==after,('finalization drift',[p for p in before if before[p]!=after[p]])
save(EV/'hashes-at-finalization.json',after)
save(EV/'final-integrity.json',dict(status='PASS',tracked_hash_count=len(before),
    equal_to_prebuild_snapshot=True,author_final_freeze_entries_checked=len(af['files']),
    author_final_freeze_sha256=sha(A/'final-freeze.json'),checked_utc=now()))

attempts=[dict(path='attempts/setup-001/native-gate.log',kind='pre-build harness setup',reason='1423 own lines comprise 1380 mathematics plus 43 audit commands; no compilation attempted'),
          dict(path='attempts/setup-002/native-gate.log',kind='pre-build harness setup',reason='comment stripping needed to respect string literals in library bodies; no mathematical compilation attempted'),
          dict(path='attempts/signature-001/inspect-signatures.log',kind='supplementary stdin signature printer',reason='unsupported pp.width option; no object emitted'),
          dict(path='attempts/signature-002/inspect-signatures.log',kind='supplementary stdin signature printer',reason='unsupported pp.maxDepth option; no object emitted')]
for x in attempts: assert (R/x['path']).is_file()
save(EV/'reviewer-harness-attempts.json',dict(attempts=attempts,
    failed_mathematical_source_compilations=0,successful_frozen_full_source_compilations=22,
    corrected_supplementary_signature_reader_exit_code=0))

result=dict(v)
result.update(dict(semantic_review='PASS',bounded_verdict='PASS',semantic_blockers=[],source_defects=[],
    report='REPORT.md',report_sha256=sha(R/'REPORT.md'),handoff='HANDOFF.md',source_freeze='SOURCE_FREEZE.json',
    native_evidence='evidence/native-verification.json',native_evidence_sha256=sha(EV/'native-verification.json'),
    all_owned_declarations='evidence/all-owned-declarations.json',all_owned_declarations_tsv='ALL_OWNED_DECLARATIONS.tsv',
    source_hashes={n:d['sha256'] for n,d in sources['sources'].items()},
    own_source_line_count=1423,own_mathematical_line_count=1380,own_command_audit_line_count=43,
    reference_source_line_count=2394,all_own_lines_independently_read=True,all_five_reference_sources_independently_read=True,
    same_literal_capped_W=True,native_model='(𝓘(ℝ,Euclidean4)).prod (𝓡∂ 1)',same_original_g=True,
    same_field_V_reused_from_existing_field_witness=True,actual_height_tangency_used=True,
    native_boundary_atlas_retained=True,boundaryless_W_assumed=False,ambient_ball_in_boundary_chart_assumed=False,
    relative_halfspace_chart_neighborhood_derived=True,same_native_field_smooth_extension_derived=True,
    coordinate_normal_tangency_derived=True,ambient_halfspace_and_chart_confinement_derived=True,
    inverse_native_derivative_transport_verified=True,full_W_open_neighborhood_joint_smooth_local_curves_proved=True,
    uniform_positive_local_time_from_exact_compact_tsupport_proved=True,all_real_time_native_solutions_proved=True,
    single_complete_family_flow_law_proved=True,separate_bottom_and_top_membership_iffs_proved=True,
    support_membership_iff_and_off_support_stationarity_proved=True,
    joint_smoothness_of_complete_family_near_time_zero_only=True,
    all_original_witnesses_controls_and_joint_handles_retained=True,
    complete_dynamics_on_all_original_three_stratum_regular_bands=True,
    new_flow_extension_confinement_or_completeness_certificate_as_final_input=False,
    compatible_puncture_smoothing_c_hc_remains_genuine_input=True,
    global_joint_continuity_proved=False,entire_original_closed_slab_homeomorphism_proved=False,
    whole_slab_crossing_proved=False,Freedman_product_or_DET_proved=False,original_poincare_theorem_complete=False,
    excluded_author_resume006_development=True,no_child_agents_or_external_messages_or_network_submission=True,
    final_read_only_hashes_match_prebuild=True,final_integrity_evidence='evidence/final-integrity.json',
    handoff_steering=steering,reviewer_harness_attempts=attempts,
    nonblocking_documentation_note='NativeUniformTime.lean:113-115 retains a stale inherited comment about a boundaryless restriction absent from the actual signature.',
    reviewer_authored_mathematical_targets=[],root_acceptance_claimed=False,review_finalized_utc=now()))
save(R/'verification.json',result)

overlay={}
for p in sorted((R/'objects').rglob('*')):
    if p.is_symlink(): overlay[str(p.relative_to(R))]=dict(target=str(p.readlink()),physical_object=str(p.resolve()),sha256=sha(p))
save(EV/'namespace-overlay.json',overlay)
excluded={'FINAL_FREEZE.json','events.jsonl','stderr.log','process.json','launch.py','exit.json','TASK.md','finalization.log'}
frozen={}
for p in sorted(R.rglob('*')):
    if p.is_file() and not p.is_symlink() and str(p.relative_to(R)) not in excluded:
        frozen[str(p.relative_to(R))]=dict(sha256=sha(p),bytes=p.stat().st_size)
regular=[str(p.relative_to(R)) for p in (R/'objects').rglob('*.olean') if not p.is_symlink()]
assert len(regular)==22
save(R/'FINAL_FREEZE.json',dict(status='INDEPENDENT_BOUNDED_PASS_PENDING_ROOT_ACCEPTANCE',
    frozen_files=frozen,regular_fresh_module_objects=sorted(regular),namespace_overlay_link_count=len(overlay),
    namespace_overlay_manifest='evidence/namespace-overlay.json',runtime_files_excluded=sorted(excluded-{'FINAL_FREEZE.json'}),
    freeze_self_hash_excluded=True,source_and_author_files_modified=[],model='gpt-6.1-sol',model_reasoning_effort='max',
    root_owns_acceptance_and_integration=True,original_poincare_theorem_complete=False,recorded_utc=now()))
print('FROZEN BOUNDED PASS:',len(frozen),'regular artifacts,',len(regular),'fresh olean files,',len(overlay),'locked overlay links',flush=True)
