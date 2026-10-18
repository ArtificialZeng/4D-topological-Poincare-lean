"""Finalize only this resume-002 review after a successful native gate."""
from pathlib import Path
from datetime import datetime,timezone
import difflib,hashlib,json
R=Path(__file__).resolve().parent;PRIOR=R.parent;A=PRIOR.parent/'proper_joint_handles/resume-006';EV=R/'evidence'
sha=lambda p:hashlib.sha256(Path(p).read_bytes()).hexdigest()
def save(p,x):p.write_text(json.dumps(x,indent=2,ensure_ascii=False)+'\n')
def now():return datetime.now(timezone.utc).isoformat()
v=json.loads((EV/'native-verification.json').read_text())
assert v['status']=='PASS' and v['fresh_full_source_compilations']==8 and v['compiled_declaration_count']==15
assert v['recursive_header_count']==v['actual_native_loader_count']==7189 and v['before_after_hashes_equal']
freeze=json.loads((R/'SOURCE_FREEZE.json').read_text())
for n,d in freeze['sources'].items():assert sha(d['source'])==d['sha256']
af=json.loads((A/'final-freeze.json').read_text())
for n,h in af['files'].items():assert sha(A/n)==h,('author freeze drift',n)
rows=json.loads((EV/'all-owned-declarations.json').read_text())
tsv=['module\tdeclaration\tprivate\tinternal_or_generated\taxioms']
for d in sorted(rows,key=lambda r:(r['module'],r['name'])):
    tsv.append('\t'.join([d['module'],d['name'],str(d['private']).lower(),str(d['internal']).lower(),','.join(d['axioms'])]))
(R/'ALL_OWNED_DECLARATIONS.tsv').write_text('\n'.join(tsv)+'\n')
resolution=json.loads((EV/'source-resolution.json').read_text())
ledger=[]
for n,d in freeze['sources'].items():
    ledger.append(dict(module=n,source=d['source'],sha256=d['sha256'],total_lines=d['lines'],read_ranges=[[1,d['lines']]],
        category='new mathematical source' if n in v['fresh_math_modules'] else 'compiled command auditor'))
for n,ranges in {
    'DifferentialGeometry.Analysis.ODE.Flow.IntegralCurveTransport':[[1,383]],
    'CappedNativeCompleteness':[[28,89]],
    'NativeCompleteSlabDynamics':[[1,47]],
    'ActualNativeCompleteDynamics':[[19,90]],
}.items():
    p=Path(resolution[n]['source']);ledger.append(dict(module=n,source=str(p),sha256=sha(p),
        total_lines=len(p.read_text().splitlines()),read_ranges=ranges,
        category='critical reused source: scalar transport/full accepted-family definition/consumer signature'))
math_lines=sum(d['lines'] for n,d in freeze['sources'].items() if n in v['fresh_math_modules'])
audit_lines=sum(d['lines'] for n,d in freeze['sources'].items() if n in v['fresh_command_modules'])
assert math_lines==431 and audit_lines==43
save(EV/'source-readings.json',dict(new_mathematical_lines=math_lines,new_command_lines=audit_lines,total_new_source_lines=474,
    complete_scalar_reference_lines=383,readings=ledger,
    earlier_full_review='Root-accepted parent REPORT.md and its exact input/source receipts; not all old proofs re-reviewed here.'))

old=Path(resolution['ActualNativeCompleteDynamics']['source']).read_text();new=(A/'ActualNativeSlabProducts.lean').read_text()
x=old[old.index('    {M :'):old.index(' := by')];y=new[new.index('    {M :'):new.index(' := by')]
needle='HasAllNativeRegularSlabCompleteDynamics U g f₀ f₁ ∧\n                    HasAllNativeRegularSlabProducts U g f₀ f₁'
assert needle in y and y.replace(needle,'HasAllNativeRegularSlabCompleteDynamics U g f₀ f₁')==x
(EV/'consumer-signature.diff').write_text(''.join(difflib.unified_diff((x+'\n').splitlines(True),(y+'\n').splitlines(True),
    fromfile='ROOT_ACCEPTED resume-005 consumer signature',tofile='frozen resume-006 consumer signature')))
old_pred=Path(resolution['NativeCompleteSlabDynamics']['source']).read_text().split('def HasNativeRegularSlabCompleteDynamics',1)[1].split('\n\n',1)[0]
new_pred=(A/'NativeRegularSlabProducts.lean').read_text().split('def HasNativeRegularSlabProduct',1)[1].split('\n\n',1)[0]
assert new_pred.replace(' ∧ NativeSlabProductRealization U g V a b','')==old_pred
save(EV/'semantic-comparisons.json',dict(original_consumer_signature_unchanged_except_sole_appended_product_conjunct=True,
    original_same_V_field_and_complete_dynamics_predicate_unchanged_except_product_realization_conjunct=True,
    scalar_reference_actual_exported_types_native_checked_without_boundaryless_premises=True,
    inverse_end_equivalences='Both follow directly from retained all-time bottom/top flow iffs at x=z and time=g(z)-a, together with recorded inverse first-coordinate formula.',
    confinement='Derived on uIcc 0 t using global bounds before invoking on-slab rate in either time direction.'))

steering={}
for d in [R,PRIOR,PRIOR.parent,A.parent]:
    p=d/'STEERING.md'
    if p.is_file():steering[str(p)]=dict(sha256=sha(p),content=p.read_text())
save(EV/'handoff-steering.json',steering)
print('Final integrity check:',v['tracked_hash_count'],'paths',flush=True)
before=json.loads((EV/'hashes-before.json').read_text());after={p:sha(p) for p in before}
assert before==after,('final source/object/tool/config/receipt drift',[p for p in before if before[p]!=after[p]])
save(EV/'hashes-at-finalization.json',after)
for n,d in json.loads((EV/'fresh-object-artifacts.json').read_text()).items():
    for p,h in d['artifacts'].items():assert sha(p)==h,('fresh artifact drift',n,p)
save(EV/'final-integrity.json',dict(status='PASS',tracked_hash_count=len(before),equal_to_prebuild_snapshot=True,
    author_final_freeze_sha256=sha(A/'final-freeze.json'),author_frozen_entries_checked=len(af['files']),
    accepted005_root_receipt_sha256=sha(PRIOR/'root-acceptance.json'),all_fresh_objects_unchanged=True,checked_utc=now()))

result=dict(v)
result.update(dict(bounded_verdict='PASS',semantic_review='PASS',source_defects=[],semantic_blockers=[],root_acceptance_claimed=False,
    reviewer_authored_mathematical_sources=[],mathematical_sources_modified=[],report='REPORT.md',report_sha256=sha(R/'REPORT.md'),
    handoff='HANDOFF.md',native_evidence='evidence/native-verification.json',native_evidence_sha256=sha(EV/'native-verification.json'),
    source_freeze='SOURCE_FREEZE.json',all_owned_declarations='evidence/all-owned-declarations.json',
    own_source_hashes={n:d['sha256'] for n,d in freeze['sources'].items()},own_source_line_count=474,
    mathematical_source_line_count=431,command_auditor_source_line_count=43,all_eight_whole_sources_read=True,
    scalar_transport_reference_source_and_implementations_read=True,source_reading_ledger='evidence/source-readings.json',
    same_literal_original_W=True,native_model='(𝓘(ℝ,Euclidean4)).prod (𝓡∂ 1)',same_original_g_and_field_V=True,
    original_native_atlas_retained=True,boundaryless_W_assumed=False,new_smoothing_assumption=False,
    exact_compact_tsupport_finite_cover_uniform_joint_strip_derived=True,stationary_open_complement_used=True,
    arbitrary_time_joint_continuity_of_same_selected_family_proved=True,finite_subdivision_and_time_translation_verified=True,
    forward_and_backward_actual_confinement_from_global_derivative_bounds_first=True,
    scalar_rate_minus_one_applied_only_after_confinement=True,actual_rate_and_uIcc_confinement_derived=True,
    actual_entire_original_regular_closed_slab_homeomorphism_proved=True,actual_forward_formula='H(x,t)=Phi(x,a-t)',
    actual_inverse_formula='H.symm(z)=(Phi(z,g(z)-a),g(z))',both_inverse_laws_verified=True,
    continuous_forward_and_inverse_verified=True,level_equation_verified=True,
    separate_original_bottom_and_top_equivalences_in_both_directions=True,
    explicit_forward_end_iff_fields=True,inverse_end_iff_from_retained_actual_flow_iffs_and_inverse_formula=True,
    all_original_witnesses_controls_and_joint_handles_preserved=True,
    regularity_required_everywhere_in_closed_band_all_three_original_strata=True,
    mere_endpoint_regularity_sufficient=False,new_flow_confinement_rate_or_product_certificate_as_final_input=False,
    original_compatible_puncture_smoothing_c_hc_remains_genuine_explicit_input=True,
    arbitrary_time_joint_smoothness_claimed=False,critical_level_crossing_proved=False,global_product_of_W_proved=False,
    full_handle_crossing_proved=False,Freedman_product_or_DET_proved=False,original_Poincare_theorem_complete=False,
    author_resume007_imported_or_reviewed=False,canonical_integration_performed=False,
    no_child_agents_external_messages_submission_authentication_or_sandbox_changes=True,
    final_read_only_integrity_rechecked=True,handoff_steering=steering,review_finalized_utc=now()))
save(R/'verification.json',result)
excluded={'FINAL_FREEZE.json','events.jsonl','stderr.log','process.json','previous-process.json','exit.json','FINAL.txt','finalization.log'}
files={}
for p in sorted(R.rglob('*')):
    if p.is_file() and not p.is_symlink() and str(p.relative_to(R)) not in excluded:
        files[str(p.relative_to(R))]=dict(sha256=sha(p),bytes=p.stat().st_size)
objects=sorted(str(p.relative_to(R)) for p in (R/'objects').rglob('*.olean') if not p.is_symlink())
assert len(objects)==8 and not any(p.is_symlink() for p in (R/'objects').rglob('*'))
save(R/'FINAL_FREEZE.json',dict(status='INDEPENDENT_BOUNDED_PASS_PENDING_ROOT_ACCEPTANCE',frozen_files=files,
    regular_fresh_module_objects=objects,namespace_overlay_link_count=0,
    reused_namespace_overlay='Exact root-accepted parent DifferentialGeometry overlay; native loader physical families recorded.',
    runtime_files_excluded=sorted(excluded-{'FINAL_FREEZE.json'}),freeze_self_hash_excluded=True,
    model='gpt-6.1-sol',model_reasoning_effort='max',write_scope='proper_flow_review/resume-002 only',
    root_owns_acceptance_and_integration=True,critical_crossing_and_original_theorem_claimed=False,recorded_utc=now()))
print('FROZEN BOUNDED PASS',len(files),'artifacts;',len(objects),'fresh regular objects',flush=True)
