from pathlib import Path
import datetime,hashlib,json
R=Path(__file__).resolve().parent;EV=R/'evidence'
sha=lambda p:hashlib.sha256(p.read_bytes()).hexdigest()
def save(p,v):p.write_text(json.dumps(v,indent=2,ensure_ascii=False)+'\n')
v=json.loads((R/'verification.json').read_text())
assert v['compiled_audit_and_checker_modules_both_audited'] and v['all_axioms_allowed']
assert v['read_only_prerequisites_unchanged']
assert len(v['runs'])==12 and all(x['exit_code']==0 and x['warnings']==0 for x in v['runs'])
assert not v['product_native_flow_proved'] and not v['original_upper_sublevel_comparison_proved']
for f,h in v['sources'].items():assert sha(R/f)==h
process=json.loads((R/'process.json').read_text())
assert process['model']=='gpt-6-astra' and process['reasoning_effort']=='ultra'
artifacts={str(p.relative_to(R)):sha(p) for p in sorted((EV/'objects').rglob('*')) if p.is_file()}
save(EV/'compiled-artifacts-sha256.json',artifacts)
steering_paths=[R/'STEERING.md',R.parent/'STEERING.md',R.parent/'resume-007/STEERING.md',R/'RESUME.md']
steering={str(p):dict(sha256=sha(p),text=p.read_text()) for p in steering_paths if p.exists()}
save(R/'steering-read-at-handoff.json',dict(read_utc=datetime.datetime.now(datetime.timezone.utc).isoformat(),files=steering,absent=[str(p) for p in steering_paths if not p.exists()],precedence='Latest explicit resume008 task/RESUME governs. Root-directory resume005 label and resume007 steering are historical; no old file was edited.'))
v.update(author_complete=True,frozen=True,independent_review=False,
 scope='Type-0 original all-witness supplier; constructed actual native normalized comparison family and compact cut-off suspension on literal W x R. No product flow or upper-sublevel homeomorphism claimed.',
 consumer='Poincare4D.NativeComparisonTransport.exists_actual_joint_handles_and_native_comparison_suspensions',
 terminal_producer='Poincare4D.NativeComparisonTransport.exists_native_comparison_suspension',
 original_supplier='Poincare4D.NativeCriticalAttachment.exists_actual_joint_handles_and_native_rounded_attachments',
 native_product_boundary_proved_equal_original_ends_times_R=True,
 original_regular_slab_root_acceptance_read='../proper_flow_review/resume-002/root-acceptance.json',
 conditional_original_geometric_premises=['No original native g-critical point other than the selected actual point in its original symmetric band','Both original end restrictions are regular throughout that original band'],
 unique_critical_values_added_to_original_supplier=False,
 old_nonempty_rounded_handle_witness_preserved=True,
 old_simultaneous_disjoint_rounding_supports_preserved=True,
 constructed_suspension_is_not_naive_unbounded_time_field=True,
 global_parameter_coordinate_unit_speed_claimed=False,
 time_zero_to_one_trajectory_transport_proved=False,
 deep_field_spatial_stationarity_proved=True,
 deep_endpoint_homeomorphism_fixing_proved=False,
 original_poincare_theorem_complete=False,
 whole_source_compile_count=len(v['runs']),final_compile_warning_count=0,
 compiled_artifact_manifest='evidence/compiled-artifacts-sha256.json',
 development_diagnostics='Earlier development elaboration/type-inference/layout errors and unused-instance warnings were corrected. All twelve final official fresh compiles have zero warnings. No failed fresh gate is claimed as a pass.',
 frozen_utc=datetime.datetime.now(datetime.timezone.utc).isoformat())
save(R/'verification.json',v)
p=R/'HANDOFF.md';s=p.read_text().replace('Status: final author verification in progress; not independent acceptance.','Status: AUTHOR_COMPLETE, frozen, pending nonauthor review; not independent acceptance.')
s+=f'''

## Completed fresh author gate

- Official Lean 4.35.0; {len(v['runs'])} fresh whole-source compiles (ten
  mathematical modules and two auditors), zero final warnings.
- All {v['compiled_declaration_count']} mathematical declarations audited natively,
  including {v['private_count']} private and {v['internal_count']} internal/generated
  declarations. Axioms are restricted to propext, Classical.choice and Quot.sound;
  no owned axiom or unsafe declaration. Both auditors were themselves checked
  by the native no-object reader (zero compiled auxiliary declarations).
- {v['resolved_header_count']} source headers, {v['actual_loader_module_count']}
  actual native loader paths and {v['imported_object_count']} reused object pairs
  verified. All {v['tracked_hash_count']} tracked source/object/evidence hashes
  unchanged across the gate. No development-object fallback or old mutation.
- Source hashes: source-sha256.json / source-sha256.txt. Object hashes:
  evidence/compiled-artifacts-sha256.json. Complete author record:
  verification.json. Final immutable manifest: final-freeze.json.
- Latest available STEERING and RESUME files re-read at handoff; exact hashes,
  snapshots and any absent task-local STEERING are recorded in
  steering-read-at-handoff.json. The latest resume008 instruction governs.

The first remaining geometric producer is genuine product-model local flow
and boundary invariance, followed by completeness/continuity and the actual
rounded-to-original-upper comparison. Full crossing and Poincare remain open
within this formalization. This author result awaits root-arranged review.
'''
p.write_text(s)
p=R/'progress.json';d=json.loads(p.read_text());d.update(status='AUTHOR_COMPLETE_FROZEN_PENDING_NONAUTHOR_REVIEW',stage='fresh_official_native_gate_complete',author_complete=True,frozen=True,independent_review=False,model='gpt-6-astra',model_reasoning_effort='ultra',whole_source_compile_count=len(v['runs']),final_warning_count=0,audited_declarations=v['compiled_declaration_count'],audited_private=v['private_count'],audited_internal_generated=v['internal_count'],allowed_axioms=v['allowed_axioms'],compiled_auxiliary_modules_audited=True,read_only_prerequisite_hashes_unchanged=v['tracked_hash_count'],actual_loader_paths_verified=v['actual_loader_module_count'],source_headers_resolved=v['resolved_header_count'],result='Actual native normalized spatial comparison family and compact cut-off product suspension; original all-witness consumer retains all witnesses/controls and original conditional regularity premises',last_completed_native_command='Official Lean --stdin auxiliary reader importing NativeComparisonAuditCheck; both compiled auditors checked',remaining=['Genuine full-neighborhood native local curves and end invariance for the actual J.prod R suspension','Compact-support continuation and global joint continuity on the product','Actual endpoint maps/inverse laws/deep fixing/both-end iff and rounded-to-original-upper homeomorphism','Combined simultaneous shared-critical-value modification and attachment; end half-handle crossings','Original complete Poincare formalization'],original_poincare_complete=False,updated=datetime.datetime.now(datetime.timezone.utc).isoformat());d.pop('in_progress',None);d['verification']='Complete fresh official435 native gate; author-only';save(p,d)
files=list(R.glob('*.lean'))+[R/n for n in ['HANDOFF.md','GAP.md','SPEC.md','SIGNATURE_AND_PRODUCERS.md','verification.json','progress.json','source-sha256.json','source-sha256.txt','source-order.json','reference-order.json','environment.json','build.py','verify008.py','verify_auxiliary.py','finalize.py','inspected-reference-sha256.json','steering-read-at-handoff.json']]
files += [p for p in EV.rglob('*') if p.is_file()]
save(R/'final-freeze.json',dict(status='AUTHOR_COMPLETE_FROZEN_PENDING_NONAUTHOR_REVIEW',created_utc=datetime.datetime.now(datetime.timezone.utc).isoformat(),sha256={str(p.relative_to(R)):sha(p) for p in sorted(set(files))}))
print('FROZEN',len(set(files)),'files;',v['compiled_declaration_count'],'declarations;12 compiles;zero warnings')
