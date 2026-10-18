from pathlib import Path
import datetime,hashlib,json
R=Path(__file__).resolve().parent;EV=R/'evidence'
sha=lambda p:hashlib.sha256(p.read_bytes()).hexdigest()
def save(p,v):p.write_text(json.dumps(v,indent=2,ensure_ascii=False)+'\n')
v=json.loads((R/'verification.json').read_text());names=json.loads((R/'source-order.json').read_text())
assert len(names)==20 and len(v['runs'])==22
assert all(x['exit_code']==0 and x['warnings']==0 for x in v['runs'])
assert v['compiled_audit_and_checker_modules_both_audited'] and v['all_axioms_allowed']
assert v['read_only_prerequisites_unchanged'] and v['actual_loader_paths_verified']
assert v['accepted_prerequisite_pair_audit']['all_reused_import_pairs_exactly_match_accepted_peer008_native_loader']
assert v['product_native_flow_proved'] and v['original_upper_sublevel_comparison_proved']
for f,h in v['sources'].items():assert sha(R/f)==h
process=json.loads((R/'process.json').read_text());assert process['model']=='gpt-6-astra' and process['reasoning_effort']=='ultra'
artifacts={str(p.relative_to(R)):sha(p) for p in sorted((EV/'objects').rglob('*')) if p.is_file()}
save(EV/'compiled-artifacts-sha256.json',artifacts)
steering_paths=[R/'STEERING.md',R.parent/'STEERING.md',R/'RESUME.md']
steering={str(p):dict(sha256=sha(p),text=p.read_text()) for p in steering_paths if p.exists()}
save(R/'steering-read-at-handoff.json',dict(read_utc=datetime.datetime.now(datetime.timezone.utc).isoformat(),files=steering,absent=[str(p) for p in steering_paths if not p.exists()],precedence='Latest explicit resume009 instruction and current root-directory STEERING govern; earlier frozen author files remain read-only.'))
accepted_paths=[R.parent.parent/'proper_flow_review/root-acceptance.json',R.parent.parent/'proper_flow_review/resume-002/root-acceptance.json',R.parent.parent/'parametric_compactification/resume-012/root-acceptance.json',R.parent.parent/'periodic_lift/resume-013/root-acceptance.json']
accepted={str(p):dict(sha256=sha(p),record=json.loads(p.read_text())) for p in accepted_paths}
assert all('ROOT_ACCEPTED' in x['record']['status'] for x in accepted.values())
save(EV/'accepted-dependency-records.json',accepted)
assert v['no_author003_through008_object_prefix']
archive=R/'author-object-gate'
archived=json.loads((archive/'final-freeze.json').read_text())['sha256']
assert v['sources']==json.loads((archive/'verification.json').read_text())['sources']
transition=json.loads((R/'peer-path-transition.json').read_text());assert transition['all7206_objects_bytes_identical']
for f,h in archived.items():assert sha(archive/f)==h,(f,'archived first gate changed')
v.update(mathematical_sources_unchanged_across_loader_gates=True,selected_peer_path_replacement_count=transition['changed_pair_count'],earlier_author_object_gate_retained='author-object-gate',archived_first_gate_files_unchanged=len(archived),archived_first_gate_manifest_sha256=sha(archive/'final-freeze.json'),author_complete=True,frozen=True,independent_review=False,
 status='AUTHOR_COMPLETE_FROZEN_PENDING_NONAUTHOR_REVIEW',
 scope='Type-0 unchanged original all-witness supplier; actual native compact suspension integrated on literal W×R, actual ambient endpoint homeomorphism on W, rounded-to-entire-original-upper sublevel homeomorphism and original lower/handle adjunction composition under unchanged conditional isolated interior/end-regular band.',
 consumer='Poincare4D.NativeSuspensionFlow.exists_actual_joint_handles_and_original_upper_attachments',
 terminal_producer='Poincare4D.NativeSuspensionFlow.exists_original_handle_attachment',
 actual_upper_map='Poincare4D.NativeSuspensionFlow.SuspensionDynamics.roundedToOriginalUpper',
 actual_adjunction_map='Poincare4D.NativeSuspensionFlow.SuspensionDynamics.originalHandleAttachment',
 original_supplier='Poincare4D.NativeComparisonTransport.exists_actual_joint_handles_and_native_comparison_suspensions',
 conditional_original_geometric_premises=['Every original native g-critical point in the selected original symmetric band equals the actual selected interior point','Both original end restrictions are regular throughout that same original band'],
 unique_critical_values_added_to_original_supplier=False,
 old_nonempty_rounded_handle_witness_preserved=True,
 actual_original_upper_nonempty_witness_proved=True,
 old_simultaneous_disjoint_rounding_supports_preserved=True,
 constructed_suspension_is_not_naive_unbounded_time_field=True,
 global_parameter_coordinate_unit_speed_claimed=False,
 time_zero_to_one_trajectory_transport_proved=True,
 deep_endpoint_homeomorphism_fixing_proved=True,
 actual_lower_handle_inverse_point_formulas_proved=True,
 original_upper_is_entire_sublevel_not_one_handle_union=True,
 separately_chosen_regular_transport_overlap_agreement_proved=False,
 simultaneous_shared_critical_value_crossing_proved=False,
 original_end_critical_half_handle_crossing_proved=False,
 full_handle_calculus_or_DET_or_S2_proved=False,
 original_poincare_theorem_complete=False,
 whole_source_compile_count=len(v['runs']),final_compile_warning_count=0,
 compiled_artifact_manifest='evidence/compiled-artifacts-sha256.json',
 developmental_dependency008_pending_review_explicitly_separated=True,
 final_dependency008_root_accepted_before_fresh_gate=True,
 development_diagnostics='Development elaboration/typeclass/beta-reduction errors and unused-instance warnings were corrected. All final 22 fresh official whole-source compiles have zero warnings. Earlier development logs are not claimed as final verification.',
 frozen_utc=datetime.datetime.now(datetime.timezone.utc).isoformat())
save(R/'verification.json',v)
p=R/'HANDOFF.md';s=p.read_text().replace('Status: final author verification in progress; not independent acceptance.','Status: AUTHOR_COMPLETE, frozen, pending nonauthor review; not independent acceptance.')
s+=f'''

## Completed fresh author gate

- Official Lean 4.35.0; {len(v['runs'])} fresh whole-source compiles (20
  mathematical modules and two auditors), zero final warnings. No reference rebuild.
- All {v['compiled_declaration_count']} owned mathematical declarations audited
  natively, including {v['private_count']} private and {v['internal_count']}
  internal/generated names. Only propext, Classical.choice and Quot.sound.
  No owned axiomatic or unsafe declaration; lexical prohibited constructs rejected.
- Both compiled auditors checked by the native no-object reader (zero auxiliary
  compiled declarations), after the main audit covered every owned math constant.
- {v['resolved_header_count']} resolved source headers;
  {v['actual_loader_module_count']} actual native mathematical loader paths;
  {v['imported_object_count']} exact accepted frozen prerequisite source/object
  pairs. All imported pairs additionally match frozen008's accepted native
  loader manifest, on the required independent peer object paths; its entire author freeze is unchanged.
- All {v['tracked_hash_count']} tracked source/object/evidence hashes unchanged
  across the fresh gate. No development-target fallback, old mutation or new
  reference object. Accepted005/006/007/008 root records saved with exact hashes.
- Source hashes: source-sha256.json/txt. Object hashes:
  evidence/compiled-artifacts-sha256.json. Full native declaration and loader
  evidence: evidence/. Author result: verification.json. Immutable final manifest:
  final-freeze.json. Latest available STEERING/RESUME re-read and saved at handoff.

This bounded original-upper crossing is author-complete and awaits independent
review. The remaining general shared-value/end-critical/gluing obligations are
listed in GAP.md; full Poincare is not claimed.
''';p.write_text(s)
p=R/'progress.json';d=json.loads(p.read_text());d.update(status='AUTHOR_COMPLETE_FROZEN_PENDING_NONAUTHOR_REVIEW',author_complete=True,frozen=True,independent_review=False,model='gpt-6-astra',reasoning_effort='ultra',model_reasoning_effort='ultra',milestone='Actual native rounded-to-entire-original-upper comparison and quotient attachment consumed in unchanged original all-witness theorem; fresh official435 all-owned std3/safety/loader/frozen-pair gate complete.',whole_source_compile_count=len(v['runs']),final_warning_count=0,audited_declarations=v['compiled_declaration_count'],audited_private=v['private_count'],audited_internal_generated=v['internal_count'],compiled_auxiliary_modules_audited=True,read_only_prerequisite_hashes_unchanged=v['tracked_hash_count'],actual_loader_paths_verified=v['actual_loader_module_count'],source_headers_resolved=v['resolved_header_count'],last_completed_native_command='Official Lean --stdin auxiliary reader importing NativeCrossingAuditCheck; both compiled auditors audited',dependency008='ROOT_ACCEPTED periodic_lift/resume-013, exact accepted source/object pairs verified',result='Actual complete boundary-preserving native suspension flow; endpoint homeomorphism; rounded-to-original-upper transport with both-end iff/deep fixing; original lower/handle quotient composition and unchanged all-witness consumer.',remaining=['General simultaneous shared-critical-value modification and attachment','Original end-critical half-handle crossings','Explicit overlap agreement and gluing with separately chosen same-W regular slab transports','Full handle calculus/DET/S2 and original Poincare formalization'],original_poincare_complete=False,updated_utc=datetime.datetime.now(datetime.timezone.utc).isoformat());save(p,d)
files=list(R.glob('*.lean'))+[R/n for n in ['HANDOFF.md','GAP.md','SPEC.md','SIGNATURE_AND_PRODUCERS.md','verification.json','progress.json','source-sha256.json','source-sha256.txt','source-order.json','reference-order.json','environment.json','build.py','verify009.py','verify_auxiliary.py','verify_frozen_pairs.py','finalize.py','inspected-reference-sha256.json','steering-read-at-handoff.json','peer-path-transition.json','interrupted-config-gate.log']]
files += [p for p in EV.rglob('*') if p.is_file()]
files += [p for p in archive.rglob('*') if p.is_file()]
save(R/'final-freeze.json',dict(status='AUTHOR_COMPLETE_FROZEN_PENDING_NONAUTHOR_REVIEW',created_utc=datetime.datetime.now(datetime.timezone.utc).isoformat(),sha256={str(p.relative_to(R)):sha(p) for p in sorted(set(files))}))
print('FROZEN',len(set(files)),'files;',v['compiled_declaration_count'],'declarations;22 compiles;zero warnings')
