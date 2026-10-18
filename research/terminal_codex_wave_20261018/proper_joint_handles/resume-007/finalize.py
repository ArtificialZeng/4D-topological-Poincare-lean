from pathlib import Path
import datetime,hashlib,json
R=Path(__file__).resolve().parent
EV=R/'evidence'
sha=lambda p:hashlib.sha256(p.read_bytes()).hexdigest()
save=lambda p,x:p.write_text(json.dumps(x,indent=2,ensure_ascii=False)+'\n')
v=json.loads((R/'verification.json').read_text())
assert v['compiled_audit_and_checker_modules_both_audited']
assert v['all_axioms_allowed'] and v['read_only_prerequisites_unchanged']
assert len(v['runs'])==11 and all(x['exit_code']==0 and x['warnings']==0 for x in v['runs'])
for fn,h in v['sources'].items():assert sha(R/fn)==h
artifacts={str(p.relative_to(R)):sha(p) for p in sorted((EV/'objects').rglob('*')) if p.is_file()}
save(EV/'compiled-artifacts-sha256.json',artifacts)
steering={str(p):dict(sha256=sha(p),text=p.read_text()) for p in [R/'STEERING.md',R.parent/'STEERING.md']}
save(R/'steering-read-at-handoff.json',dict(read_utc=datetime.datetime.now(datetime.timezone.utc).isoformat(),files=steering,precedence='Latest explicit resume007 instructions and resume007 steering govern; root-directory resume005 assignment is stale.'))
v.update(author_complete=True,frozen=True,independent_review=False,
  scope='Type-0 original all-witness specialization; genuine rounded adjunctions and simultaneous compact support geometry, not original upper crossing',
  consumer='Poincare4D.NativeCriticalAttachment.exists_actual_joint_handles_and_native_rounded_attachments',
  original_supplier='Poincare4D.NativeRegularSlabProduct.exists_actual_joint_handles_and_native_regular_slab_products',
  full_lower_attaching_formulas_preserved=True,actual_nonempty_rounded_target_proved=True,
  conditional_family_regular_premises=['No other original native critical point in the selected original symmetric band','Both original end restrictions have no critical points throughout that original band'],
  unique_critical_values_added_to_all_witness_theorem=False,
  old_original_closed_handles_retained=True,smaller_new_rounding_regions_inside_original_closed_handles=True,
  combined_simultaneous_modification_and_attachment_not_proved=True,
  native_time_dependent_isotopy_transport_not_proved=True,
  whole_source_compile_count=11,final_compile_warning_count=0,
  compiled_artifact_manifest='evidence/compiled-artifacts-sha256.json',
  failed_gate_retained='evidence-failed-001',
  development_diagnostics='Earlier syntax, declaration elaboration, deprecated simp names and unused-section-variable warnings were corrected; final eleven native compiles have zero warnings. The first fresh gate failed on syntax before audit and is not claimed as successful.',
  frozen_utc=datetime.datetime.now(datetime.timezone.utc).isoformat())
save(R/'verification.json',v)
p=R/'HANDOFF.md';s=p.read_text().replace('Status: final native verification in progress; not independent acceptance.','Status: AUTHOR_COMPLETE, frozen, pending nonauthor review; not independent acceptance.')
s=s.replace('Preserve a previous evidence directory\ninstead of overwriting frozen results.','An independent reviewer must use its own fresh output prefix and preserve\nthis author evidence read-only.')
s=s.replace('Final\ncounts and warning status will be recorded below from the completed gate.','Final\ncounts and warning status are recorded below from the completed gate.')
s+='''

## Completed final gate

- Official Lean 4.35.0, arm64 Apple Darwin; 11 fresh whole-source compiles
  (nine mathematical modules plus both audit modules), zero warnings.
- All 159 mathematical declarations audited natively, including 2 private
  and 37 internal/generated declarations. Every axiom set is contained in
  `{propext, Classical.choice, Quot.sound}`; no owned unsafe/axiom declarations.
- Both compiled audit modules also checked by a native no-object reader:
  zero auxiliary declarations, so none escape the audit.
- 7,198 resolved source headers, 7,196 actual native loader paths, 7,187 reused
  imported objects checked against exact source/object hashes.
- All 61,489 tracked prerequisite/source/evidence hashes unchanged across
  the fresh gate. No development-target fallback, shared object writes,
  old artifact mutation or toolchain/config change.
- Source hashes: `source-sha256.json` / `source-sha256.txt`. Fresh native
  object/artifact hashes: `evidence/compiled-artifacts-sha256.json`.
  Full author record: `verification.json`. Final freeze: `final-freeze.json`.
- Latest task-local and root STEERING files re-read at handoff; exact snapshots
  and hashes are in `steering-read-at-handoff.json`. Task-local resume007
  directions take precedence over the stale root-directory resume005 label.

No original upper-sublevel crossing, all-three-stratum crossing or original
Poincare completion is claimed. This frozen result awaits root-arranged
independent review.
'''
p.write_text(s)
p=R/'progress.json';d=json.loads(p.read_text());d.update(status='AUTHOR_COMPLETE_FROZEN_PENDING_NONAUTHOR_REVIEW',author_complete=True,frozen=True,independent_review=False,final_mathematical_compile_warnings=0,whole_source_compile_count=11,audited_declarations=159,audited_private=2,audited_internal_generated=37,allowed_axioms=['propext','Classical.choice','Quot.sound'],compiled_auxiliary_modules_audited=True,read_only_prerequisite_hashes_unchanged=61489,actual_loader_paths_verified=7196,source_headers_resolved=7198,last_completed_native_command='Official Lean --stdin auxiliary reader importing NativeAttachmentAuditCheck; AUXILIARY_COMPILED_DECLARATIONS 0',result='Actual rounded attachments and simultaneous compact disjoint modification regions inside original handles, preserving both ends and all original Type-0 witnesses',remaining=['Native time-dependent normalized tangent family field and boundary-preserving transport to original upper sublevel','Combined simultaneous modification with compatible shared crossing scales','Actual half-handle and all-three-stratum critical crossing','Universe-polymorphic extension of the monomorphic reference rounding construction','Original full Poincare formalization'],original_poincare_complete=False,updated=datetime.datetime.now(datetime.timezone.utc).isoformat());save(p,d)
files=list(R.glob('*.lean'))+[R/n for n in ['HANDOFF.md','GAP.md','SPEC.md','SIGNATURE_AND_PRODUCERS.md','verification.json','progress.json','source-sha256.json','source-sha256.txt','source-order.json','reference-order.json','environment.json','build.py','verify007.py','verify_auxiliary.py','finalize.py','inspected-reference-sha256.json','steering-read-at-handoff.json']]
files+=list(p for p in EV.rglob('*') if p.is_file())
save(R/'final-freeze.json',dict(status='AUTHOR_COMPLETE_FROZEN_PENDING_NONAUTHOR_REVIEW',created_utc=datetime.datetime.now(datetime.timezone.utc).isoformat(),sha256={str(p.relative_to(R)):sha(p) for p in sorted(set(files))}))
print('FROZEN',len(files),'files; 159 declarations; 11 compiles; zero warnings')
