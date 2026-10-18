"""Final freeze of exact nonauthor finite one-value attachment review."""
from pathlib import Path
from datetime import datetime,timezone
import hashlib,json
R=Path(__file__).resolve().parent;ROOT=R.parents[3];WAVE=R.parent.parent
A=WAVE/'proper_joint_handles/resume-011';PEER=R.parent/'resume-018'
sha=lambda p:hashlib.sha256(Path(p).read_bytes()).hexdigest()
read=lambda p:json.loads(Path(p).read_text())
save=lambda p,d:p.write_text(json.dumps(d,indent=2,ensure_ascii=False)+'\n')
v=read(R/'evidence/native-verification.json');sf=read(R/'SOURCE_FREEZE.json')
assert v['status']=='INDEPENDENT_NATIVE_PASS_SEMANTIC_FINALIZATION_PENDING'
before=read(R/'evidence/hashes-before.json');after=read(R/'evidence/hashes-after.json');assert before==after
print('Rechecking unchanged selected inputs',len(after),flush=True)
assert all(sha(ROOT/n)==h for n,h in after.items())
assert all(sha(ROOT/n)==h for n,h in read(R/'evidence/author-before.json').items())
assert all(sha(ROOT/n)==d['sha256'] for n,d in read(R/'semantic-reference-lock.json')['references'].items())
assert read(R/'supplier-comparison.json')['exact_old_signature_plus_one_conjunct']
counts=v['owner_counts'];math=sf['mathematical_source_order'];aux=sf['auditors']
assert all(counts[n]>0 for n in math) and all(counts[n]==0 for n in aux)
rows=read(R/'evidence/compiled-declarations.json');loaded=read(R/'evidence/actual-loader-provenance.json')
assert len(rows)==sum(counts.values()) and all(set(d['axioms'])<={'propext','Classical.choice','Quot.sound'} for d in rows)
fresh=read(R/'evidence/fresh-artifacts-immediate.json');assert all(sha(ROOT/n)==h for n,h in fresh.items())
for n,d in sf['sources'].items():assert sha(ROOT/d['source'])==d['sha256']
now=datetime.now(timezone.utc).isoformat()
save(R/'evidence/final-input-recheck.json',dict(status='PASS',hash_count=len(after),all_hashes_unchanged=True,semantically_inspected_contracts_unchanged=True,recorded_utc=now))
author_art=read(A/'evidence/compiled-artifacts-sha256.json')
identities={n:dict(fresh_object_sha256=sha(R/'objects'/(n+'.olean')),author_frozen_object_sha256=author_art['evidence/objects/'+n+'.olean'],
    byte_identical=sha(R/'objects'/(n+'.olean'))==author_art['evidence/objects/'+n+'.olean'],fresh_selected_path=loaded[n]['selected_path']) for n in math+aux}
save(R/'evidence/fresh-author-object-comparison.json',identities)
save(R/'SOURCE_OBJECT_FREEZE.json',dict(recorded_utc=now,sources=sf['sources'],fresh_artifacts=fresh,owner_counts=counts,
    recursive_headers=dict(path='evidence/real-headers.json',sha256=sha(R/'evidence/real-headers.json'),count=len(loaded)),
    actual_loader=dict(path='evidence/actual-loader-provenance.json',sha256=sha(R/'evidence/actual-loader-provenance.json'),count=len(loaded)),
    selected_accepted_pairs=dict(path='evidence/accepted-prerequisite-pairs.json',sha256=sha(R/'evidence/accepted-prerequisite-pairs.json'),count=v['accepted_prerequisite_pairs']),
    accepted_receipt=dict(path='evidence/accepted-receipt.json',sha256=sha(R/'evidence/accepted-receipt.json')),
    compiled_census=dict(path='evidence/compiled-declarations.json',sha256=sha(R/'evidence/compiled-declarations.json'),all_owned=len(rows)),
    native_hash_locks=dict(path='evidence/hashes-after.json',sha256=sha(R/'evidence/hashes-after.json'),count=len(after)),
    author_object_comparison=identities,no_author_or_development_target_fallback=True,old_libraries_rebuilt=False,old_declarations_reaudited=False))
steering=[]
for p in [R/'STEERING.md',R.parent/'STEERING.md']:
    if p.is_file():steering.append(dict(source=str(p),sha256=sha(p),text=p.read_text()))
save(R/'STEERING_READOFF.json',dict(recorded_utc=now,files=steering,
    interpretation='Active/direct assignment resume-019 nonauthor review of frozen proper011 only. Root owns acceptance/canonical C promotion and consultations. No outside writes, old proof edits, new workers, external messages or consultation.'))
owner_text=', '.join(n+' '+str(counts[n]) for n in math)
report=f'''**Independent nonauthor PASS for the actual finite simultaneous SAME-value INTERIOR critical-cluster attachment. Root acceptance is separate.** I read the complete frozen SPEC/GAP/HANDOFF/SIGNATURE_AND_PRODUCERS, all FIVE mathematical sources (822 lines) and both auditors (43 lines). No mathematical blocker was found. The final author freeze/verification were present and all seven hashes stable before any review compilation. `SEMANTIC_REVIEW.md` gives the full proof-by-proof mathematical assessment; exact sources and artifacts are bound by SOURCE_FREEZE.json, SOURCE_OBJECT_FREEZE.json and FINAL_FREEZE.json.

The formerly missing finite lower/handle quotient map is actually constructed. Its domain is the original lower sublevel g≤c-b/4 together with the SIGMA family of ALL original LevelCluster cells Disk(k_i)×Disk(5-k_i), identifying their COMPLETE actual attaching faces by the original roundingAttaching/modelHandleMap formulas. The accepted cluster indexes every original critical point at c; no singleton/cardinality-one or globally distinct-critical-values premise is added, and the indices can vary. Empty attaching face at k=0, zero-dimensional factor at k=5 and empty lower sublevel are allowed. This is on the SAME original capped W/native J, not a replacement boundaryless manifold or modified original g.

`FiniteDisjointAdjunction` defines a genuine common patched lower map: the actual lower rounding in the unique support containing a point, identity outside all supports. Closedness, finiteness and disjointness prove neighborhood equality with one continuous lower map even across support boundaries. Actual one-handle coherence proves equality on every full attaching face; the simultaneous map is a literal Quot.lift. Native sigma/sum/quotient topology gives continuity. Coverage uses the actual one-handle inverse inside each support and the original lower copy outside them. Injection is proved by all four cell/lower representative cases, using true support membership iff, disjointness and well-defined insertion of a one-handle quotient into the finite quotient. Compactness of the ORIGINAL lower and finite full cells gives the continuous inverse by the native compact-to-Hausdorff theorem. No desired simultaneous map/inverse or gluing certificate is input.

`ClusterAdjunctionGeometry` proves the WHOLE refined closed chart ball lies in the ORIGINAL full closed handle via actual radius min(R,smoothRadius)/8 bounds and modelHandleMap_range. Hence the supports really are disjoint by original handle separation; chart targets need not be disjoint. The actual oneHomeomorph is constructed from the proved common-epsilon subtype transport and accepted one-handle roundingHomeomorph. Exact lower/cell formulas, off-support identity, stay-inside support and ENTIRE cell support confinement are proved from the real reference estimates. The aggregate equals that individual rounding throughout each support and literal g+b/4 outside all supports, proving the required exact target comparisons. Every generic finite-realization premise is discharged by these actual native facts.

`ClusterScales.finiteAttachment` instantiates this actual realization onto the ENTIRE aggregate rounded sublevel. It retains the common lower formula, full handleRoundEmbedding cell formula, exact seams, original attaching height and complete original cell lower-preimage face equation. Its protected-set theorem gives the exact lower-copy preimage for EVERY subset of original protectedEnds, including both complete ends and old end boxes. The actual simultaneous lower map fixes the original Deep sublevel; the reference lower-deep proof and exact common scales were inspected, not assumed as a desired relative condition.

`ClusterDynamics.finiteEntireUpperAttachment` is literally finiteAttachment.trans roundedToOriginalUpper, using the exact ROOT_ACCEPTED010 actual comparison. Its target is the ENTIRE original g≤c+b/4 sublevel. Forward/lower/full-cell formulas use the actual endpoint flow; the inverse is the finite-attachment inverse after the already proved backward endpoint comparison. Both inverse laws and both continuities are actual homeomorphism laws. The protected lower-copy equations composed with accepted separate end invariance give separate bottom/top membership iff and the actual inverse-end statements. Original Deep lower points are fixed by both stages; an upper Deep point has a derived original lower-membership proof and its inverse is the literal lower copy. Nonemptiness comes from the selected ORIGINAL critical point in the entire upper, then the actual inverse, never from an unjustified nonempty lower set.

The terminal `Poincare4D.NativeFiniteClusterFlow.exists_actual_joint_handles_and_finite_cluster_attachments` consumes the full construction. It calls the unchanged original010 all-witness supplier ONCE, retains the literal U/W/g/end data/chart c/hc/retractions/exhaustions/levels/nonempty cap witnesses/controls and all preceding handles/products/crossings, and appends exactly one new conjunct. Independent whole-signature comparison removes only that new conjunct and normalizes whitespace; the complete old signature is identical. It takes T/C/G from the accepted actual comparison property, original g continuity and ORIGINAL compact-sublevel output, then constructs both finite homeomorphisms. No new caller field/flow/finite-attachment certificate is supplied. Original compatible puncture smoothing c/hc, Type0 and the two ORIGINAL end-regularity-at-selected-value hypotheses remain explicit and unchanged.

This closes the precise finite SAME-value INTERIOR attachment gap from010. It does NOT order/compose distinct critical values in a larger slab, cross end-critical half-handles or simultaneous three-stratum values, prove prescribed overlap equality with an unrelated regular transport, or establish whole handle calculus/DET/S2/Poincare. The rounded finite map has exact old end-box lower-copy preimages; the final flow is not asserted to fix every old end box pointwise. The frozen author's bounded claim/GAP state these limitations honestly.

The independent official Lean4.35.0 gate freshly compiled exactly SEVEN complete sources from an initially absent own prefix: five mathematics plus two auditors. Every mathematical compile log is zero bytes; auditor logs contain only native informational output and zero diagnostics. Actual census measures {v['all_owned_math']} mathematical declarations: {v['public_count']} public, {v['private_count']} private and {v['generated_nonprivate_count']} further generated ({v['internal_includes_private']} total internal). Per-owner counts: {owner_text}. Both compiled auditor modules are in the actual loader and were independently queried; each owns zero declarations. Native setExporting false/module ownership enumerates every private/generated name. Recursive collectAxioms permits only propext/Classical.choice/Quot.sound; own axioms/unsafe/partial/implemented_by are rejected, with comment-stripped source scans also rejecting sorry/admit/sorryAx/forbidden forms. Counts were measured, not forced to the author expectation.

Exact ROOT_ACCEPTED018 receipt/report/verification/final-freeze hashes were checked. ONLY selected old recursive source/object/compiler families and receipt controls were read/locked; unselected old artifacts and old declaration censuses were not rescanned. The actual loader measures {v['actual_loader_count']} modules =7 fresh+{v['accepted_prerequisite_pairs']} exact accepted010/native reused pairs. The old010 auditors are not imported. Every selected source/physical object/compiler companion matches the accepted receipt bank and the author's final accepted dependency pair. Recursive source headers equal native findOLean membership, and all seven targets load ONLY this review's fresh objects. No author003–011/development fallback, old proof/library rebuild, repeat of018's gate, broad Lake build or old all-declaration recensus occurred. All {v['hash_lock_count']} before/after locks agree and were rechecked at finalization; all frozen author011 artifacts remain unchanged. Full source/object/receipt/loader/census manifests and raw logs are preserved. This gate had no build or reporting failure; the earlier018 Array-reporting issue was corrected in the mechanical runner before use here.

Authorship: this reviewer authored none of the five mathematical targets or two auditors. The accepted018 work was this reviewer's NONAUTHOR review, reused read-only as accepted evidence; known earlier worker-authored radial/nearby/identity/recenter/uniform mathematical modules are absent from this closure. Runner plumbing was mechanically adapted from018; the new mathematical assessment is independent. All writes are confined to resume-019. No author/accepted/canonical/reference/toolchain/config file was changed, no consultation/message/worker/publication/auth/sandbox action was taken. Model gpt-6.1-sol, reasoning effort max. Root owns acceptance, canonical integration and the broader Poincare goal.
'''
(R/'REPORT.md').write_text(report)
handoff=f'''**Independent nonauthor PASS; root acceptance remains separate.** Exact frozen proper_joint_handles/resume-011: five whole mathematical sources (822 lines) and two whole auditors (43 lines), read, fresh-compiled and all-owned audited. No mathematical blocker found.

`ClusterScales.finiteAttachment` constructs the ACTUAL original lower/full-handle sigma-adjunction onto the entire aggregate rounded sublevel, with common lower map, exact full attaching seams/cell formulas, native quotient topology, continuity/injection/coverage/continuous inverse, full protected lower-copy preimages and original Deep fixing. `ClusterDynamics.finiteEntireUpperAttachment` composes it with accepted010's actual endpoint comparison onto the ENTIRE original upper, retaining actual inverse, separate ends and original Deep. All original points at one value and varying indices are allowed; no singleton/distinct-critical-values premise or desired finite-map certificate is input.

Terminal `Poincare4D.NativeFiniteClusterFlow.exists_actual_joint_handles_and_finite_cluster_attachments` consumes this in the exact old all-witness supplier, called once. All old witnesses/controls/c-hc/Type0 retained; only one new conjunct is appended. Original end regularity at the selected value remains explicit. Distinct-value composition, end-critical half-handles, prescribed overlap gluing, full handle calculus/DET/S2/Poincare remain open.

Official4.35 fresh7: measured {v['all_owned_math']} mathematical declarations, both auditor owners0, std3/safety PASS, zero diagnostics. Actual loader {v['actual_loader_count']}=7 fresh+{v['accepted_prerequisite_pairs']} selected exact accepted010/native pairs; {v['hash_lock_count']} unchanged locks. No old proof rebuild/recensus/repeat018 gate, author/development target fallback or outside writes. Source/object/receipt/loader/fullartifact manifests are frozen here; prefix `{R/'objects'}`. See REPORT.md, SEMANTIC_REVIEW.md, verification.json and FINAL_FREEZE.json. Root owns acceptance and direction.
'''
(R/'HANDOFF.md').write_text(handoff)
v.update(status='INDEPENDENT_REVIEW_PASS_PENDING_ROOT_ACCEPTANCE',nonauthor_review=True,reviewer_authored_targets=[],
    complete_math_sources_read=5,complete_math_lines_read=822,complete_auditor_sources_read=2,complete_auditor_lines_read=43,semantic_blockers=[],
    final_author_freeze_present_before_compile=True,all_source_hashes_stable_before_compile=True,
    actual_original_lower_sigma_full_handle_adjunction=True,actual_common_lower_map_and_seams=True,
    native_quotient_topology_continuity_injectivity_coverage_proved=True,continuous_inverse_from_original_compact_lower_and_finite_cells=True,
    all_generic_gluing_premises_discharged_by_actual_native_geometry=True,full_original_faces_and_varying_indices=True,
    actual_entire_original_upper_composition=True,both_protected_end_preimages=True,original_deep_forward_and_inverse_laws=True,
    original_critical_point_nonempty_witness=True,original_W_native_J_g_retained=True,all_original_witnesses_controls_and_Type0_retained=True,
    original_compatible_puncture_smoothing_c_hc_explicit=True,original_end_regularity_at_value_explicit=True,
    no_singleton_or_globally_distinct_critical_values_assumption=True,no_desired_finite_map_or_homeomorphism_input=True,
    actual_same_value_interior_finite_attachment_proved=True,multiple_distinct_value_composition_proved=False,
    end_critical_half_handle_crossing_proved=False,prescribed_regular_flow_overlap_equality_proved=False,
    full_handle_calculus_DET_S2_or_Poincare_proved=False,gate_outputs_stopped=True,final_input_recheck_pass=True,
    source_freeze_sha256=sha(R/'SOURCE_FREEZE.json'),source_object_freeze_sha256=sha(R/'SOURCE_OBJECT_FREEZE.json'),
    author_final_freeze_sha256=sha(A/'final-freeze.json'),author_verification_sha256=sha(A/'verification.json'),
    report_sha256=sha(R/'REPORT.md'),handoff_sha256=sha(R/'HANDOFF.md'),semantic_review_sha256=sha(R/'SEMANTIC_REVIEW.md'),
    root_acceptance_claimed=False,original_poincare_complete=False,recorded_utc=now)
save(R/'verification.json',v)
p=read(R/'progress.json');p.update(status='complete',milestone='independent_finite_one_value_attachment_review_PASS_frozen_root_acceptance_pending',
    all_owned_math=v['all_owned_math'],auditor_owners={n:counts[n] for n in aux},actual_loader_count=len(loaded),hash_locks=len(after),
    source_semantic_blocker_found=False,source_and_gate_outputs_frozen=True,nonauthor_review=True,root_acceptance_claimed=False,
    actual_same_value_finite_interior_attachment_verified=True,distinct_value_and_end_critical_crossings_not_claimed=True,
    original_poincare_complete=False,updated_utc=now);save(R/'progress.json',p)
exclude={'FINAL_FREEZE.json','finalization.log','events.jsonl','process.json','previous-process.json','stderr.log','stdout.log','exit.json','FINAL.txt'}
files={}
for p in sorted(R.rglob('*')):
    if not p.is_file():continue
    n=str(p.relative_to(R))
    if n in exclude:continue
    assert not p.is_symlink();files[n]=dict(sha256=sha(p),bytes=p.stat().st_size)
save(R/'FINAL_FREEZE.json',dict(status=v['status'],recorded_utc=now,role='independent nonauthor finite attachment review',reviewer_authored_targets=[],
    sources=sf['sources'],artifacts=files,artifact_count=len(files),runtime_self_exclusions=sorted(exclude),
    native_all_owned_math=v['all_owned_math'],auditor_owners={n:counts[n] for n in aux},actual_loader_count=len(loaded),
    gate_outputs_stopped=True,model='gpt-6.1-sol',model_reasoning_effort='max',write_scope='resume-019 only',
    root_acceptance_claimed=False,actual_same_value_finite_interior_attachment_verified=True,
    multiple_distinct_value_composition_proved=False,end_critical_half_handle_crossing_proved=False,original_poincare_complete=False))
assert all(sha(R/n)==d['sha256'] for n,d in files.items())
print('INDEPENDENT FINAL FREEZE',len(files),sha(R/'FINAL_FREEZE.json'),flush=True)
