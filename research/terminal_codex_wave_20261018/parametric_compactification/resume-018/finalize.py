"""Freeze the nonauthor review, preserving all author/accepted evidence."""
from pathlib import Path
from datetime import datetime,timezone
import hashlib,json
R=Path(__file__).resolve().parent;ROOT=R.parents[3];WAVE=R.parent.parent
A=WAVE/'proper_joint_handles/resume-010';PEER=WAVE/'periodic_lift/resume-014'
sha=lambda p:hashlib.sha256(Path(p).read_bytes()).hexdigest()
read=lambda p:json.loads(Path(p).read_text())
save=lambda p,d:p.write_text(json.dumps(d,indent=2,ensure_ascii=False)+'\n')
v=read(R/'evidence/native-verification.json');sf=read(R/'SOURCE_FREEZE.json')
assert v['status']=='INDEPENDENT_NATIVE_PASS_SEMANTIC_FINALIZATION_PENDING'
before=read(R/'evidence/hashes-before.json');after=read(R/'evidence/hashes-after.json');assert before==after
print('Rechecking unchanged native inputs',len(after),flush=True)
assert all(sha(ROOT/n)==h for n,h in after.items())
assert all(sha(ROOT/n)==h for n,h in read(R/'evidence/author-before.json').items())
refs=read(R/'semantic-reference-lock.json')['sources'];assert all(sha(ROOT/n)==d['sha256'] for n,d in refs.items())
assert read(R/'supplier-comparison.json')['exact_old_signature_retained_with_only_new_conjunct']
counts=v['owner_counts'];math=sf['mathematical_source_order'];aux=sf['auditors']
assert all(counts[n]>0 for n in math) and all(counts[n]==0 for n in aux)
rows=read(R/'evidence/compiled-declarations.json');loaded=read(R/'evidence/actual-loader-provenance.json')
assert len(rows)==sum(counts.values()) and all(set(d['axioms'])<={'propext','Classical.choice','Quot.sound'} for d in rows)
fresh=read(R/'evidence/fresh-artifacts-immediate.json');assert all(sha(ROOT/n)==h for n,h in fresh.items())
for n,d in sf['sources'].items():assert sha(ROOT/d['source'])==d['sha256']
now=datetime.now(timezone.utc).isoformat()
save(R/'evidence/final-input-recheck.json',dict(status='PASS',hash_count=len(after),all_hashes_unchanged=True,all_semantically_inspected_reference_sources_unchanged=True,recorded_utc=now))
author_art=read(A/'evidence/compiled-artifacts-sha256.json')
identities={n:dict(fresh_object_sha256=sha(R/'objects'/(n+'.olean')),author_frozen_object_sha256=author_art['evidence/objects/'+n+'.olean'],
    byte_identical=sha(R/'objects'/(n+'.olean'))==author_art['evidence/objects/'+n+'.olean'],fresh_selected_path=loaded[n]['selected_path']) for n in math+aux}
save(R/'evidence/fresh-author-object-comparison.json',identities)
save(R/'SOURCE_OBJECT_FREEZE.json',dict(recorded_utc=now,sources=sf['sources'],fresh_artifacts=fresh,owner_counts=counts,
    real_headers=dict(path='evidence/real-headers.json',sha256=sha(R/'evidence/real-headers.json'),count=len(loaded)),
    actual_loader=dict(path='evidence/actual-loader-provenance.json',sha256=sha(R/'evidence/actual-loader-provenance.json'),count=len(loaded)),
    accepted_pairs=dict(path='evidence/accepted-prerequisite-pairs.json',sha256=sha(R/'evidence/accepted-prerequisite-pairs.json'),count=v['accepted_prerequisite_pairs']),
    compiled_census=dict(path='evidence/compiled-declarations.json',sha256=sha(R/'evidence/compiled-declarations.json'),all_owned=len(rows)),
    native_hash_locks=dict(path='evidence/hashes-after.json',sha256=sha(R/'evidence/hashes-after.json'),count=len(after)),
    author_object_comparison=identities,no_author_or_development_target_fallback=True,old_libraries_rebuilt=False,old_declarations_reaudited=False))
steering=[]
for p in [R/'STEERING.md',R.parent/'STEERING.md']:
    if p.is_file():steering.append(dict(source=str(p),sha256=sha(p),text=p.read_text()))
save(R/'STEERING_READOFF.json',dict(recorded_utc=now,files=steering,
    interpretation='Latest direct task is resume-018 independent nonauthor review of frozen proper010 only. Parent STEERING still labels an old014 task. No author/canonical/old-evidence writes, new producer, child worker or root-acceptance claim.'))
report=f'''**Independent nonauthor PASS for the bounded finite critical-value cluster aggregate comparison. Root acceptance is separate.** I read all14 complete mathematical sources (2,079 lines), both complete auditors (43 lines), and the full frozen HANDOFF/GAP/SIGNATURE_AND_PRODUCERS/SPEC. No mathematical defect was found in the stated producer. The source hashes and complete source/artifact locks are in SOURCE_FREEZE.json and SOURCE_OBJECT_FREEZE.json; SEMANTIC_REVIEW.md gives the detailed proof-by-proof analysis.

The result uses the SAME original capped W and native J=(self Euclidean4).prod(halfSpace1), with suspension J.prod(self R). The full actual critical-value fiber is indexed, not a singleton. Finiteness of the ORIGINAL interior critical set gives an actual positive CLOSED band covering every original g-critical point there; finite original end critical sets plus explicit end regularity AT c give a common end-regular band. The selected original critical point is a genuine nonempty witness. Arbitrarily many points sharing c and different Morse indices are permitted; there is no global distinct-critical-values or hidden isolated-point premise.

A finite positive minimum constructs the common b and literal epsilon=b/4, r=sqrt(b)/2, delta=theta=b/20, tau=b/200. Actual min(R,smoothRadius)/8 roundings lie in the original whole handles by modelHandleMap_range, so old whole-handle separation controls the entire compact modification regions. The actual finite sum is g+epsilon+sum_i(rounded_i-g-epsilon). Its local germs equal the actual chart comparisons; outside their union it is the literal shifted g. The new local regularity proof extracts the inside-chart branch using the real reference model derivative and actual chart chain rule, without the old global hunique premise. Exhaustive original critical-center coverage proves the outside branch. Aggregate regularity, joint smoothness, entire compact thin strip and original deep separation are outputs, not supplied desired certificates.

The aggregate spatial field is constructed on the WHOLE original native atlas by genuine bottom/top/interior local fields and accepted constrained partition-of-unity gluing. It has exact rate -1 on the entire strip, global rate [-1,0], compact support, end tangency and actual nonzero strip values. Actual chi/rho/temporal cutoffs construct the compact suspension. The joint rate cancels on the strip; time speed is in [0,1] globally and equals1 only where proved active. Accepted009 native product completeness and accepted006 continuity supply the real complete flow and arbitrary-time joint continuity, without a BoundarylessManifold W or W×R instance. The only scalar boundaryless completeness use is on R itself.

Cutoff equilibria and uniqueness confine scalar traces; actual off-active/deep stationarity and the flow law give active membership iff. Actual forward/backward time confinement is proved BEFORE endpoint inverse laws. Hence the literal spatial maps flow(x,0,1).fst and flow(y,1,-1).fst satisfy both inverse laws: active trajectories have the required parameter endpoints; off-active trajectories are spatially fixed. The scalar thin-band derivative argument proves rounded(x)≤c iff g(endpoint(x))≤c+b/4 for EVERY original x:W. Thus the restricted homeomorphism targets the ENTIRE original upper sublevel, with actual inverse, separate complete bottom/top membership iff and both original Deep fixing laws. No unsupported globally unit time field or thin-strip trajectory-confinement premise is used.

The terminal `Poincare4D.NativeFiniteClusterFlow.exists_actual_joint_handles_and_finite_cluster_comparisons` consumes all these producers. Independent literal signature comparison confirms that removing only its appended new conjunct gives EXACTLY the entire old009 signature after whitespace normalization. The old supplier is called once; every literal witness, original g/end functions, original levels/exhaustions/retractions, nonempty cap/U evidence, old handles/products/crossings and all controls are retained. Type0 and original genuine puncture smoothing c/hc remain explicit. End regularity at the selected critical value remains explicit. No field, flow, aggregate regularity, wanted homeomorphism or unique critical point is a new caller premise.

The finite lower/handle adjunction onto the aggregate rounded sublevel remains OPEN. The missing map needs the actual sigma attaching family, simultaneous rounded lower map and actual cell formulas, continuity, injectivity, coverage and protected-set preimages. Individual one-handle lower maps do not supply this finite map. The new upper comparison would compose with such a future map; it is not itself a finite attachment. Distinct-value band composition, end-critical half-handles, prescribed overlap agreement with an existing regular flow, handle calculus, DET, S2 and original Poincare remain unproved. Rounding perturbations avoid old end boxes; the flow is not asserted to fix every box pointwise. The frozen author claim records these limitations honestly.

The fresh official Lean4.35 gate compiled ALL16 whole sources (14 mathematical +2 auditors) from an initially absent independent objects prefix. Every mathematical compile log is exactly zero bytes. Auditor logs contain only requested native informational output, with zero diagnostics. All actual {v['all_owned_math']} mathematical declarations were independently enumerated with setExporting false and real module ownership, including {v['private_count']} private and {v['internal_includes_private']} total internal names ({v['generated_nonprivate_count']} further generated); public count {v['public_count']}. BOTH compiled auditors were independently queried and own zero declarations. Native collectAxioms checked every owned declaration; only propext/Classical.choice/Quot.sound occur. Own axioms, unsafe, partial and implemented_by are rejected, and source scans reject sorry/admit/sorryAx/forbidden forms. Counts were measured, not forced. Comparison with the author's census is preserved separately.

The exact ROOT_ACCEPTED periodic_lift/resume-014 receipt, report/verification/freeze and its complete frozen source/artifact inventory were checked. The actual native closure measures {v['actual_loader_count']} modules =16 fresh+{v['accepted_prerequisite_pairs']} reused accepted original009/native pairs. Every reused source, selected/physical object and compiler companion family matches the accepted independent receipt bank, also matching the author's final accepted dependency pairs. Actual recursive source headers equal native findOLean membership, and all16 target loaders select ONLY this review's fresh objects. No author003–010/development target fallback, old library rebuild, broad Lake build or old declaration recensus was performed. All {v['hash_lock_count']} before/after locks agree and were rechecked at finalization. The full author freeze is unchanged. Any newly locked .trace metadata is explicitly recorded as metadata, not proof acceptance.

Mechanical runner plumbing was adapted from frozen017 and accepted014; the full mathematical reading and judgments here are independent. This reviewer authored none of the targets. Earlier field/local-dynamics/rounding reviews were reused as accepted reviews; known earlier worker-authored radial/nearby/identity/recenter/uniform proofs are absent from this actual closure. No prior proof/evidence/canonical/toolchain/config was edited. No extra worker, external message, submission, auth or sandbox change occurred. A read-only process-list query was denied by the sandbox and was not repeated; it was not used as evidence or a build prerequisite. Model gpt-6.1-sol, reasoning effort max. All writes are in resume-018. This is independent reviewer PASS, with root acceptance/integration left to root.

The first Python reporting stage failed AFTER all16 compiles and the independent strict native audit had exited0: it parsed Lean's axiom Array `#[...]` as a List. The original runner and traceback remain unchanged in verify.py/fresh-gate.log. A separate post-gate.py parses the ORIGINAL successful native output with its actual Array syntax, rechecks all source/object/loader/owner identities and original before/after locks, and writes the reports. No proof or audit was rebuilt or rerun for this reporting correction. evidence/post-gate-recovery.json records the exact successful output and preserved failed-host artifacts; this host parser failure is not concealed as a flawless first runner pass.
'''
(R/'REPORT.md').write_text(report)
handoff=f'''**Independent nonauthor PASS; root acceptance remains separate.** Exact frozen proper_joint_handles/resume-010: all14 mathematical sources and2 auditors read, independently fresh-compiled and audited. No mathematical blocker found in the claimed bounded producer.

Terminal: `Poincare4D.NativeFiniteClusterFlow.exists_actual_joint_handles_and_finite_cluster_comparisons`. Constructs common scales for EVERY original point at a common critical value, an actual smooth aggregate on SAME W/native J, actual constrained compact field and cutoff suspension, complete native dynamics, literal endpoint/inverse and comparison onto ENTIRE original upper sublevel. Retains original all-witness tuple/controls, Type0 and c/hc. Explicit original end regularity at c remains; no global distinct values or isolated-point premise is added.

This is NOT the finite lower/handle attachment. The simultaneous lower/cell quotient-to-aggregate-rounded homeomorphism remains open, as do multivalue composition/end-critical crossing/overlap gluing/full DET/S2/Poincare. See GAP.md in frozen author source and this review's SEMANTIC_REVIEW.md.

Official4.35: fresh16, {v['all_owned_math']} math declarations, both auditor owners0, std3/safety PASS, zero diagnostics. Actual loader {v['actual_loader_count']}=16 fresh+{v['accepted_prerequisite_pairs']} exact accepted009/native pairs. {v['hash_lock_count']} fixed hashes unchanged. No author/development target fallback, old proof rebuild or old recensus. All earlier sources/evidence unchanged. Verification/freeze/complete source-object-loader provenance are in this directory. Fresh prefix `{R/'objects'}`. Reviewer authored none of the targets; earlier accepted review reuse is disclosed.

A host reporting parser failed on Lean's axiom Array syntax only after the successful fresh/native stages. Its raw traceback is preserved. post-gate.py recovered the original native output and checked all locks without rerunning Lean; evidence/post-gate-recovery.json records the correction honestly.
'''
(R/'HANDOFF.md').write_text(handoff)
v.update(status='INDEPENDENT_REVIEW_PASS_PENDING_ROOT_ACCEPTANCE',nonauthor_review=True,reviewer_authored_targets=[],
    full_math_sources_read=14,full_math_lines_read=2079,full_auditor_sources_read=2,full_auditor_lines_read=43,
    semantic_blockers=[],original_W_native_J_and_g_preserved=True,all_original_critical_points_at_c_covered=True,
    actual_common_scales_from_original_finiteness=True,no_global_distinct_critical_values=True,no_hidden_isolated_point_assumption=True,
    local_regularity_then_aggregate_field_proved=True,complete_native_flow_and_actual_cutoff_mechanics=True,
    actual_endpoint_inverse_onto_entire_original_upper=True,original_nonempty_witness=True,
    separate_entire_ends_and_original_deep_laws=True,unchanged_all_witness_supplier_consumed=True,
    exact_old_signature_plus_one_conjunct=True,Type0_retained=True,original_c_hc_smoothing_explicit=True,original_end_regularity_at_c_explicit=True,
    finite_lower_handle_adjunction_proved=False,full_finite_handle_attachment_proved=False,
    multiple_distinct_value_composition_proved=False,end_critical_crossing_proved=False,prescribed_regular_flow_overlap_equality_proved=False,
    full_handle_calculus_DET_S2_or_Poincare_proved=False,final_input_recheck_pass=True,
    source_freeze_sha256=sha(R/'SOURCE_FREEZE.json'),source_object_freeze_sha256=sha(R/'SOURCE_OBJECT_FREEZE.json'),
    author_final_freeze_sha256=sha(A/'final-freeze.json'),author_verification_sha256=sha(A/'verification.json'),
    report_sha256=sha(R/'REPORT.md'),handoff_sha256=sha(R/'HANDOFF.md'),semantic_review_sha256=sha(R/'SEMANTIC_REVIEW.md'),
    gate_outputs_stopped=True,root_acceptance_claimed=False,original_poincare_complete=False,recorded_utc=now)
save(R/'verification.json',v)
p=read(R/'progress.json');p.update(status='complete',milestone='independent_frozen_finite_cluster_review_PASS_root_acceptance_pending',
    all_owned_math=v['all_owned_math'],auditor_owners={n:counts[n] for n in aux},actual_loader_count=len(loaded),hash_locks=len(after),
    semantic_blocker_found=False,source_and_gate_outputs_frozen=True,nonauthor_review=True,root_acceptance_claimed=False,
    finite_handle_attachment_claimed=False,original_poincare_complete=False,updated_utc=now)
save(R/'progress.json',p)
exclude={'FINAL_FREEZE.json','finalization.log','events.jsonl','process.json','previous-process.json','stderr.log','stdout.log','exit.json','FINAL.txt'}
files={}
for p in sorted(R.rglob('*')):
    if not p.is_file():continue
    n=str(p.relative_to(R))
    if n in exclude:continue
    assert not p.is_symlink()
    files[n]=dict(sha256=sha(p),bytes=p.stat().st_size)
save(R/'FINAL_FREEZE.json',dict(status=v['status'],recorded_utc=now,role='independent nonauthor review',reviewer_authored_targets=[],
    sources=sf['sources'],artifacts=files,artifact_count=len(files),runtime_self_exclusions=sorted(exclude),
    native_all_owned_math=v['all_owned_math'],auditor_owners={n:counts[n] for n in aux},actual_loader_count=len(loaded),
    gate_outputs_stopped=True,model='gpt-6.1-sol',model_reasoning_effort='max',write_scope='resume-018 only',
    root_acceptance_claimed=False,finite_handle_attachment_proved=False,original_poincare_complete=False))
assert all(sha(R/n)==d['sha256'] for n,d in files.items())
print('INDEPENDENT FINAL FREEZE',len(files),sha(R/'FINAL_FREEZE.json'),flush=True)
