"""Freeze the bounded uniform-local-time author producer, not its root review."""
from pathlib import Path
from datetime import datetime,timezone
import hashlib,json
R=Path(__file__).resolve().parent;ROOT=R.parents[3]
sha=lambda p:hashlib.sha256(Path(p).read_bytes()).hexdigest()
read=lambda p:json.loads(Path(p).read_text())
save=lambda p,d:p.write_text(json.dumps(d,indent=2,ensure_ascii=False)+'\n')
v=read(R/'evidence/native-verification.json');sf=read(R/'SOURCE_FREEZE.json')
assert v['status']=='AUTHOR_NATIVE_PASS_HANDOFF_PENDING' and v['exact_root_accepted_prerequisites']
before=read(R/'evidence/hashes-before.json');after=read(R/'evidence/hashes-after.json');assert before==after
print('Final input locks',len(after),flush=True)
assert all(sha(ROOT/n)==h for n,h in after.items())
now=datetime.now(timezone.utc).isoformat()
save(R/'evidence/final-input-recheck.json',dict(status='PASS',count=len(after),all_unchanged=True,recorded_utc=now))
module='UniformLocalTimeExtension';src=R/(module+'.lean');obj=R/'objects'/(module+'.olean')
assert sha(src)==sf['sources'][module]['sha256']==v['source_sha256']
loaded=read(R/'evidence/actual-loader.json');headers=read(R/'evidence/real-headers.json')
assert loaded[module]['selected_path']==str(obj) and loaded[module]['sha256']==sha(obj)
save(R/'evidence/actual-loader-provenance.json',{n:dict(**d,source=str(ROOT/headers[n]['source']),source_sha256=sha(ROOT/headers[n]['source'])) for n,d in loaded.items()})
fresh=read(R/'evidence/fresh-artifacts-immediate.json');assert all(sha(ROOT/n)==h for n,h in fresh.items())
dev=R/'development/objects-03';dev_art={}
for p in sorted(dev.iterdir()):
    q=R/'objects'/p.name
    dev_art[str(p.relative_to(R))]=dict(sha256=sha(p),bytes=p.stat().st_size,byte_identical_fresh=q.is_file() and sha(q)==sha(p))
assert all(not list((R/'development'/n).iterdir()) for n in ['objects-01','objects-02'])
dev_equal=all(d['byte_identical_fresh'] for d in dev_art.values()) and len(dev_art)==len(fresh)
decl=read(R/'evidence/compiled-declarations.json');assert len(decl)==v['all_owned_count']
assert all(set(d['axioms'])<={'propext','Classical.choice','Quot.sound'} for d in decl)
save(R/'SOURCE_OBJECT_FREEZE.json',dict(recorded_utc=now,sources=sf['sources'],fresh_compiler_artifacts=fresh,
    successful_development_artifacts=dev_art,development_artifacts_byte_identical_fresh=dev_equal,
    measured_all_owned=len(decl),public=v['public_count'],private=v['private_count'],generated_nonprivate=v['generated_nonprivate_count'],
    actual_loader=dict(path='evidence/actual-loader-provenance.json',sha256=sha(R/'evidence/actual-loader-provenance.json'),count=len(loaded)),
    prerequisite_pairs=dict(path='evidence/accepted-prerequisite-pairs.json',sha256=sha(R/'evidence/accepted-prerequisite-pairs.json'),count=v['accepted_prerequisite_pairs']),
    recursive_headers=dict(path='evidence/real-headers.json',sha256=sha(R/'evidence/real-headers.json'),count=len(headers)),
    prerequisite_receipts=dict(path='evidence/prerequisite-receipts.json',sha256=sha(R/'evidence/prerequisite-receipts.json')),
    no_new_target_fallback=True,independent_review_of_this_new_source_performed=False,root_acceptance_claimed=False))
steering=[]
for p in [R/'STEERING.md',R.parent/'STEERING.md']:
    if p.is_file():steering.append(dict(source=str(p),sha256=sha(p),text=p.read_text()))
save(R/'STEERING_READOFF.json',dict(recorded_utc=now,files=steering,
    interpretation='Latest direct task is resume-016 uniform local-time cube step only. The source remains frozen; no duplicate basepath/gluing, prior-body/evidence or canonical writes.'))
math=(R/'MATHEMATICS.md').read_text().replace(
    'The source is development-compiled with zero diagnostics and body-frozen. Final verification is separately guarded by the exact ambient and parameter-fiber root receipts.',
    'The source is body-frozen and passed the final empty-prefix official4.35.0 whole-source/all-owned gate after both exact ambient and parameter-fiber root receipts were present. This is an author construction explanation; independent review of this new producer remains separate.')
(R/'MATHEMATICS.md').write_text(math)
pub=v['public_count'];private=v['private_count'];gen=v['generated_nonprivate_count']
report=f'''**Author PASS for the exact uniform local-time producer; independent root review and integration remain separate.** The new mathematical source is `UniformLocalTimeExtension.lean`, 168 lines, SHA256 `{sha(src)}`. Its public terminal is `LashofUniformLocalTime.exists_uniform_local_time_extension` at line29. `SIGNATURE.md` was written before the proof and records the requested output shape; the exact final native elaborated statement is retained in `evidence/signature.log`.

The original data are: arbitrary compact topological P, with no separation hypothesis; native finite-dimensional real normed E with explicit finrank4 and locally compact instance; actual opens Ω/U/N₀ with N₀⊆U⊆Ω; actual f:C((P×I)×U,E), each original U fiber injective and every value in Ω; original compact C⊆N₀; fixed s:I; actual B:P→(Ω≃ₜΩ) with both joint maps continuous, fixed outside one given compact Kbase⊆Ω, and B_p(x)=f((p,s),x) on the entire original N₀. C⊆U is therefore a derived original containment, not a new source assumption. Ω is never given a normed-vector-space structure. This theorem does not construct B: it uses the actual slice extension supplied by the intended lower-dimensional induction.

The conclusion constructs one actual open V⊃s, one compact S⊆Ω, one actual ambient-open N with C⊆N⊆N₀, and actual homeomorphisms R:P×V→(Ω≃ₜΩ). BOTH joint maps on (P×V)×Ω are continuous. The exact whole-Ω slice law is R(p,s)=B_p as equality of homeomorphisms. Both directions fix every point outside the SAME S. For every original p/t and every original U point x∈N, the exact original equation is R(p,t)(x)=f((p,t),x). Neither the time neighborhood, support, nor source germ varies with p.

The optional normalized-parameter law is proved as a UNIVERSAL CONDITIONAL OUTPUT: for any p₀ with B_p₀=id and f((p₀,t),x)=x for all t:I and every source x∈N₀, R(p₀,t)=id on the WHOLE Ω for EVERY t∈V. This is not just a vertex law and is not an extra premise imposed on the other conclusions. Empty compact C and empty P/source/ambient spaces are allowed by the stated hypotheses and actual constructions.

The proof constructs j:N₀→U by literal inclusion, F by restricting the original f and using its actual Ω landing proof, and gΩ((p,t),x)=B_p⁻¹(F((p,t),x)). Its actual joint continuity uses the supplied joint B inverse, not a pointwise continuity inference. Fiber injectivity is derived from the original f, B inverse and inclusion injections. The given entire-slice equation proves g((p,s),x)=x for every p and source x. Native compact-open curry is continuous because N₀ is open in locally compact E, and codomain restriction lands in the ORIGINAL `OriginalEmbeddings N₀ ⊥` subtype with genuine injection and empty fixed region. Thus a(p,s)=literal inclusion for all p.

Apply the actual near-inclusion section restricted to Ω with source N₀, compact C, D empty and V bottom. Its output supplies actual Q, total G on Q×Ω, a single physical compact T with compact Ω-preimage, and a common open N. These are proved producer outputs, not certificates passed to this new theorem. The actual open a⁻¹(Q) contains ALL P×{{s}}. `generalized_tube_lemma`, whose native statement/proof was inspected, uses compact univ:P and the compact singleton to construct one V containing s and landing in Q for ALL p/t. It imposes no Hausdorff condition on P. This is the point where genuine compact-parameter uniformity is obtained.

Pull back G through the actual continuous b:P×V→Q and use `ParameterHomeomorph.fiber` and its TWO joint-continuity theorems to obtain A. The actual section's inclusion fiber proves A=id whenever a=inclusion. Restore R(p,t)=A(p,t) followed by the SAME B_p. Joint forward continuity is composition with B; joint inverse continuity is composition A⁻¹(B⁻¹(x)) in the original product topologies. The support is exactly the constructed union Kbase∪(Ω inclusion)⁻¹(T), compact in Ω. Outside it A and B both fix the point, so R fixes it; inverse fixedness is derived using R injection and inverse law. The supports are not transported by an assumed family image. At s this proves R=B globally; on the common N cancellation of B with its inverse proves the original f equation. If the optional p₀ hypotheses hold, a(p₀,t) is literal inclusion on the ENTIRE N₀ for all t, so A and then R are globally identity on Ω throughout V. `MATHEMATICS.md` gives the complete semantic and subtype-accounting explanation.

This closes a local-time step suitable for the published cube induction from an actual slice B. It does not supply B, duplicate supported_avoidance's one-parameter basepath, perform finite interval gluing, prove the full cube induction or Theorem C/B, establish S2/smoothing, or complete the original Poincare formalization. The accepted normalization101 algebra was read but is not imported: restoration here depends on the first parameter and is a direct local construction. TimeCoverAssembly, TimeClamp, FiniteParameterPasting, ParametricNormalization and recentered015 are not in the actual proof dependency closure.

Both whole mathematical restriction sources (92+59 lines), ParameterFibers51 and normalization101 were read before proof construction. Exact current source hashes were checked against their freezes. Development used the exact frozen ambient author objects and ParameterFibers development object, explicitly labeled pending peer acceptance. Development attempt1 stopped on an invalid identifier modifier; attempt2 had one source-subtype projection inference error. Both failed source snapshots/logs and empty output directories are retained. Attempt3 compiled the whole 168-line source with zero diagnostics and that body was frozen. No proof source changed thereafter. The final gate waited for exact root acceptance of `ambient_restriction_and_recenter_review` and the TimeCover/ParameterFibers independent review. The former pack includes previously authored recentered015; this worker does not present that pack as this worker peer-reviewing its own source. The actual proof imports only LocalAmbientExtensionInOpen and ParameterFibers, never recentered015 or time-cover assembly.

The final empty-prefix gate freshly compiled exactly one COMPLETE new mathematical source on official Lean4.35.0, commit eb6cafb7290e8bd5f2937522d8d804f58f02bafc. Development and author target fallbacks were excluded. Each reused module's real source, physical object and available compiler companion family was matched to the exact two root-accepted peer inventories, including consistency of their shared cache identities. The actual source-header/findOLean inventory has {v['actual_loader_count']} modules: one fresh plus {v['accepted_prerequisite_pairs']} exact accepted prerequisite pairs. The old native/research library was neither rebuilt nor recensused. Path ordering, real header closure, native selected/resolved paths, every source/object-family hash, receipts and raw logs are retained.

All-owned native census measures {len(decl)} declarations: {pub} public, {private} private and {gen} further generated. The reader uses setExporting false and actual module ownership, so private/generated absence, if any, is a measured zero. Every owned declaration is passed to native collectAxioms; only propext, Classical.choice and Quot.sound occur. Own axiom declarations, unsafe/partial and implemented_by are rejected; comment-stripped source scanning rejects sorry/admit/sorryAx and forbidden forms. Whole-source compilation and every reader are zero diagnostics, and the compile log has exactly zero bytes. Audit readers run on stdin and emit no object. Fresh compiler artifacts were hashed immediately after compilation and rechecked after auditing. Development artifacts byte-identical to fresh: {dev_equal}; they were never a final fallback.

All {v['tracked_hash_count']} before/after hash locks agree and finalization rechecks them again. Toolchain/configuration, frozen prerequisite artifacts and source/cache families remained unchanged. The final .olean SHA256 is `{sha(obj)}`. `SOURCE_OBJECT_FREEZE.json` binds all new proof/compiler artifacts and full loader/pair/header/receipt manifests. `FINAL_FREEZE.json` binds immutable local source/evidence/reports/scripts/failure logs, with runtime/self exclusions stated explicitly. This is an AUTHOR claim pending independent review of this new producer. No root acceptance, canonical integration, percentage-completion estimate or original-theorem completion is claimed. All writes were inside resume-016; model gpt-6.1-sol, reasoning effort max.
'''
(R/'REPORT.md').write_text(report)
handoff=f'''The exact compact-parameter uniform local-time producer is complete and frozen. **Author PASS; independent root review remains separate.**

Import `UniformLocalTimeExtension`; use `LashofUniformLocalTime.exists_uniform_local_time_extension` at line29. Inputs are the original Ω/U/N₀, compact P without separation assumptions, original joint injective Ω-valued f on (P×I)×U, compact C⊆N₀, fixed s, and an ACTUAL jointly continuous supported slice extension B:P→(Ω≃ₜΩ) agreeing with f_s on all N₀. The theorem constructs the local R; it does not assume it or assert existence of B.

Output: ONE open V⊃s, compact S⊆Ω, open C⊆N⊆N₀ and R:P×V→(Ω≃ₜΩ), both joint continuities, both directions fixed off S, and exact original f agreement on all P×V×N. It additionally proves R(p,s)=B_p on WHOLE Ω. Optional law: whenever B_p₀=id and the original p₀ family fixes every point of N₀ for ALL times, R(p₀,t)=id on WHOLE Ω for ALL t∈V. No normalized vertex is silently substituted for this law.

Construction: literal Ω-valued B_p inverse normalization on N₀; genuine compact-open curry into original embeddings; actual near-inclusion section in Ω; compact univ:P × singleton{{s}} tube; actual total-G fibers; restoration B_p after A. S=Kbase∪(Ω inclusion)⁻¹(T). Ω is never treated as a normed E. C/P may be empty. Full semantic details and actual type conversions are in `MATHEMATICS.md`, exact native signature in `evidence/signature.log`.

This is the local-time input for the future cube induction from a supplied lower-dimensional slice extension. It does not duplicate basepath/interval-gluing work or prove full C/B/S2/Poincare. TimeCoverAssembly, TimeClamp, FiniteParameterPasting, ParametricNormalization and recentered015 are not imported.

Official4.35 fresh whole-source gate: zero diagnostics; measured all-owned {len(decl)} ({pub} public/{private} private/{gen} further generated), std3/safety PASS. Actual loader {v['actual_loader_count']}=1 fresh+{v['accepted_prerequisite_pairs']} exact root-accepted pairs; {v['tracked_hash_count']} unchanged locks. Final verification started only after BOTH exact prerequisite root receipts were present. Earlier development use and failed syntax/type attempts are retained honestly.

Source SHA256 `{sha(src)}`. Object SHA256 `{sha(obj)}`. Verified prefix `{R/'objects'}`. See `verification.json`, `SOURCE_FREEZE.json`, `SOURCE_OBJECT_FREEZE.json`, `FINAL_FREEZE.json`, `ALL_OWNED_DECLARATIONS.tsv` and `evidence/`. All previous sources/evidence remain frozen and unchanged.
'''
(R/'HANDOFF.md').write_text(handoff)
v.update(status='AUTHOR_PASS_PENDING_INDEPENDENT_ROOT_REVIEW',exact_requested_local_producer_proved=True,
    source_sha256=sha(src),object_sha256=sha(obj),source_body_frozen=True,gate_outputs_stopped=True,
    source_freeze_sha256=sha(R/'SOURCE_FREEZE.json'),source_object_freeze_sha256=sha(R/'SOURCE_OBJECT_FREEZE.json'),
    report_sha256=sha(R/'REPORT.md'),handoff_sha256=sha(R/'HANDOFF.md'),
    compact_P_no_separation_assumptions=True,actual_Omega_subtype_retained=True,
    actual_slice_extension_B_explicit_input=True,desired_local_R_not_assumed=True,
    common_actual_time_neighborhood=True,common_compact_support_in_Omega=True,common_original_source_neighborhood=True,
    both_joint_continuities=True,both_directions_fixed_outside_support=True,exact_whole_slice_R_equals_B=True,
    full_normalized_parameter_law=True,empty_compact_allowed=True,development_artifacts_byte_identical_fresh=dev_equal,
    development_failures_preserved=2,final_input_recheck_pass=True,
    independent_review_performed=False,root_acceptance_claimed=False,basepath_proved=False,full_cube_induction_proved=False,
    TheoremC_proved=False,original_poincare_complete=False,recorded_utc=now)
save(R/'verification.json',v)
progress=dict(status='complete',milestone='author_uniform_local_time_frozen_independent_review_pending',
    model='gpt-6.1-sol',model_reasoning_effort='max',write_scope='resume-016 only',
    source_sha256=sha(src),fresh_object_sha256=sha(obj),fresh_verified_object=str(obj),
    development_object=str(dev/obj.name),development_only=False,source_body_frozen=True,gate_outputs_stopped=True,
    fresh_whole_sources=1,all_owned=len(decl),actual_loader_count=len(loaded),unchanged_hash_locks=len(after),
    whole_source_diagnostics=0,exact_root_accepted_prerequisites=True,full_normalized_parameter_law=True,
    independent_review_performed=False,root_acceptance_claimed=False,canonical_integration_performed=False,
    original_poincare_complete=False,updated_utc=now)
for n in ['PROGRESS.json','progress.json']:save(R/n,progress)
exclude={'FINAL_FREEZE.json','finalization.log','events.jsonl','process.json','previous-process.json','stderr.log','stdout.log','exit.json','FINAL.txt'}
files={}
for p in sorted(R.rglob('*')):
    if not p.is_file():continue
    n=str(p.relative_to(R))
    if n in exclude:continue
    assert not p.is_symlink()
    files[n]=dict(sha256=sha(p),bytes=p.stat().st_size)
save(R/'FINAL_FREEZE.json',dict(status=v['status'],recorded_utc=now,source_bodies_stopped=True,gate_outputs_stopped=True,
    model='gpt-6.1-sol',model_reasoning_effort='max',write_scope='resume-016 only',author_only=True,
    root_acceptance_claimed=False,original_poincare_complete=False,artifact_count=len(files),artifacts=files,runtime_self_exclusions=sorted(exclude)))
assert all(sha(R/n)==d['sha256'] for n,d in files.items())
print('AUTHOR FINAL FREEZE',len(files),sha(R/'FINAL_FREEZE.json'),flush=True)
