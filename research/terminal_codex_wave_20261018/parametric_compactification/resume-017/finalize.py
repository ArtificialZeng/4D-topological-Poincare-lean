"""Freeze the author local regular-family consumer and fresh root prerequisite."""
from pathlib import Path
from datetime import datetime,timezone
import hashlib,json
R=Path(__file__).resolve().parent;ROOT=R.parents[3]
sha=lambda p:hashlib.sha256(Path(p).read_bytes()).hexdigest()
read=lambda p:json.loads(Path(p).read_text())
save=lambda p,d:p.write_text(json.dumps(d,indent=2,ensure_ascii=False)+'\n')
v=read(R/'evidence/native-verification.json');sf=read(R/'SOURCE_FREEZE.json')
assert v['status']=='AUTHOR_NATIVE_PASS_HANDOFF_PENDING' and v['exact_root_accepted_old_prerequisites']
before=read(R/'evidence/hashes-before.json');after=read(R/'evidence/hashes-after.json');assert before==after
print('Final input locks',len(after),flush=True)
assert all(sha(ROOT/n)==h for n,h in after.items())
now=datetime.now(timezone.utc).isoformat()
save(R/'evidence/final-input-recheck.json',dict(status='PASS',count=len(after),all_unchanged=True,recorded_utc=now))
loaded=read(R/'evidence/actual-loader.json');headers=read(R/'evidence/real-headers.json')
for n,d in sf['sources'].items():
    assert sha(ROOT/d['source'])==d['sha256']==v['source_hashes'][n]
    obj=R/'objects'/(n+'.olean')
    assert loaded[n]['selected_path']==str(obj) and loaded[n]['sha256']==sha(obj)
save(R/'evidence/actual-loader-provenance.json',{n:dict(**d,source=str(ROOT/headers[n]['source']),source_sha256=sha(ROOT/headers[n]['source'])) for n,d in loaded.items()})
fresh=read(R/'evidence/fresh-artifacts-immediate.json');assert all(sha(ROOT/n)==h for n,h in fresh.items())
dev=R/'development/objects-02';dev_art={}
for p in sorted(dev.iterdir()):
    q=R/'objects'/p.name
    dev_art[str(p.relative_to(R))]=dict(sha256=sha(p),bytes=p.stat().st_size,byte_identical_fresh=q.is_file() and sha(q)==sha(p))
dev_equal=all(d['byte_identical_fresh'] for d in dev_art.values()) and len(dev_art)==len(fresh)
decl=read(R/'evidence/compiled-declarations.json');assert len(decl)==v['all_owned_count']
assert all(set(d['axioms'])<={'propext','Classical.choice','Quot.sound'} for d in decl)
save(R/'SOURCE_OBJECT_FREEZE.json',dict(recorded_utc=now,sources=sf['sources'],fresh_compiler_artifacts=fresh,
    successful_development_artifacts=dev_art,development_artifacts_byte_identical_fresh=dev_equal,
    measured_all_owned=len(decl),owners=v['owner_counts'],public=v['public_count'],private=v['private_count'],generated_nonprivate=v['generated_nonprivate_count'],
    actual_loader=dict(path='evidence/actual-loader-provenance.json',sha256=sha(R/'evidence/actual-loader-provenance.json'),count=len(loaded)),
    prerequisite_pairs=dict(path='evidence/accepted-prerequisite-pairs.json',sha256=sha(R/'evidence/accepted-prerequisite-pairs.json'),count=v['accepted_prerequisite_pairs']),
    recursive_headers=dict(path='evidence/real-headers.json',sha256=sha(R/'evidence/real-headers.json'),count=len(headers)),
    prerequisite_receipts=dict(path='evidence/prerequisite-receipts.json',sha256=sha(R/'evidence/prerequisite-receipts.json')),
    root_fiber_explicitly_fresh=True,no_fresh_target_fallback=True,independent_review_of_this_batch_performed=False,root_acceptance_claimed=False))
steering=[]
for p in [R/'STEERING.md',R.parent/'STEERING.md']:
    if p.is_file():steering.append(dict(source=str(p),sha256=sha(p),text=p.read_text()))
save(R/'STEERING_READOFF.json',dict(recorded_utc=now,files=steering,
    interpretation='Latest direct task is resume-017 LOCAL original regular-family source-ambient factorization. No full B/time-gluing/good-position/free-handle-pushing/C/S2/Poincare claim; all previous bodies/evidence read-only.'))
pub=v['public_count'];private=v['private_count'];gen=v['generated_nonprivate_count']
module='LocalRegularAmbientFactorization';src=R/(module+'.lean');obj=R/'objects'/(module+'.olean')
root_source=ROOT/sf['sources']['RegularFamilyFibers']['source'];root_obj=R/'objects/RegularFamilyFibers.olean'
report=f'''**Author PASS for the exact local regular-family source-ambient factorization. Independent review and root acceptance remain separate.** The new consumer is `LocalRegularAmbientFactorization.lean`, 143 lines, SHA256 `{sha(src)}`. Its terminal is `LashofLocalRegularAmbient.exists_local_regular_ambient_factorization` at line33. The unchanged root-authored `RegularFamilyFibers.lean` is a separate explicit fresh prerequisite, 45 literal lines, SHA256 `{sha(root_source)}`. Neither source was modified after its recorded body freeze. `SIGNATURE.md` preceded the proof; `evidence/signature.log` records all three actual native theorem signatures.

The terminal takes the SAME original `g:LashofHandleContract.RegularFamily P U E`, original p₀ and original compact C⊆U. P is any Hausdorff topological space. E is the native finite-dimensional real normed vector space, with an explicit locally compact instance and finrank4. The RegularFamily input contains the actual joint continuous map and the genuine local-homeomorphism predicate of (p,x)↦(p,g(p,x)). There is no global injectivity premise on any original fiber. No source inverse, lift, image equality, source-homeomorphism family, ambient extension or desired output certificate is a premise.

The output constructs an actual P-open V containing p₀, a compact S⊆U, actual homeomorphisms R:V→(U≃ₜU) with BOTH joint evaluation maps continuous, R_p₀=refl on WHOLE U, BOTH directions fixed at every U point outside the SAME S, and one actual E-open N with original C⊆N⊆U. For all p:V and x:N the exact equation is g(p₀,R_p(x))=g(p,x), with literal original U inclusions. The source neighborhood is common to all p∈V. Empty C is permitted; no nonempty compact assumption is added. This is the requested source-ambient map on original U, not an ambient extension of the noninjective immersion itself.

Root's fresh fiber prerequisite first proves openness of a fiber by the exact p-slice of the total image of univ×S; it never assumes {{p}} is open. Then it obtains actual fiber continuity/openness/local injectivity from total local homeomorphism and uses the native local-open-embedding criterion. No parameter separation assumption is required by that generic helper. Applying it to original g.regular supplies the base local-homeomorphism hypothesis of the accepted nearby regular factorization. Joint continuity alone is never treated as regularity.

Pull original C back to compact Cs⊆U through the actual inducing inclusion and its explicit C⊆range proof. The root-accepted nearby producer constructs V₀/L/h on the SAME g, with original branch equation and entire base normalization, and a genuine total open embedding (p,x)↦(p,h(p,x)). Its actual compact diagonal J construction works without global injection of g_p₀. Flatten L⊆U to an actual E-open Lphys=val''L via native open inclusion and `homeomorphImage`, retaining the exact physical inverse identity. F(p,y)=val(h(p,e⁻¹y)) is jointly continuous. Its fiber injection is DERIVED from the total embedding of h, never from g. No h(L)⊆L assumption is used.

Native compact-open curry of F lands continuously in the ORIGINAL `OriginalEmbeddings Lphys ⊥` subtype by this derived injection. The p₀ embedding is literal inclusion. The accepted actual `exists_local_ambient_extension_in_open` is applied with ambient U, source Lphys⊆U, original compact C, D empty and V bottom. Its actual near-inclusion open Q, parameter-preserving total homeomorphism G on Q×U, common support T with compact U-preimage, and physical common N are producer outputs, not supplied certificates. This section allows h(L) to leave Lphys. Pull Q back through the actual embedding family and flatten the resulting V₀-open set to an actual P-open V.

The actual b:V→Q is continuous and preserves original parameters. `ParameterHomeomorph.fiber G hGfst (b p)` defines R on WHOLE original U. Both joint continuities are continuous pullbacks of the two actual fiber evaluation theorems. Base identity follows from the section's actual inclusion fiber. S is exactly U inclusion's preimage of T, compact by the section output. Both support directions are literal section equations. On common N, section agreement proves the actual U equality R_p(x)=h(c(p),e⁻¹x). The branch factorization and physical inverse identity yield exactly g(p₀,R_p(x))=g(p,x). `MATHEMATICS.md` details the original-data/subtype accounting and why no global source/image certificate is hidden.

This supplies a LOCAL input for B handle localization near one arbitrary parameter. V and the source neighborhood can shrink. It DOES NOT prove global regular-homotopy extension or Theorem B by finite-time gluing, construct good position/free-handle pushing, perform the concurrent full C construction, establish S2/smoothing, or complete the original Poincare formalization. Source-neighborhood shrinkage remains an obstacle to that global inference. The unproved TheoremBInput/TheoremCInput definitions in the accepted contract are not used as premises. The actual proof dependency closure excludes UniformLocalTimeExtension, TimeCoverAssembly, TimeClamp, FiniteParameterPasting, ParametricNormalization and recentered015.

All complete direct input sources/signatures were read before construction. The exact nearby-factorization root receipt binds its two source hashes and independent verification; the latter explicitly binds both freshly compiled target objects. This historical receipt does not directly hash-bind its final-freeze digest. That distinction is recorded, and its freeze inventory, source/native companion bank and shared native physical identities were checked. The accepted ambient-restriction/recenter and TimeCover/ParameterFibers packs directly bind their final freezes. Their actual consumed source/object/compiler-family pairs and overlap were checked, without relabeling old caches as new proofs. The AM pack happens to include recentered015 and the TF pack includes time-cover sources, but those modules are not imported by this result. The actual LashofHandleContract source/object is reused through the exact accepted ambient closure; only its actual RegularFamily data/proved operations are used.

Authorship is explicit: root authored RegularFamilyFibers; this worker authored the new consumer. This worker also authored the older NearbyRegularImmersion, OpenSubsetIdentityExtension and RecenteredLocalAmbientExtension sources, which have separate independent root-accepted receipts. This author gate is not a nonauthor review of those proofs or of this new batch. Root's fiber helper was not silently labeled already peer accepted: it is one of the TWO fresh whole mathematical sources audited here.

Development attempt1 freshly compiled the root fiber source but the consumer stopped on an implicit tuple-inference error in the total-embedding injection step. The complete source snapshot, raw error log and successful prerequisite objects from that attempt are retained; no failed consumer object was loaded. The source was corrected by an explicit tuple-equality type. Attempt2 compiled BOTH complete sources with zero diagnostics, after which both bodies were frozen. Final verification used a separate initially EMPTY output prefix with neither author nor development target fallback. The two accepted peer environments and exact nearby independent object prefix supply only old read-only prerequisites. No prerequisite proof source was rebuilt.

Official Lean4.35.0 commit eb6cafb7290e8bd5f2937522d8d804f58f02bafc freshly compiled BOTH whole sources, each with an exactly zero-byte compile log. The actual recursive source-header/native findOLean closure has {v['actual_loader_count']} modules: two fresh plus {v['accepted_prerequisite_pairs']} exact root-accepted reused pairs. Native selected/resolved paths agree with the accepted physical identities. All source/object companion families, toolchain, configurations, receipt controls and reader inputs are locked before/after; all {v['tracked_hash_count']} locks agree and finalization rechecked them. Old libraries were neither rebuilt nor recensused; no broad/default Lake build was run.

Actual all-owned native census measures {len(decl)} declarations, owners {v['owner_counts']}: {pub} public, {private} private and {gen} further generated. The reader uses setExporting false and actual module ownership, so any private/generated zero is measured rather than presumed. Native collectAxioms checked EVERY such declaration. Only propext/Classical.choice/Quot.sound occur. Own axioms, unsafe/partial and implemented_by are rejected; comment-stripped source scanning rejects sorry/admit/sorryAx and forbidden forms. Audit/signature readers run on stdin and emit no object. All readers completed with zero diagnostics; informational loader/census/signature output is preserved verbatim. Fresh artifacts were hashed immediately after compilation and rechecked after auditing. Successful development artifacts byte-identical to fresh: {dev_equal}; they are not a final fallback.

The fresh consumer .olean SHA256 is `{sha(obj)}`; fresh root-fiber .olean SHA256 is `{sha(root_obj)}`. `SOURCE_OBJECT_FREEZE.json` records the complete new source/compiler artifacts and the actual loader, headers, receipts and reused-pair manifest digests. `FINAL_FREEZE.json` binds immutable local sources, proof/audit scripts, reports, logs and preserved failed attempts with explicit runtime/self exclusions. All writes were restricted to resume-017. Model gpt-6.1-sol, reasoning effort max. This is an AUTHOR PASS pending independent review/root acceptance; no canonical promotion or original-theorem completion is claimed.
'''
(R/'REPORT.md').write_text(report)
handoff=f'''**Author PASS, bodies and native evidence frozen; independent review/root acceptance are separate.**

Import `LocalRegularAmbientFactorization`; terminal `LashofLocalRegularAmbient.exists_local_regular_ambient_factorization` at line33. Original inputs: Hausdorff P; native finite-dimensional real normed locally compact E with finrank4; actual U open; original regular family g on P×U; original p₀; compact original C⊆U. No original fiber is assumed globally injective, and no lift/source homeomorphism/ambient extension is supplied.

Constructed output: actual P-open V⊃p₀, compact S:Set U, R:V→(U≃ₜU) with both joint continuities, R_p₀=id on WHOLE U, both R/R⁻¹ fixed outside S, and ONE E-open original C⊆N⊆U such that g(p₀,R_p(x))=g(p,x) for every p:V,x:N, retaining original g and literal source inclusions. Empty C is allowed. `evidence/signature.log` is the exact elaborated output.

Root's unchanged 45-line RegularFamilyFibers is an explicit fresh prerequisite, not an assumed accepted theorem. Its `IsLocalHomeomorph.fiber_of_prod` supplies the base local homeomorphism from original total regularity. Accepted nearby factorization gives an ACTUAL joint branch with total open embedding, which supplies injection; flatten L using homeomorphImage, curry into original embeddings, apply accepted local section INSIDE original U, pull back parameter-open Q, flatten to P-open V and take actual G fibers. S=val⁻¹T. The section is never asked to keep h(L) in L. Its physical agreement and original branch equation give the target.

Final official4.35 gate: fresh2 whole sources, zero diagnostics, measured all-owned {len(decl)} with owners {v['owner_counts']}, std3/safety PASS; actual loader {v['actual_loader_count']}=2 fresh+{v['accepted_prerequisite_pairs']} accepted reused pairs; {v['tracked_hash_count']} unchanged locks. No old library rebuild/recensus, author/development fresh-target fallback, source edits or canonical integration. One development tuple-inference failure is preserved honestly. Authorship: root fiber helper + this worker consumer; accepted old Nearby/identity-extension/recentered authorship disclosed.

This is LOCAL source ambient factorization for B handle localization. Shrinking source neighborhoods prevents claiming global regular-homotopy extension/B by finite-time gluing. It supplies no good position/free-handle pushing, full C/S2 or Poincare completion.

Consumer source SHA `{sha(src)}`; root fiber source SHA `{sha(root_source)}`. Fresh verified prefix `{R/'objects'}`. See REPORT.md, MATHEMATICS.md, verification.json, SOURCE_FREEZE.json, SOURCE_OBJECT_FREEZE.json, FINAL_FREEZE.json and evidence/. Root owns acceptance/direction; all prior bodies/evidence remain frozen.
'''
(R/'HANDOFF.md').write_text(handoff)
v.update(status='AUTHOR_PASS_PENDING_INDEPENDENT_ROOT_REVIEW',exact_requested_local_producer_proved=True,
    source_hashes={n:d['sha256'] for n,d in sf['sources'].items()},object_hashes={n:sha(R/'objects'/(n+'.olean')) for n in sf['sources']},
    source_bodies_frozen=True,gate_outputs_stopped=True,source_freeze_sha256=sha(R/'SOURCE_FREEZE.json'),
    source_object_freeze_sha256=sha(R/'SOURCE_OBJECT_FREEZE.json'),report_sha256=sha(R/'REPORT.md'),handoff_sha256=sha(R/'HANDOFF.md'),
    original_g_U_C_retained=True,global_original_fiber_injectivity_assumed=False,
    supplied_source_inverse_lift_homeomorphism_or_desired_output=False,branch_injection_derived_from_total_embedding=True,
    branch_maps_source_into_itself_assumed=False,common_actual_parameter_open=True,common_compact_support_in_original_U=True,
    common_original_physical_source_neighborhood=True,both_joint_continuities=True,both_directions_fixed_outside_support=True,
    exact_whole_U_base_identity=True,exact_original_factorization_equation=True,empty_compact_allowed=True,
    development_artifacts_byte_identical_fresh=dev_equal,development_failures_preserved=1,final_input_recheck_pass=True,
    independent_review_performed=False,root_acceptance_claimed=False,global_regular_homotopy_extension_proved=False,
    good_position_or_free_handle_pushing_proved=False,TheoremB_proved=False,TheoremC_proved=False,original_poincare_complete=False,recorded_utc=now)
save(R/'verification.json',v)
progress=dict(status='complete',milestone='author_local_regular_ambient_factorization_frozen_independent_review_pending',
    model='gpt-6.1-sol',model_reasoning_effort='max',write_scope='resume-017 only',source_hashes=v['source_hashes'],
    fresh_object_hashes=v['object_hashes'],fresh_verified_prefix=str(R/'objects'),development_only=False,
    source_bodies_frozen=True,gate_outputs_stopped=True,fresh_whole_sources=2,all_owned=len(decl),owner_counts=v['owner_counts'],
    actual_loader_count=len(loaded),unchanged_hash_locks=len(after),whole_source_diagnostics=0,exact_root_accepted_old_prerequisites=True,
    root_fiber_explicit_fresh_not_prior_peer_accepted=True,global_original_fiber_injectivity_assumed=False,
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
    model='gpt-6.1-sol',model_reasoning_effort='max',write_scope='resume-017 only',author_only=True,
    root_acceptance_claimed=False,original_poincare_complete=False,artifact_count=len(files),artifacts=files,runtime_self_exclusions=sorted(exclude)))
assert all(sha(R/n)==d['sha256'] for n,d in files.items())
print('AUTHOR FINAL FREEZE',len(files),sha(R/'FINAL_FREEZE.json'),flush=True)
