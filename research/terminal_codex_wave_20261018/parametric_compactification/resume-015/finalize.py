"""Freeze only the completed new recentered consumer and its author evidence."""
from pathlib import Path
from datetime import datetime, timezone
import hashlib,json
R=Path(__file__).resolve().parent;ROOT=R.parents[3]
sha=lambda p:hashlib.sha256(Path(p).read_bytes()).hexdigest()
read=lambda p:json.loads(p.read_text())
save=lambda p,v:p.write_text(json.dumps(v,indent=2,ensure_ascii=False)+'\n')
v=read(R/'evidence/native-verification.json');sf=read(R/'SOURCE_FREEZE.json')
assert v['status']=='AUTHOR_NATIVE_PASS_HANDOFF_PENDING' and v['prerequisites_exact_root_accepted']
before=read(R/'evidence/hashes-before.json');after=read(R/'evidence/hashes-after.json');assert before==after
print('Final input recheck',len(after),flush=True)
assert all(sha(ROOT/n)==h for n,h in after.items())
now=datetime.now(timezone.utc).isoformat()
save(R/'evidence/final-input-check.json',dict(status='PASS',tracked_hash_count=len(after),unchanged=True,recorded_utc=now))
loaded=read(R/'evidence/actual-loader.json');headers=read(R/'evidence/real-headers.json')
save(R/'evidence/actual-loader-provenance.json',{m:dict(**d,source=str(ROOT/headers[m]['source']),source_sha256=sha(ROOT/headers[m]['source'])) for m,d in loaded.items()})
fresh=read(R/'evidence/fresh-artifacts-immediate.json')
for files in fresh.values():
    for p,h in files.items():assert sha(ROOT/p)==h
src=R/'RecenteredLocalAmbientExtension.lean';obj=R/'objects/RecenteredLocalAmbientExtension.olean'
assert sha(src)==sf['sources'][src.stem]['sha256']==v['source_sha256']
assert sha(obj)==loaded[src.stem]['sha256'] and str(obj)==loaded[src.stem]['selected_path']
dev=R/'development/objects-02';dev_art={}
for p in sorted(dev.iterdir()):
    q=R/'objects'/p.name
    dev_art[str(p.relative_to(R))]=dict(sha256=sha(p),bytes=p.stat().st_size,byte_identical_fresh=q.is_file() and sha(p)==sha(q))
assert not list((R/'development/objects-01').iterdir())
dev_equal=all(d['byte_identical_fresh'] for d in dev_art.values()) and len(dev_art)==len(fresh[src.stem])
decl=read(R/'evidence/compiled-declarations.json')
assert len(decl)==v['all_owned_count'] and all(set(d['axioms'])<={'propext','Classical.choice','Quot.sound'} for d in decl)
save(R/'SOURCE_OBJECT_FREEZE.json',dict(recorded_utc=now,sources=sf['sources'],
    fresh_compiler_artifacts=fresh,successful_development_artifacts=dev_art,
    development_artifacts_byte_identical_fresh=dev_equal,all_owned_count=len(decl),
    whole_loader_manifest=dict(path='evidence/actual-loader-provenance.json',sha256=sha(R/'evidence/actual-loader-provenance.json'),modules=len(loaded)),
    prerequisite_pair_manifest=dict(path='evidence/accepted-prerequisite-pairs.json',sha256=sha(R/'evidence/accepted-prerequisite-pairs.json'),modules=v['accepted_prerequisite_pairs']),
    recursive_header_manifest=dict(path='evidence/real-headers.json',sha256=sha(R/'evidence/real-headers.json'),modules=len(headers)),
    exact_accepted_prerequisite_receipts=True,no_new_target_fallback=True,author_claim_only=True))
steering=[]
for p in [R/'STEERING.md',R.parent/'STEERING.md']:
    if p.is_file():steering.append(dict(source=str(p),sha256=sha(p),text=p.read_text()))
save(R/'STEERING_READOFF.json',dict(recorded_utc=now,files=steering,
    interpretation='Latest direct user task is resume-015 recentering only. Frozen earlier sources, author/peer/canonical sources and evidence are unchanged. Root independent review/integration remains separate.'))
math=(R/'MATHEMATICS.md').read_text()
math=math.replace('Development compile2 passed on official4.35.0 with no diagnostics. The final accepted-prerequisite gate has not yet run; this file is a construction explanation, not a final verification claim.',
    'Development compile2 and the final empty-prefix complete-source gate passed on official4.35.0 with no diagnostics. Exact prerequisite root receipts were present before the final gate. This is an author construction explanation; independent review of this new consumer remains separate.')
(R/'MATHEMATICS.md').write_text(math)
pub=v['public_count'];private=v['private_count'];gen=v['generated_nonprivate_count']
report=f'''**Author PASS for the exact bounded recentered local ambient extension. Independent root review and integration remain separate.** The complete new proof is `RecenteredLocalAmbientExtension.lean`, 161 lines, SHA256 `{sha(src)}`. Its only direct proof import is `LocalAmbientExtension`. No earlier source, toolchain, dependency configuration, accepted object, or evidence was edited. All writes are inside resume-015. Model: gpt-6.1-sol, reasoning effort max.

The actual terminal is `EdwardsKirbyLocalAmbientExtension.exists_recentered_local_ambient_extension`. The original inputs are arbitrary topological P, a native normed real finite-dimensional E with finrank4 and its locally compact instance, fixed U : Opens E, an actual continuous f:P×U→E, actual injectivity of each fₚ, original compact C⊆U, and p₀:P. The four-dimensional hypothesis is explicit because the consumed near-inclusion producer is four-dimensional. No range equality, embedding certificate, homeomorphism, source inverse, ambient extension of fₚ₀, or wanted local-extension certificate is a caller premise. C and U may be empty.

The output is an actual open P₀⊃p₀, an actual compact K⊆range(fₚ₀), and an actual total homeomorphism H:(P₀×E)≃ₜ(P₀×E). Both H and H⁻¹ preserve the original parameter; their continuous second components are the genuine joint forward and inverse family maps. The p₀ fiber is identity on every point of E. Both directions fix every point outside the SAME K. One actual open N⊃C, contained in the SAME original U, satisfies H(p,f(p₀,x)).2=f(p,x) for every p∈P₀ and x∈N. N and K do not vary with p.

The proof derives fₚ₀'s actual open image from the genuine total Euclidean parametric IoD theorem. For every open S in U, fₚ₀(S) is the continuous fiber inverse image of the actual open total image of P×S; first-coordinate equality proves that identity without any separation assumption on P. The homeomorphism e:U≃ₜW is then the actual homeomorphism onto W=range(fₚ₀). The compact Cs=val⁻¹(C) and its compact image C₀ are constructed. Joint continuity of g(p,y)=f(p,e⁻¹y) and locally compact W give genuine continuous curry into the original compact-open `OriginalEmbeddings W ⊥` subtype. Injectivity is proved from the original hinj. The base is literal inclusion by e(e⁻¹y)=y. Thus the actual near-inclusion theorem applies with D=∅ and V=⊥. Its open parameter neighborhood is pulled back by this genuine continuous map. H and its inverse are defined by the actual G/G⁻¹ second components and their two inverse laws are proved. The original common N is the open subtype image of fₚ₀⁻¹(M), and exact agreement follows from e⁻¹(e x)=x. `MATHEMATICS.md` records the full construction and conversions.

If the family lands in an original ambient open Ω, the stronger returned K⊆range(fₚ₀) gives K⊆Ω directly. In fact only the base image containment is needed. This source does not restrict a homeomorphism to Ω or duplicate the other worker's identity/support restriction theorem. No global ambient extension of the base embedding is inferred. The conclusion is local near p₀, not a family on an entire parameter interval, finite interval gluing, the full published induction, Lashof C/B, S2, smoothing or Poincare.

Root's two frozen source bodies `FiniteSourceChange` and `LocalAmbientExtension` and their SOURCE_FREEZE were read completely before design. Development used their labeled development objects while the independent prerequisite review was pending. The only failed development compile had two product-projection universe/type inference errors in the pulled-back inverse laws; explicit Q×E projection types resolved them. The failed source snapshot/log and empty output remain in development/compile-01*. Development compile2 was zero diagnostics and its exact body was frozen. The final gate was not started until root accepted the exact independent fresh3 source/object family for those two sources plus this worker's earlier `OpenSubsetIdentityExtension`. Exact finite2, image5 and SourceReparam156 prerequisite acceptance receipts were also checked. `evidence/prerequisite-receipts.json` records every receipt hash. This worker authored the earlier identity extension, but does not present this author consumer as its peer review; the independent fresh3/root acceptance is the reused provenance.

The final gate freshly compiled the one complete new source on official Lean4.35.0, commit eb6cafb7290e8bd5f2937522d8d804f58f02bafc, into an initially empty own objects prefix with explicit -o. No development or author target fallback is present. Every old selected source and physical object/companion family is locked to the exact root-accepted peer closure. The actual header/findOLean inventory has {v['actual_loader_count']} modules: 1 fresh and {v['accepted_prerequisite_pairs']} reused accepted prerequisite pairs. The old mathematical sources and native library were neither rebuilt nor recensused. Every real recursive source header matches the actual native loader set, and all selected paths and source/object hashes are recorded.

Native all-owned census measures {len(decl)} declarations: {pub} public, {private} private, {gen} further generated/internal. All are queried with setExporting false and native collectAxioms; the only axioms are propext, Classical.choice and Quot.sound. Every owned axiom/unsafe/partial/implemented_by declaration is rejected. The comment-stripped source scan also rejects sorry/admit/sorryAx and forbidden declaration forms. Whole-source compilation and all stdin readers have zero diagnostics; the compiler log is exactly empty. Readers emit no audit object. All fresh compiler artifacts were hashed immediately after compilation and checked unchanged after the audit. Successful development artifacts byte-identical to fresh: {dev_equal}. Development output was never a final fallback.

The {v['tracked_hash_count']} before/after locks match exactly and finalization rechecks them again. Raw logs, commands, environment, prerequisite receipts, complete loader/header/source-object provenance, all-owned declaration inventory, development snapshots, and both failed/successful attempts are retained. Final object SHA256 is `{sha(obj)}`. `SOURCE_OBJECT_FREEZE.json` binds every fresh compiler artifact and provenance manifest; `FINAL_FREEZE.json` inventories immutable local artifacts. Runtime process logs are explicitly excluded. This is an author claim pending independent review of this new theorem, with no root acceptance or canonical integration claimed. The original topological4D Poincare formalization remains incomplete.
'''
(R/'REPORT.md').write_text(report)
handoff=f'''The exact recentered local ambient-extension producer is complete and frozen. **Author PASS; independent root review is separate.**

Import `RecenteredLocalAmbientExtension` and use `EdwardsKirbyLocalAmbientExtension.exists_recentered_local_ambient_extension` (line30). It takes only original f:C(P×U,E), fiberwise injectivity, original compact C⊆U, p₀:P, and the explicit native four-dimensional Euclidean hypotheses. It constructs the base image open set/homeomorphism by genuine IoD, the recentered compact-open embedding family, and the actual parameter-neighborhood pullback. No ambient extension of fₚ₀ or desired map certificate is input.

The output is K compact with K⊆range(fₚ₀), P₀ open containing p₀, H:(P₀×E)≃ₜ(P₀×E) preserving parameter in BOTH directions, identity on the p₀ fiber, both directions identity off K, and one open original source N⊃C with N⊆U and H(p,f(p₀,x)).2=f(p,x) throughout P₀×N. H and H.symm give both actual joint continuities. Empty C is allowed. If range(fₚ₀)⊆Ω, the returned range containment immediately gives K⊆Ω; restricting H to Ω is the independently assigned adapter, not duplicated here.

The next consumer is geometry_replacement's finite two-piece/interval gluing and the published induction. This supplies its local base step around an arbitrary family member, not the full path or Lashof C/B/S2/Poincare.

Official4.35.0 fresh whole-source compile: zero diagnostics. Measured all-owned {len(decl)} ({pub} public/{private} private/{gen} further generated), all std3 and safe. Loader {v['actual_loader_count']}=1 fresh+{v['accepted_prerequisite_pairs']} exact accepted prerequisite pairs; {v['tracked_hash_count']} unchanged locks. Exact root-accepted fresh3 prerequisites were required before this final gate. Earlier development use is explicitly labeled; no development target fallback entered final verification.

Source SHA256 `{sha(src)}`. Object SHA256 `{sha(obj)}`. Verified object prefix `{R/'objects'}`. Evidence: `verification.json`, `SOURCE_FREEZE.json`, `SOURCE_OBJECT_FREEZE.json`, `FINAL_FREEZE.json`, `ALL_OWNED_DECLARATIONS.tsv` and `evidence/`. Semantic conversions are in `MATHEMATICS.md`. All old sources/evidence remain unchanged.
'''
(R/'HANDOFF.md').write_text(handoff)
v.update(status='AUTHOR_PASS_PENDING_INDEPENDENT_ROOT_REVIEW',exact_requested_bounded_statement_proved=True,
    body_frozen=True,gate_outputs_stopped=True,source_sha256=sha(src),object_sha256=sha(obj),
    source_freeze_sha256=sha(R/'SOURCE_FREEZE.json'),source_object_freeze_sha256=sha(R/'SOURCE_OBJECT_FREEZE.json'),
    report_sha256=sha(R/'REPORT.md'),handoff_sha256=sha(R/'HANDOFF.md'),
    actual_original_hypotheses_only=True,base_global_ambient_extension_assumed=False,
    actual_base_image_open_homeomorphism_constructed=True,compact_open_curry_actual_parameter_pullback=True,
    joint_forward_inverse_via_actual_total_homeomorphism=True,common_support_in_actual_base_image=True,
    common_original_source_neighborhood=True,empty_compact_allowed=True,development_artifacts_byte_equal_fresh=dev_equal,
    development_compile_failures_preserved=1,final_hash_recheck_pass=True,root_acceptance_claimed=False,
    independent_review_performed=False,LashofC_proved=False,full_parameter_path_proved=False,
    original_poincare_complete=False,recorded_utc=now)
save(R/'verification.json',v)
progress=dict(status='complete',milestone='author_recentered_producer_frozen_independent_review_pending',
    model='gpt-6.1-sol',model_reasoning_effort='max',write_scope='resume-015 only',
    source_sha256=sha(src),fresh_object_sha256=sha(obj),body_frozen=True,gate_outputs_stopped=True,
    fresh_verified_object=str(obj),development_object=str(dev/obj.name),development_only=False,
    fresh_sources=1,all_owned=len(decl),actual_loader_count=len(loaded),unchanged_hash_locks=len(after),
    whole_source_diagnostics=0,prerequisites_exact_root_accepted=True,root_acceptance_claimed=False,
    independent_review_performed=False,canonical_integration_performed=False,original_poincare_complete=False,updated_utc=now)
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
    model='gpt-6.1-sol',model_reasoning_effort='max',write_scope='resume-015 only',author_only=True,
    root_acceptance_claimed=False,original_poincare_complete=False,artifact_count=len(files),artifacts=files,runtime_self_exclusions=sorted(exclude)))
assert all(sha(R/n)==d['sha256'] for n,d in files.items())
print('AUTHOR FINAL FREEZE',len(files),sha(R/'FINAL_FREEZE.json'),flush=True)
