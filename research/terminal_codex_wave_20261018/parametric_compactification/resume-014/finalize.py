"""Freeze the completed resume-014 author producer; root review is separate."""
from pathlib import Path
from datetime import datetime, timezone
import hashlib, json
R = Path(__file__).resolve().parent; ROOT = R.parents[3]
sha = lambda p: hashlib.sha256(Path(p).read_bytes()).hexdigest()
save = lambda p, v: p.write_text(json.dumps(v, indent=2, ensure_ascii=False) + '\n')
now = datetime.now(timezone.utc).isoformat()
v = json.loads((R / 'evidence/native-verification.json').read_text())
f = json.loads((R / 'SOURCE_FREEZE.json').read_text())
assert v['status'] == 'AUTHOR_NATIVE_PASS_PENDING_FINAL_HANDOFF_AND_INDEPENDENT_REVIEW'
before = json.loads((R / 'evidence/hashes-before.json').read_text())
after = json.loads((R / 'evidence/hashes-after.json').read_text())
assert before == after
print('Final read-only input lock recheck', len(after), flush=True)
assert all(sha(ROOT / n) == h for n, h in after.items())
save(R / 'evidence/final-input-lock-check.json', dict(status='PASS', recorded_utc=now, hash_count=len(after), all_unchanged=True))
decl = json.loads((R / 'evidence/compiled-declarations.json').read_text())
assert len(decl) == v['all_compiled_declaration_count']
assert all(set(d['axioms']) <= {'propext', 'Classical.choice', 'Quot.sound'} for d in decl)
loaded = json.loads((R / 'evidence/actual-loader.json').read_text())
headers = json.loads((R / 'evidence/real-headers.json').read_text())
full = {n: dict(**d, source=str(ROOT / headers[n]['source']), source_sha256=sha(ROOT / headers[n]['source'])) for n, d in loaded.items()}
save(R / 'evidence/actual-loader-provenance.json', full)
objects = {}
for n, d in f['sources'].items():
    p = Path(d['source']); obj = R / 'objects' / (n + '.olean')
    assert sha(p) == d['sha256'] and obj.is_file() and not obj.is_symlink()
    assert str(obj) == loaded[n]['selected_path'] and sha(obj) == loaded[n]['sha256']
    artifacts = {str(q.relative_to(R)): dict(sha256=sha(q), bytes=q.stat().st_size) for q in sorted((R / 'objects').iterdir()) if q.is_file()}
    development = {}
    for q in sorted((R / 'development/objects-02').iterdir()):
        assert q.is_file() and not q.is_symlink()
        fresh = R / 'objects' / q.name
        assert fresh.is_file() and sha(fresh) == sha(q)
        development[str(q.relative_to(R))] = dict(sha256=sha(q), bytes=q.stat().st_size, byte_equal_fresh_artifact=str(fresh.relative_to(R)))
    assert len(development) == len(artifacts)
    assert not list((R / 'development/objects-01').iterdir())
    assert not list((R / 'attempts/setup-001/objects').iterdir())
    objects[n] = dict(**d, object=str(obj), object_sha256=sha(obj), fresh_regular_output=True,
        artifacts=artifacts, successful_development_artifacts=development,
        development_object_bytes_equal_fresh=True, all_owned_declarations=v['compiled_counts'][n])
artifact_check = json.loads((R / 'evidence/accepted-native-artifact-check.json').read_text())
assert artifact_check['all_loaded_compiler_artifacts_match_accepted_receipt']
assert artifact_check['unreceipted_artifacts_are_only_lake_trace_metadata']
save(R / 'SOURCE_OBJECT_FREEZE.json', dict(recorded_utc=now, sources=objects,
    all_owned_count=len(decl), public_count=v['public_count'], private_count=v['private_count'],
    generated_nonprivate_count=sum(d['internal'] and not d['private'] for d in decl),
    whole_loader_manifest=dict(path='evidence/actual-loader-provenance.json',sha256=sha(R / 'evidence/actual-loader-provenance.json'), modules=len(loaded)),
    recursive_header_manifest=dict(path='evidence/real-headers.json',sha256=sha(R / 'evidence/real-headers.json'),modules=len(headers)),
    native_cache_manifest=dict(path='evidence/cache-reuse.json',sha256=sha(R / 'evidence/cache-reuse.json'),modules=v['reused_native_count']),
    native_artifact_receipt_check=dict(path='evidence/accepted-native-artifact-check.json',sha256=sha(R / 'evidence/accepted-native-artifact-check.json')),
    no_development_or_other_research_target_fallback=True, author_only=True, independent_review_performed=False))
context = []
for n in ['edwards_kirby_finite_deformation/FiniteCompactDeformation.lean',
          'source_reparametrization_from_image/SourceReparametrization.lean',
          'compact_isotopy_image/CompactIsotopyImage.lean']:
    p = ROOT / 'research/parallel_codex' / n
    context.append(dict(source=str(p), sha256=sha(p), imported_by_this_proof=False,
        purpose='Read-only concrete consumer context; not independently accepted or compiled by this author gate.'))
save(R / 'consumer-context.json', dict(recorded_utc=now, sources=context,
    actual_consumers=['EdwardsKirbyFiniteDeformation.exists_finite_compact_deformation',
        'CompactIsotopySource.exists_euclidean_source_homeomorph_family',
        'CompactIsotopySource.exists_inverse_agreement_neighborhood'],
    root_integration_remains_separate=True))
steering = []
for p in [R / 'STEERING.md', R.parent / 'STEERING.md']:
    if p.is_file(): steering.append(dict(source=str(p), sha256=sha(p), text=p.read_text()))
save(R / 'STEERING_READOFF.json', dict(recorded_utc=now, files=steering,
    interpretation='Only resume-014 writes. Source remains frozen. Root consumer object path exposed in progress; root independent acceptance and integration are separate.'))
save(R / 'semantic-check.json', dict(status='AUTHOR_CONSTRUCTION_COMPLETE_PENDING_INDEPENDENT_REVIEW',
    exact_target_proved=True, source='OpenSubsetIdentityExtension.lean',
    actual_assumptions=['TopologicalSpace X', 'TopologicalSpace P', 'U : Opens X', 'K : Set X',
        'IsClosed K', 'K subset U', 'R : P -> (U homeomorphic U)',
        'joint forward continuity into U', 'joint inverse continuity into U', 'R p fixes every U-point outside K'],
    construction='Literal R p on U, identity off U; inverse uses literal R p inverse on U, identity off U.',
    continuity_proof='Open-cover pasting on snd preimage U and snd preimage complement K, proved to cover all P times X.',
    inverse_fixation_derived=True, both_inverse_laws_proved=True, whole_U_forward_agreement=True,
    whole_U_inverse_agreement=True, both_directions_fixed_off_K=True, identity_parameter_as_homeomorphism_equality=True,
    no_separation_assumptions=True, no_compactness_assumptions=True, no_nonempty_assumptions=True,
    desired_ambient_extension_not_assumed=True, flow_not_assumed=True, boundary_certificate_not_assumed=True,
    author_self_check_not_independent_review=True, original_poincare_complete=False))
pub = v['public_count']; private = v['private_count']; generated = sum(d['internal'] and not d['private'] for d in decl)
source_sha = f['sources']['OpenSubsetIdentityExtension']['sha256']
object_sha = objects['OpenSubsetIdentityExtension']['object_sha256']
report = f'''**Author producer complete; independent root review pending.** The actual open-subset identity-extension theorem is proved in the 199-line `OpenSubsetIdentityExtension.lean`. Its only proof imports are `Mathlib.Topology.Homeomorph.Defs` and `Mathlib.Topology.Sets.Opens`. No research proof, canonical Poincare module, new reference source, flow, extension certificate, or desired ambient map is imported or assumed.

The public constructor is `OpenSubsetHomeomorph.identityExtension` at line93; the bundled terminal is `OpenSubsetHomeomorph.exists_identityExtension` at line178. For arbitrary topological spaces X and P, U : Opens X, K : Set X, IsClosed K, K⊆U, and an actual R : P→(U≃ₜU), the inputs are the two genuine continuous joint maps on P×U and literal fixation of R p at every U-point outside K. There is no Hausdorff, local compactness, compactness, nonempty, or dimension hypothesis. In particular K is merely closed, and P need not be compact.

The output is an actual S : P→(X≃ₜX) with both joint maps continuous on P×X. For every x∈U, the exact equalities are S p x=(R p ⟨x,hx⟩).val and (S p).symm x=((R p).symm ⟨x,hx⟩).val. Both directions fix every x∉K, including all points outside U. Whenever R p=Homeomorph.refl U, the output satisfies S p=Homeomorph.refl X as equality of homeomorphisms. These are whole-U agreements, not statements only on K or on a smaller neighborhood.

The actual map `extendMap` at line24 is the dependent if: use the given map at ⟨x,hx⟩ when x∈U and use x otherwise. Its values require no chosen point of U, so empty U and empty parameter spaces are included. The inverse is the same dependent if with (R p).symm. The inverse fixation lemma at line76 is derived by applying the injective R p to the desired inverse equality and using the given forward fixation; inverse fixation is not a second hypothesis. Both inverse laws at line82 are literal cases on x∈U. Inside U, the first output still lies in U by its subtype and the given inverse law applies. Outside U, both maps are identity. No separate K-invariance or boundary certificate is needed.

The entire joint continuity argument is in lines45–74. On snd⁻¹(U), the map is the composite of the genuinely continuous restricted pairing (p,x)↦(p,⟨x,hx⟩), the given joint U-valued family, and the continuous subtype inclusion. On snd⁻¹(Kᶜ), it equals the second projection by the given fixation. These two sets are open, and K⊆U proves their union is all P×X. `ContinuousOn.union_of_isOpen` therefore proves actual joint continuity, including every ambient seam and arbitrary parameters. The same proof applies to the inverse after its fixation has been derived. Slicewise continuity used in the homeomorphism structure is obtained from these joint maps by the continuous slice x↦(p,x). There is no silent replacement of joint continuity by pointwise continuity.

The exact public interfaces are `identityExtension`, `continuous_identityExtension`, `continuous_identityExtension_symm`, `identityExtension_apply_mem`, `identityExtension_symm_apply_mem`, `identityExtension_fix`, `identityExtension_eq_refl`, and `exists_identityExtension`, together with the literal `extendMap`. `evidence/signatures.log` records their native elaborated signatures. All helper lemmas are used by this one construction.

The concrete root consumer is the compact-support source change coming from `EdwardsKirbyFiniteDeformation.exists_finite_compact_deformation` and `CompactIsotopySource.exists_euclidean_source_homeomorph_family`. I read the actual finite compact-deformation terminal, the complete existing source-reparametrization source, and the compact-isotopy-image source for this interface; they are consumer context, not imports or independently reviewed results of this gate. Their snapshot hashes are in `consumer-context.json`. On the ambient Euclidean space the finite theorem's compact T is closed. With K=T, its unchanged-outside-T property supplies the fixation needed here after the actual source homeomorphisms have been reconstructed. `CompactIsotopySource.exists_inverse_agreement_neighborhood` gives the correct inverse direction; the whole-U inverse equation here transports that source equality to the ambient inverse S⁻¹ on the same neighborhood. Root's STEERING says its FiniteSourceChange endpoint is in development and will consume this interface. This author does not claim that downstream integration, compact-open shrink, Lashof C/B, S2, or Poincare has been proved by this extension source.

The official fresh gate used Lean4.35.0, commit eb6cafb7290e8bd5f2937522d8d804f58f02bafc, in `stable435/formal`, without changing its toolchain, native dependencies, configuration, old sources, or evidence. It freshly compiled the entire source with explicit -o into an initially empty `resume-014/objects` prefix. Development and every other research prefix were excluded. Actual native header/findOLean output has {v['actual_header_count']} modules: this one fresh target and {v['reused_native_count']} read-only native prerequisites. Every prerequisite source and physical .olean pair matches the exact ROOT_ACCEPTED canonical750 receipt at `integration-relative-foundations/root-acceptance.json`; this is cache reuse, not a full-library rebuild or new old-declaration recensus. The source itself imports no canonical Poincare module. Recursive real source headers, actual selected paths, source/object hashes, environment and commands are recorded in evidence.

The all-owned native audit measures {len(decl)} declarations: {pub} public, {private} private helper lemmas, and {generated} further generated/internal declarations. The reported internal count {v['internal_count']} includes the six private names; it is not an extra disjoint category. `setExporting false` makes all these names visible. Every declaration was passed to native `collectAxioms`; only propext, Classical.choice and Quot.sound occur. Every owned declaration was also rejected if it was an axiom, unsafe, partial, or implemented_by. The source scan rejects sorry/admit/sorryAx and the forbidden declaration forms. The final whole-source compilation and all readers have zero warnings/errors; the compile log is exactly empty. The three stdin readers emit no compiled auditor object. The declaration TSV and full raw audit log retain every measured name and owner.

There are {v['tracked_hash_count']} unchanged before/after hash locks covering recursive sources, native artifacts, tool/configuration, receipts, runner and audit inputs; finalization rechecks them again. The supplementary accepted-artifact comparison matches all 19,804 compiler artifacts, including native private/server companions, to the accepted receipt. The only 932 artifacts absent from that older receipt are Lake .trace metadata: they are not loaded proof objects and are nevertheless locked unchanged before/after. This distinction is recorded, not described as an earlier accepted trace receipt. All five fresh target artifacts are also byte-identical to the successful development compile, and all are frozen. No output from a failed module was loaded.

Two failed preliminary attempts are preserved honestly. The first development compile had module-system visibility errors when an exposed definition referred directly to private helpers. It produced no object. The literal map was made public and proof fields elaborated in proof mode; development compile2 then passed with no diagnostics and exactly the final source hash. The first fresh-gate setup unnecessarily imported all of Lean for the audit API and stopped before compiling any target, because an added Lean module was outside the accepted native receipt. The needed audit APIs already come from the two mathematical imports. That failed runner/log and empty output directory are retained in `attempts/setup-001`; the final gate removes the extra audit import and verifies the precise {v['reused_native_count']}-module accepted native closure. No proof source was changed after source freeze.

Source SHA256: `{source_sha}`. Fresh .olean SHA256: `{object_sha}`. `SOURCE_OBJECT_FREEZE.json` binds every current proof/output artifact and the complete loader manifests. `FINAL_FREEZE.json` binds all immutable local proof, gate, report and failure evidence. Orchestrator runtime logs/process metadata are explicitly excluded from that immutable inventory. This is an author claim pending independent root review and acceptance; no root acceptance or canonical integration is claimed.
'''
(R / 'REPORT.md').write_text(report)
handoff = f'''The actual open-subset source-to-ambient extension is complete, compiled and frozen. **Author PASS; independent root review/acceptance remains separate.**

Import `OpenSubsetIdentityExtension`. The main constructor is `OpenSubsetHomeomorph.identityExtension` at line93; `OpenSubsetHomeomorph.exists_identityExtension` at line178 bundles the entire consumer interface. Inputs are exactly arbitrary topological X/P, U : Opens X, closed ambient K⊆U, an actual R : P→(U≃ₜU), both joint continuities, and forward fixation outside K. There are no separation or compactness assumptions and no input extension/flow/boundary certificate.

The constructed S has both continuous joint maps, exact forward AND inverse agreement on every x∈U, fixation in both directions at every x∉K, and S p=refl whenever R p=refl. Inverse fixation and both inverse laws are proved from the given family. Joint continuity is proved on the actual open cover snd⁻¹(U)∪snd⁻¹(Kᶜ)=univ, so the ambient seam is fully included.

For the existing finite compact-deformation consumer in Euclidean E, use K=T and hT.isClosed:

```lean
obtain ⟨S, hS, hSi, hSU, hSiU, hSK, hSid⟩ :=
  OpenSubsetHomeomorph.exists_identityExtension
    U hT.isClosed hTU R hR hRi hfix
```

The same arguments can be passed to the named constructor to avoid existential extraction. In `SourceReparametrization.lean`, `exists_euclidean_source_homeomorph_family` supplies the actual R and both joint continuities; its fixation conclusion plus unchanged-outside-T supplies hfix. Its `exists_inverse_agreement_neighborhood` is compatible with hSiU in the exact inverse direction. The compact-open shrink and root's `FiniteSourceChange` integration remain root work, not a conclusion of this source.

Fresh verified prefix: `{R / 'objects'}`. Exact fresh object: `{R / 'objects/OpenSubsetIdentityExtension.olean'}`. Development prefix requested by STEERING: `{R / 'development/objects-02'}`; all five compiler artifacts there are byte-identical to fresh outputs. `progress.json` exposes both paths. No old source/evidence was edited.

Official4.35.0 whole-source compilation has zero diagnostics. Native all-owned audit measured {len(decl)} declarations ({pub} public, {private} private, {generated} further generated), all std3 only; own axioms/unsafe/partial/implemented_by rejected. Actual loader: {v['actual_header_count']} modules =1 fresh+{v['reused_native_count']} exact accepted native source/object pairs. {v['tracked_hash_count']} before/after locks are unchanged; the old native library was neither rebuilt nor recounted. See REPORT for the supplementary accepted companion-artifact check and the explicit .trace-metadata distinction. Preliminary visibility/setup failures and raw logs are retained.

Source SHA256 `{source_sha}`; fresh .olean SHA256 `{object_sha}`. Evidence: `verification.json`, `SOURCE_FREEZE.json`, `SOURCE_OBJECT_FREEZE.json`, `FINAL_FREEZE.json`, `ALL_OWNED_DECLARATIONS.tsv` and `evidence/`. The final STEERING read is recorded in `STEERING_READOFF.json`. This extension alone proves no Lashof C/B, S2, smoothing theorem or original Poincare theorem.
'''
(R / 'HANDOFF.md').write_text(handoff)
v.update(status='AUTHOR_PASS_PENDING_INDEPENDENT_ROOT_REVIEW', exact_requested_statement_proved=True,
    author=True, root_acceptance_claimed=False, independent_review_performed=False,
    source_bodies_frozen=True, gate_outputs_stopped=True, report_sha256=sha(R / 'REPORT.md'), handoff_sha256=sha(R / 'HANDOFF.md'),
    source_object_freeze_sha256=sha(R / 'SOURCE_OBJECT_FREEZE.json'), source_freeze_sha256=sha(R / 'SOURCE_FREEZE.json'),
    actual_closed_carrier=True, arbitrary_topological_spaces=True,
    whole_U_forward_inverse_agreement=True, both_directions_fix_outside_K=True, identity_parameter_homeomorphism_equality=True,
    no_desired_ambient_map_assumed=True, generated_nonprivate_count=generated,
    accepted_native_compiler_artifact_count=artifact_check['accepted_artifacts_matched'],
    unreceipted_only_lake_trace_metadata_count=artifact_check['unreceipted_lake_trace_count'],
    development_artifacts_byte_identical_to_audited_fresh=True, failed_module_objects_loaded=False,
    preliminary_development_compile_failures=1, preliminary_native_gate_setup_failures=1,
    remaining_consumer='Root combines actual finite compact deformation, image constancy, source reparametrization, this ambient extension, and compact-open inverse-agreement shrink.',
    final_input_hash_recheck_pass=True, recorded_utc=now)
save(R / 'verification.json', v)
save(R / 'progress.json', dict(status='complete', milestone='author_producer_frozen_independent_root_review_pending',
    model='gpt-6.1-sol', model_reasoning_effort='max', write_scope='resume-014 only', author=True,
    source_sha256=source_sha, fresh_object_sha256=object_sha,
    development_object=str(R / 'development/objects-02/OpenSubsetIdentityExtension.olean'),
    fresh_verified_object=str(R / 'objects/OpenSubsetIdentityExtension.olean'),
    fresh_sources=1, all_owned_declarations=len(decl), public_declarations=pub, private_declarations=private,
    generated_nonprivate_declarations=generated, actual_loader_modules=len(loaded), reused_native_pairs=v['reused_native_count'],
    unchanged_hash_locks=v['tracked_hash_count'], whole_source_diagnostics=0,
    proof_body_frozen=True, gate_outputs_stopped=True, independent_review_performed=False,
    root_acceptance_claimed=False, canonical_integration_performed=False, original_poincare_complete=False,
    updated_utc=now))
print('Prepared author REPORT/HANDOFF/verification; freeze manifest next.', flush=True)
excluded = {'FINAL_FREEZE.json', 'finalization.log', 'events.jsonl', 'process.json', 'previous-process.json',
    'stderr.log', 'stdout.log', 'exit.json', 'FINAL.txt'}
artifacts = {}
for p in sorted(R.rglob('*')):
    if not p.is_file(): continue
    n = str(p.relative_to(R))
    if n in excluded: continue
    assert not p.is_symlink(), ('unexpected local symlink', n)
    artifacts[n] = dict(sha256=sha(p), bytes=p.stat().st_size)
save(R / 'FINAL_FREEZE.json', dict(status='AUTHOR_PASS_PENDING_INDEPENDENT_ROOT_REVIEW',recorded_utc=now,
    source_bodies_stopped=True, gate_outputs_stopped=True, model='gpt-6.1-sol',model_reasoning_effort='max',
    write_scope='resume-014 only', author_only=True, independent_review_performed=False,
    root_acceptance_claimed=False, original_poincare_complete=False,
    artifact_count=len(artifacts), artifacts=artifacts, runtime_or_self_exclusions=sorted(excluded)))
assert all(sha(R / n) == d['sha256'] for n, d in artifacts.items())
print('AUTHOR FINAL FREEZE', len(artifacts), sha(R / 'FINAL_FREEZE.json'), flush=True)
