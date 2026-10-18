"""Finish the bounded source contract only after the complete native gate passes."""
from pathlib import Path
from datetime import datetime, timezone
import hashlib, json

R = Path(__file__).resolve().parent
EV = R / 'evidence/native'
sha = lambda p: hashlib.sha256(Path(p).read_bytes()).hexdigest()
save = lambda p, d: p.write_text(json.dumps(d, indent=2, ensure_ascii=False) + '\n')
v = json.loads((R / 'verification.json').read_text())
assert v['status'] == 'PASS_BOUNDED_CONTRACT_PENDING_ROOT_REVIEW'
before = json.loads((EV / 'hashes-before.json').read_text())
after = {p: sha(p) for p in before}
assert before == after
save(EV / 'hashes-final-readonly.json', after)
assert sha(R / 'SOURCE_FREEZE.json') == v['source_freeze_sha256']
for name, h in v['sources'].items():
    assert sha(R / name) == h
fresh = json.loads((EV / 'fresh-object-artifacts.json').read_text())
for files in fresh.values():
    for p, h in files.items():
        assert sha(p) == h
prior_hash_paths = [R.parent / 'resume-002/evidence/hashes-before.json',
    R.parent.parent / 'parametric_compactification/resume-010/evidence/hashes-before.json']
prior_hashes = [json.loads(p.read_text()) for p in prior_hash_paths]
cache = json.loads((EV / 'cache-provenance.json').read_text())
matched, auxiliary, unmatched_critical, mismatches = set(), set(), set(), set()
for data in cache.values():
    for path, h in data['artifacts'].items():
        expected = {d[path] for d in prior_hashes if path in d}
        if expected:
            matched.add(path)
            if h not in expected:
                mismatches.add(path)
        elif '.olean' in Path(path).name or '.ir' in Path(path).name:
            unmatched_critical.add(path)
        else:
            auxiliary.add(path)
assert not mismatches and not unmatched_critical
save(EV / 'accepted-cache-family-comparison.json', dict(
    accepted_snapshot_files={str(p): sha(p) for p in prior_hash_paths},
    reused_modules=len(cache), matched_family_artifact_paths=len(matched),
    critical_object_ir_family_unmatched=[], mismatched_artifacts=[],
    additional_auxiliary_files_locked_before_after=len(auxiliary),
    auxiliary_note='Trace/ilean-hash metadata outside the older receipt family inventories; all locked by this gate before/after/final.',
    all_runtime_critical_family_artifacts_match_accepted_snapshots=True))
source = (R / 'LashofHandleContract.lean').read_text()
start = source.index('def CubicalIndexOneHandleInput')
end = source.index('/-- Honest inhabited points', start)
signatures = source[start:end].strip()
doc = (R / 'CONSUMER_CONTRACT.md').read_text()
doc = doc.replace('The final validation and exact signatures are appended below after compilation.',
                  'The final validation and exact compiled signatures appear below.')
doc = doc.replace('New renders of pp.291–297 and 311–317',
                  'New renders of pp.291, 292, 296, 297 and 311–317')
validation = f'''The final fresh native gate passed on {v['toolchain']}. It compiled two complete sources (268 mathematical/source lines and 21 command-audit lines) into an initially empty, independent `objects` prefix, with zero diagnostics. No reference library source was rebuilt.

The actual native census is **{v['all_owned_declarations']} declarations** owned by `LashofHandleContract`, including **{v['internal_count']} internal/generated** declarations and {v['private_count']} private declarations. `LashofContractAudit` owns zero declarations, checked by an independent post-import reader. Every owned declaration passed native recursive `collectAxioms` and the axiom/unsafe/partial/implemented-by checks. The observed axioms are exactly propext, Classical.choice and Quot.sound. This checks the definitions of the two deep-input propositions; it does **not** prove those propositions.

The {v['actual_loader_count']} actual native loader modules exactly equal the recursive real source-header inventory. {v['reused_native_modules']} source/physical-object pairs and their cache families are reused read-only from the exact original native objects matched against ROOT_ACCEPTED resume-010 and/or the accepted proper-flow resume-002 receipts. These are not fresh reference rebuilds. No research object prefix or author development target is on LEAN_PATH. All {v['tracked_before_after_hash_count']} recorded source/object/tool/config/accepted-artifact hashes agree before, after, and at finalization.

The header parser and ownership/axiom-gate pattern mechanically reuse the accepted prior review; the primary-source interpretation and the new mathematical operations were done here. Six development elaborations emitted no objects. Two provenance setup attempts stopped before compilation. One earlier two-source native attempt passed both source builds and the all-owned audit, then failed only on an unsupported display option in the auxiliary signature reader. It is retained in `evidence/gate-attempt-001`; the mathematical source hashes are identical to the final fresh run. There are four whole-source object compilations across both native attempts, two in the final successful gate. The final reader omits that display option.

The public signatures printed by official Lean are in `evidence/native/public-signatures.log`; all private/generated ownership rows are in `ALL_OWNED_DECLARATIONS.tsv` and `evidence/native/all-owned-declarations.json`. Exact source imports and loaded physical objects are in `source-resolution.json` and `actual-loader-provenance.json` under that same native evidence directory. `SOURCE_FREEZE.json` fixes the Lean sources; `FINAL_FREEZE.json` fixes the deliverable artifacts.

The bounded deliverable is a source-faithful conditional handle/C interface, actual restriction and regularity operations, and nonvacuous identity/product data. The two deep inputs, C-to-B construction, GAP-KAN, other handle indices, compact-set E–K globalization, open-manifold realization and smoothing remain unproved here. No root acceptance or canonical integration is performed, and the original topological Poincare theorem remains incomplete.

## Exact compiled deep-input definitions

```lean
{signatures}
```
'''
doc = doc.replace('Pending small-module implementation and native gate. The contract itself, its restriction operations and honest identity examples are the bounded deliverable. No full B/C/smoothing/Poincare completion claim follows, and root acceptance remains separate.', validation)
if 'Selected family verification:' not in doc:
    marker = 'The header parser and ownership/axiom-gate pattern mechanically reuse the accepted prior review;'
    paragraph = f'Selected family verification: {len(matched)} source-cache-family artifact paths match the frozen accepted hash snapshots, including every selected `.olean`, private/server object and IR-family artifact. There are no unmatched runtime-critical files or differing hashes. Another {len(auxiliary)} auxiliary trace/ilean-hash metadata files are locked by this gate before/after/final; they are not asserted to have appeared in the older family inventories. See `evidence/native/accepted-cache-family-comparison.json`.\n\n'
    doc = doc.replace(marker, paragraph + marker)
(R / 'CONSUMER_CONTRACT.md').write_text(doc)
report = f'''# Bounded source-to-Lean contract: PASS, pending root review

The deliverable is [CONSUMER_CONTRACT.md](CONSUMER_CONTRACT.md), with the primary Lashof page/text anchors, the exact canonical smoothing boundary, source corrections to consultation-015, and the compiled public interface. This is a new specification task, not another regular-slab review.

`LashofHandleContract.lean` defines the first nontrivial attaching handle p=1<n=4 on the actual `Poincare4D.Euclidean4`, in every finite parameter dimension. Its relative lifting contract preserves the entire prescribed cubical front face and agrees with the original family on a common open attaching neighborhood. Its C input requires an actual total homeomorphism, a common compact support and common neighborhood equality. Both deep inputs are explicitly unproved Prop definitions; no theorem or axiom asserts them.

Proved operations: actual open restriction, exact preservation of evaluated maps, the open-Euclidean parametric injection-to-total-regularity adapter using the existing source-backed Milnor lemma, common-neighborhood germ equality operations, and nonempty actual identity handle/collar data. No closed handle or parameter cube is treated as a boundaryless spatial manifold.

Final native gate: **two complete fresh sources, zero diagnostics, {v['all_owned_declarations']} owned declarations** ({v['internal_count']} internal/generated, {v['private_count']} private), auditor ownership zero, std3 and safety pass. **{v['actual_loader_count']}** real recursive source headers equal the actual native loader inventory; **{v['reused_native_modules']}** exact original native source/cache pairs are reused from accepted receipts. **{v['tracked_before_after_hash_count']}** hashes agree before/after/final. The final prefix was initially empty. No reference library source was rebuilt. Prior setup/development and the failed auxiliary display attempt are disclosed in the contract and retained logs.

Gate mechanics reuse accepted infrastructure; this does not confer independent acceptance on the new contract. Root must source-check and independently review it before promotion. GAP-KAN, C-to-B good position/squeezing/subdivision, other indices, full compact-set E–K globalization, open-manifold realization and the complete smoothing theorem are outside the proved result. The old c/hc input is not discharged. Original topological Poincare remains incomplete.
'''
(R / 'REPORT.md').write_text(report)
handoff = f'''# Handoff to root

Bounded source-to-Lean contract completed; root review and promotion remain separate.

Read `CONSUMER_CONTRACT.md`, then the whole `LashofHandleContract.lean` (268 lines). The two deep inputs are `LashofHandleContract.CubicalIndexOneHandleInput` and `LashofHandleContract.TheoremCOpenEuclideanInput`; neither is proved. They share the literal full parameter product `Cube k × unitInterval`. The prescribed front face is `(p,0)`, not the whole cubical boundary. GAP-KAN remains explicit.

The new proof content is the actual open restriction, same-map Euclidean parametric regularity adapter, common-open-neighborhood germ operations and honest nonempty identity/product family data. B uses the attaching part, not the whole product boundary. C uses an open isotopy domain containing its compact control collar.

Final evidence: `verification.json`, `SOURCE_FREEZE.json`, `source-sha256.json`, `ALL_OWNED_DECLARATIONS.tsv`, `evidence/native/` and `FINAL_FREEZE.json`. Official Lean 4.35.0 freshly compiled two complete sources into absent objects: {v['all_owned_declarations']} owned declarations, std3/safety pass; {v['actual_loader_count']} exact loader/header entries and {v['tracked_before_after_hash_count']} unchanged hashes. The command auditor owns zero declarations. All reused objects are original native objects whose exact source/physical-cache pairs match the accepted resume-010 and/or prior proper-flow resume-002 receipts. No author or other research target prefix is used.

A failed auxiliary pretty-print option and two earlier provenance setup attempts are retained and explained; final mathematical source hashes match the earlier successful native builds. No old proof/review, canonical, reference, tool or configuration was changed. All writes stayed in this resume-003 directory.

Other workers own the all-five-index E–K consumer and open derived-cell chart. Neither is imported or duplicated. No complete B/C/smoothing theorem, no canonical integration, and no original Poincare completion is claimed.
'''
(R / 'HANDOFF.md').write_text(handoff)
previous = json.loads((R / 'evidence/gate-attempt-001/native/compiled-owner-census.json').read_text())
prior_sources = json.loads((R / 'evidence/gate-attempt-001/source-sha256.json').read_text())
assert prior_sources == v['sources']
assert len(list((R / 'evidence/development').glob('attempt-*.log'))) == 6
v.update(consumer_contract_sha256=sha(R / 'CONSUMER_CONTRACT.md'), report_sha256=sha(R / 'REPORT.md'),
    handoff_sha256=sha(R / 'HANDOFF.md'), source_and_artifact_freeze_supplied=True,
    final_readonly_recheck=True, development_no_object_elaborations=6,
    provenance_preflight_attempts=2, earlier_native_attempts=1,
    earlier_native_attempt_source_and_owned_audit_pass=True,
    earlier_native_attempt_failed_stage='Auxiliary signature reader: unsupported pp.width option',
    mathematical_sources_unchanged_between_native_attempts=True,
    total_whole_source_object_compilations_across_attempts=4,
    final_successful_whole_source_object_compilations=2,
    root_review_required_before_promotion=True, finalized_utc=datetime.now(timezone.utc).isoformat())
v.update(accepted_cache_family_artifact_matches=len(matched),
    additional_auxiliary_metadata_before_after_locked=len(auxiliary),
    all_selected_runtime_critical_cache_family_files_match_accepted_snapshots=True)
save(R / 'verification.json', v)
excluded = {'FINAL_FREEZE.json', 'events.jsonl', 'stderr.log', 'process.json',
    'previous-process.json', 'exit.json', 'progress.json'}
artifacts = {str(p.relative_to(R)): dict(sha256=sha(p), bytes=p.stat().st_size)
    for p in sorted(R.rglob('*')) if p.is_file() and p.name not in excluded}
save(R / 'FINAL_FREEZE.json', dict(status='FROZEN_BOUNDED_CONTRACT_PASS_PENDING_ROOT_REVIEW',
    model='gpt-6.1-sol', model_reasoning_effort='max', write_scope=str(R), frozen_files=artifacts,
    controlled_artifact_count=len(artifacts), source_freeze_sha256=sha(R / 'SOURCE_FREEZE.json'),
    verification_sha256=sha(R / 'verification.json'), consumer_contract_sha256=sha(R / 'CONSUMER_CONTRACT.md'),
    reference_sources_modified=[], canonical_integration_performed=False,
    deep_inputs_proved=False, root_acceptance_performed=False, original_poincare_theorem_complete=False,
    runtime_names_and_self_excluded=sorted(excluded), recorded_utc=datetime.now(timezone.utc).isoformat()))
print('Final bounded contract freeze:', len(artifacts), 'artifacts;', v['all_owned_declarations'],
      'owned declarations;', v['actual_loader_count'], 'loaded modules')
