from pathlib import Path
import datetime, hashlib, json

b = Path(__file__).resolve().parent
sha = lambda p: hashlib.sha256(Path(p).read_bytes()).hexdigest()
selected = {'NativeQDeformationSegment':'003','AuditQDeformationSegment':'003'}
records = {}
for module, attempt in selected.items():
    s = b/'source'/f'{module}.lean'
    r = b/'build'/f'{module}-{attempt}.json'
    data = json.loads(r.read_text())
    assert data['exit_code'] == 0
    assert data['source_sha256'] == data['source_sha256_after'] == sha(s)
    assert data['log_sha256'] == sha(data['log'])
    records[module] = dict(source=str(s),source_sha256=sha(s),receipt=str(r),
        receipt_sha256=sha(r),log=data['log'],log_sha256=data['log_sha256'],
        exit_code=0,seconds=data['seconds'])
assert set(selected) == {p.stem for p in (b/'source').glob('*.lean')}
audit = Path(records['AuditQDeformationSegment']['log']).read_text()
count = int(next(line.split('\t')[1] for line in audit.splitlines() if line.startswith('COUNT\t')))
assert count > 0
assert f'MODULE\tNativeQDeformationSegment\t{count}' in audit
assert 'STD3\t#[propext, Classical.choice, Quot.sound]' in audit
assert 'EXACT_EXAMPLE\tPoincare4D.NativeRelativeCriticalSwap.QDeformationSegmentExactExample.exact_raw_example\t' in audit
assert 'EXAMPLE_INSTANCE\tPoincare4D.NativeRelativeCriticalSwap.QDeformationSegmentExactExample.exactFiveIsManifold\t' in audit
deps = json.loads((b/'DEPENDENCY_SOURCES.json').read_text())
for path, data in deps['sources'].items():
    assert sha(path) == data['source_sha256'], f'Changed frozen dependency source: {path}'
    assert sha(data['object']) == data['object_sha256'], f'Changed dependency object: {path}'
assert sha(deps['CP2_frozen_ready']) == deps['CP2_ready_sha256']
exact = '\n'.join(line for line in audit.splitlines()
    if not line.startswith(('AUDIT\t','MODULE\t','COUNT\t','STD3\t','EXACT_EXAMPLE\t','EXAMPLE_INSTANCE\t'))).strip()
(b/'exact-types.txt').write_text('Actual official Lean4.35 #check and #print axioms outputs.\n'
    'Selected receipt: build/AuditQDeformationSegment-003.json\n\n'+exact+'\n')
sources = {str(b/'source'/f'{m}.lean'):sha(b/'source'/f'{m}.lean') for m in selected}
(b/'SOURCE_HASHES.json').write_text(json.dumps(sources,indent=2)+'\n')
status = f'AUTHOR_COMPILED_ALL{count}_STD3_SAFETY_EXACT_EXAMPLE_PASS'
result = dict(status=status,scope=str(b),proof_commit=None,
    independent_semantic_review='PENDING',human_expert='NOT_REVIEWED',original_theorem='NOT_COMPLETE',
    owned_modules={'NativeQDeformationSegment':count},exact_raw_example_audited=True,
    example_manifold_instance_audited=True,
    allowed_axioms=['propext','Classical.choice','Quot.sound'],
    safety='All new mathematical declarations incl private/generated; no axiom/unsafe/partial/implementedBy; exact example separately checked',
    records=records,
    main_theorem='Poincare4D.NativeRelativeCriticalSwap.NativeQDeformationSegment.native_qdeformation_segment_from_original',
    generic_theorems=['NativeQDeformationSegment.eventually_segment_mem',
        'NativeQDeformationSegment.eventually_deformation_segment_mem'],
    original_inputs_only=['same actual D with crit={p,q}','same actual complete RelativeGradientFlow F',
        'smooth original g','hp/hq','epsilon>0','all r0^2<2epsilon and 8epsilon<rm^2',
        'g p+2epsilon<g q','morseNorm y^2<3epsilon','actual q-chart point in actual DS184-formula tube'],
    internally_called_CP1='NativeQStayCheckpoint.native_qstay_from_original',
    internally_called_reverse='NativeQScaleTargets.flow_segment_pi_mem_qChartBall',
    actual_compact_argument='generalized_tube_lemma on compact uIcc0(c2-gx) times singleton0 in actual open flow/lev/q-chart neighborhood',
    conclusions=['eventually lev has actual norm<q rm',
        'eventually actual nativeLevelDeformation remains in same actual nativeTransverseTube',
        'eventually whole original reversed closed interval from actual chart lev stays in actual q rm ball',
        'eventually whole actual reversed-pi segment of actual deformed point stays in actual q rm ball'],
    external_hstay_or_uniformity_or_regdomain_certificate=False,
    raw_conditions_added_or_unresolved=None,
    generic_domain_conditions='honest hnu/hreg/c2 strip/c2 lohi bounds retained in generic composite; all internally derived by DS184 in original producer',
    dependencies=deps,only_new_math_compiled_and_audited=True,
    old_math_modified_or_rebuilt=False,no_git_state_ui_model_or_foreign_mutations=True,
    CP3_consumer='root native q-chart transverse-field formula: feed eventually_segment_mem lev bound and whole chart-flow segment to existing product-invariant/derivative proof',
    not_proved=['DS188 positive scalar/scale repair (reused only reverse helper)',
        'new product ODE theorem','transverseScale/coefficients','q-chart nativeTransverseField formula',
        'whole cancellation field or 0/1 cancellation','original Freedman theorem'])
(b/'RESULT.json').write_text(json.dumps(result,indent=2)+'\n')
report = f'''# Actual q-deformation whole-segment stability

**{status}.** The actual native deformation now has a uniform r-neighborhood on which its whole reversed projection flow segment stays in the original q-chart rm ball. The original-input theorem calls the actual CP1 producer internally. Independent semantic review: **PENDING**. Human expert: **NOT_REVIEWED**. Original theorem: **NOT_COMPLETE**. No proof commit or Git action is claimed.

## Exact actual theorem

The principal theorem is `Poincare4D.NativeRelativeCriticalSwap.NativeQDeformationSegment.native_qdeformation_segment_from_original` in [NativeQDeformationSegment.lean]({b}/source/NativeQDeformationSegment.lean). The complete actual compiler types are preserved in [exact-types.txt]({b}/exact-types.txt).

It takes only the original capped-cylinder context, the same `D : GradientLikeStrip fiveModel g a b {{p,q}}`, same actual complete `F : RelativeGradientFlow D`, smooth original g, hp/hq, ε>0, `∀ r hr, r₀(r)²<2ε ∧ 8ε<rm(r)²`, `g p+2ε<g q`, `morseNorm5 y²<3ε`, and actual `x=χq y` membership in the actual tube defined by the literal DS184 formulas.

Set ε₁=(rp²/2+ε)/2, ν=(rq²/2+ε)/2, c₁=gp+ε₁, c₂=gq−ν and η=min(ε₁−rp²/2,ν−rq²/2)/2. Let `w=nativeTransverseCoordinates F hq c₂`, `Lr=nativeTransverseLevelLift hq ν r (w x)` and `Gr=nativeLevelDeformation F hq c₂ ν r x`. For all r in one neighborhood of 0 it proves all four statements:

1. `morseNorm5 Lr< D.rm q hq`.
2. `Gr∈nativeTransverseTube F hq (c₁−η) (c₂+η) c₂`.
3. For every `s∈uIcc 0 (c₂−g x)`, the actual `F.flow s (χq Lr)` lies in the actual `χq '' {{z | morseNorm5 z< D.rm q hq}}`.
4. For every `s∈uIcc 0 (c₂−g Gr)`, the actual `F.flow s (F.π c₂ Gr)` lies in that same original q-chart rm ball.

This is a whole closed time segment including both endpoints and either sign of c₂−gx; the r-neighborhood is two-sided. No altered flow, quotient, dummy ball or abstract deformation is used. The original x's actual tube membership remains an explicit input. No `hstay`, desired uniformity, deformed-point tube-membership or additional whole-band regular-domain certificate is a final theorem input. No additional raw condition is missing or left unresolved. A q-index-one premise is not needed for this topological segment theorem; the later q-field formula retains its own index requirements.

## The new compact continuous argument

`eventually_segment_mem` is the native counterpart of reference `CancelTransverse.lean:812–859`. It works generically with actual F/hq, ν>0, tube membership and the already proved reversed hstay as an internal intermediate. It needs no T2 assumption in its own type.

The proof defines the real parameter curve L and uses the existing actual `TransverseField.contDiff_lev` for its continuity. On the open set `{{(s,r) | morseNorm5(Lr)<rmq}}`, the actual q-chart χ is continuous because rmq<R′q and the chart's existing smoothness theorem applies there. The actual joint flow is continuous by `F.smooth.continuous`. The intersection with the inverse image of the actual open q rm ball is therefore open.

The whole compact set `uIcc 0 (c₂−gx) × {{0}}` lies in that open intersection: at r=0 the actual lift equals w, χw equals the actual F.π projection, and the supplied proved segment stays in the actual q-ball. `generalized_tube_lemma` on the compact interval and singleton produces one open neighborhood of r=0 working for **all** s simultaneously. Restricting the continuous-chart domain directly to rm also supplies the lift-norm conclusion. No pointwise neighborhoods are silently treated as uniform, and no ODE/product/scalar argument is repeated.

`eventually_deformation_segment_mem` combines this neighborhood with the already proved `TransverseField.eventually_G`. Its existing G level identity and `TransverseField.π_G` identify the actual reversed π-segment of the deformed point with the chart-lift segment above. Honest ν, c₂∈strip, c₂∈(lo,hi), c₂=gq−ν and whole-band regular-domain conditions remain explicit in this generic intermediate, matching the existing actual G API.

## Eliminating every intermediate input

The original-input theorem calls `NativeQStayCheckpoint.native_qstay_from_original` on the literal original formulas to obtain the original q-ball segment. It then **reuses** the newly available public `NativeQScaleTargets.flow_segment_pi_mem_qChartBall`; its earlier local reindexing proof was removed before the selected final compilation. No reverse-segment, positive-scalar, product ODE or DS188 proof is duplicated.

The real DS184 `nativeCancellationBuffers` theorem, called on the same original D/F/hg/hp/hq/ε/hchart/gap, supplies ν>0, η>0, c₁<c₂, strip bounds and closed whole-window `tube_flow_domain`. The proof derives c₂∈(a,b), c₂∈(c₁−η,c₂+η) and weakens each open-window membership to the actual closed window before applying that original domain theorem. Hence all generic raw-domain premises are proved internally and no extra certificate survives in the final producer.

## Actual compilation and audit

Official Lean4.35.0, commit `eb6cafb7290e8bd5f2937522d8d804f58f02bafc`. Selected `NativeQDeformationSegment-003` actually exits0 ({records['NativeQDeformationSegment']['seconds']:.3f}s), with an empty successful log. Attempt001 also compiled but had an interim local reverse helper and unused-section warnings; after root announced the shared public reverse helper that local proof was removed. Attempt002 had a doc-comment/omit syntax placement error; all attempts and exact source snapshots are retained.

The **single logical new-owned gate**, selected attempt `AuditQDeformationSegment-003`, actually exits0 ({records['AuditQDeformationSegment']['seconds']:.3f}s). It checks every declaration of the new mathematical module, **all {count} including private/generated**, with only standard `propext`, `Classical.choice`, `Quot.sound` dependencies and no owned axiom/unsafe/partial/implementedBy declaration. It additionally compiles and separately audits `exact_raw_example` and its ordinary nativeModel-to-fiveModel manifold instance. The example has the original raw input boundary and explicitly concludes actual deformation tube membership and its actual reversed π-segment in the literal q-chart rm image. It adds no hstay premise. Generic, principal and example terminal axiom lists are compiler-printed in the gate log and exact-types file. Attempt001 had already audited all four imported mathematical declarations successfully, but its example omitted this local fiveModel manifold instance and then hit elaboration heartbeats. Attempt002 exposed a redundant `dsimp` in the example, and correctly rejected that failed elaboration's sorryAx. Both failed receipts/logs/sources are retained. Only the test harness was repaired for attempts002/003; the successful mathematical module was not recompiled and has no sorry dependency.

The environment inherits the frozen `NativeQStayCheckpoint` environment, adding only existing prebuilt DS184 and repaired CP2 object directories. No old mathematical module or reference bank was rebuilt or re-audited. [DEPENDENCY_SOURCES.json]({b}/DEPENDENCY_SOURCES.json) binds the four targeted provider sources/objects, selected successful author receipt hashes, CP2 READY and parent-supplied commit identities. Actual CP1 source hash matches its selected receipt; the actual transverse field matches author attempt003; the repaired public CP2 source matches attempt004. Commit-to-blob binding is not independently claimed because no Git commands were used.

## Immediate CP3 consumer and scope

Root's actual `transverseField_chart_q` consumer can use `eventually_segment_mem F hq hν hx hstayπ` to obtain exactly the lift rm bound and whole actual chart-flow segment needed for the product-invariant deformation and derivative argument (reference `prod_invariant_levelDeformation` from line861 and `transverseField_chart_q` from line1019). The final original producer is available when that consumer wants all CP1 and DS184 instantiation performed internally.

Root retains ownership of the existing product-const wrapper, product deformation, transverseScale and q-chart field formula. This scope proves none of the positive scalar/μ repair, new product ODE, coefficient identities, complete q-field formula, whole cancellation field, 0/1 cancellation, Whitney/DET, global product, Casson standardness or original Freedman theorem. No math outside this new scope, Git, state, UI or model runtime was changed.
'''
(b/'REPORT.md').write_text(report)
files = {str(p.relative_to(b)):sha(p) for p in sorted(b.rglob('*')) if p.is_file()
    and 'objects' not in p.relative_to(b).parts
    and p.name not in {'READY_FOR_ROOT.json','READY_FOR_COMMIT.json'}}
ready = dict(status=status,scope=str(b),proof_commit=None,
    independent_semantic_review='PENDING',human_expert='NOT_REVIEWED',original_theorem='NOT_COMPLETE',
    owned_count=count,exact_raw_example_audited=True,
    files=files,object_sha256={str(p.relative_to(b)):sha(p) for p in sorted((b/'objects').glob('*')) if p.is_file()},
    selected_receipts={m:r['receipt'] for m,r in records.items()},
    only_new_owned_audited=True,old_math_modified_or_rebuilt=False,
    no_git_state_ui_model_or_foreign_mutations=True,
    manifest_self_files_excluded=['READY_FOR_ROOT.json','READY_FOR_COMMIT.json'],
    created_at=datetime.datetime.now(datetime.timezone.utc).isoformat())
encoded=json.dumps(ready,indent=2)+'\n'
(b/'READY_FOR_ROOT.json').write_text(encoded)
(b/'READY_FOR_COMMIT.json').write_text(encoded)
for path,digest in files.items():assert sha(b/path)==digest
print(json.dumps(dict(status=status,scope=str(b),owned_count=count,files=len(files),
    ready_sha256=sha(b/'READY_FOR_ROOT.json'),sources=sources),indent=2))
