from pathlib import Path
import datetime, hashlib, json

b = Path(__file__).resolve().parent
sha = lambda p: hashlib.sha256(Path(p).read_bytes()).hexdigest()
selected = {'NativeQAxisNonzeroTarget':'001','NativeQAxisGeometry':'001',
            'NativeQAxisNonzero':'004','AuditQAxisNonzero':'001'}
records = {}
for module, attempt in selected.items():
    source = b/'source'/f'{module}.lean'
    receipt = b/'build'/f'{module}-{attempt}.json'
    r = json.loads(receipt.read_text())
    assert r['exit_code'] == 0
    assert r['source_sha256'] == r['source_sha256_after'] == sha(source)
    assert r['log_sha256'] == sha(r['log'])
    records[module] = dict(source=str(source),source_sha256=sha(source),
        receipt=str(receipt),receipt_sha256=sha(receipt),log=r['log'],
        log_sha256=r['log_sha256'],exit_code=0,seconds=r['seconds'])
assert set(selected) == {p.stem for p in (b/'source').glob('*.lean')}
audit = Path(records['AuditQAxisNonzero']['log']).read_text()
counts = {}
for line in audit.splitlines():
    if line.startswith('MODULE\t'):
        _,module,count=line.split('\t');counts[module]=int(count)
assert set(counts) == {'NativeQAxisNonzeroTarget','NativeQAxisGeometry','NativeQAxisNonzero'}
total = sum(counts.values())
assert all(counts.values()) and f'COUNT\t{total}' in audit
assert 'EXAMPLE_COUNT\t2' in audit and audit.count('EXAMPLE_AUDIT\t') == 2
assert 'STD3\t#[propext, Classical.choice, Quot.sound]' in audit
deps = json.loads((b/'DEPENDENCY_SOURCES.json').read_text())
for path,data in deps['sources'].items():
    assert sha(path) == data['source_sha256'], f'Changed frozen source: {path}'
    assert sha(data['object']) == data['object_sha256'], f'Changed object: {path}'
assert sha('/Users/zeng/Lean4D-worktrees/codex/research/git_codex/native_canonical_cancel_consts/READY_FOR_ROOT.json') == deps['canonical_full_consts_ready_sha256']
exact = '\n'.join(line for line in audit.splitlines()
    if not line.startswith(('AUDIT\t','MODULE\t','COUNT\t','EXAMPLE_AUDIT\t','EXAMPLE_COUNT\t','STD3\t'))).strip()
(b/'exact-types.txt').write_text('Actual official Lean4.35 #print exact target, #check and terminal axioms.\n'
    'Selected gate: build/AuditQAxisNonzero-001.json\n\n'+exact+'\n')
sources = {str(b/'source'/f'{m}.lean'):sha(b/'source'/f'{m}.lean') for m in selected}
(b/'SOURCE_HASHES.json').write_text(json.dumps(sources,indent=2)+'\n')
status = f'AUTHOR_COMPILED_ALL{total}_PLUS2_EXACT_STD3_SAFETY_PASS'
result = dict(status=status,scope=str(b),proof_commit=None,independent_semantic_review='PENDING',
    human_expert='NOT_REVIEWED',original_theorem='NOT_COMPLETE',owned_count=total,
    owned_modules=counts,exact_example_count=2,allowed_axioms=['propext','Classical.choice','Quot.sound'],
    safety='All owned mathematical declarations incl private/generated and both exact-example declarations; no axiom/unsafe/partial/implementedBy',
    records=records,
    exact_target='Poincare4D.NativeRelativeCriticalSwap.NativeQAxisNonzeroTargets.nativeQAxisNonzeroTarget',
    terminal='Poincare4D.NativeRelativeCriticalSwap.NativeQAxisNonzero.nativeQAxisNonzeroTarget_holds',
    actual_field='NativeCancelFieldAssembly.Parameters.field on canonicalFieldParameters D F hp hq hg hepsilon hchart gap C',
    original_inputs=['same original D/F/hp/hq/global smooth g','epsilon>0',
        'all r0^2<2epsilon and 8epsilon<rm^2','gp+2epsilon<gq',
        'previously produced actual CanonicalFullCancelConsts C','N(y)^2<3epsilon','actual q posPart(y)=0'],
    whole_q_axis_including_zero_and_both_signs=True,
    new_geometric_helpers=['orientation_projection_iff: real closed segment, strict subcritical Morse value and IVT give same uq orientation at actual projection',
        'q_level_ge_axis_end: existing actual rhoB p-axis projection plus actual positive index-zero flow and disjoint charts give lower level bound'],
    tube_branch=['actual CP1 core proves whole flow segment from raw band data',
        'existing actual positive-part scale gives zeta=0 on axis; actual Z zero theorem gives Z=0',
        'actual same-arm projection from PBallNonzero.pb_pi_of_zeta_zero',
        'rhoB capture proves actual lo2 lower bound',
        'literal beta=1 and psiq+middlepsi=1; existing axis_ineq_q proves nonzero'],
    outside_branch=['existing q model theorem on opposite arm or psiq=1',
        'selected axis arm in band is actually captured into oriented tube',
        'below band psiq=0 and actual model field is nonzero'],
    desired_axis_capture_orientation_degree_nonzero_or_field_certificate_input=False,
    new_unresolved_premise=None,dependencies=deps,DS190_nonaxis_not_modified=True,
    old_math_modified_or_rebuilt=False,no_git_state_ui_newmodel_foreign_mutations=True,
    not_proved=['nonaxis q-ball branch (DS190)','whole q-ball combined theorem',
        'whole field nonzero','complete cancellation/0-1 elimination','original Freedman theorem'])
(b/'RESULT.json').write_text(json.dumps(result,indent=2)+'\n')
report = f'''# Actual whole q-ball axis nonzero

**{status}.** The requested whole q-ball **axis** branch is proved for the existing actual canonical field. Independent semantic review: **PENDING**. Human expert: **NOT_REVIEWED**. Original theorem: **NOT_COMPLETE**. No Git operation or proof commit is claimed.

## Exact scope and actual field

The exact typed target is `Poincare4D.NativeRelativeCriticalSwap.NativeQAxisNonzeroTargets.nativeQAxisNonzeroTarget`, and its proof is `Poincare4D.NativeRelativeCriticalSwap.NativeQAxisNonzero.nativeQAxisNonzeroTarget_holds`. Import `NativeQAxisNonzero` from this scope's existing objects. [exact-types.txt]({b}/exact-types.txt) contains the compiler-expanded target, helper/terminal/example types and terminal axioms.

The statement takes the same original actual capped-five-dimensional D/F, hp/hq, global smooth g, ε>0, `∀ r hr, r₀(r)²<2ε ∧ 8ε<rm(r)²`, `gp+2ε<gq`, and the already produced actual `C : CanonicalFullCancelConsts D F hp hq ε`. With `k := NativeCancelOutsideTargets.canonicalFieldParameters D F hp hq hg hε hchart hlt C`, it proves for every actual q-coordinate y that `morseNorm5 y²<3ε` and `posPart (D.chart q hq).hk y=0` imply **`k.field ((D.chart q hq).χ y)≠0`**.

The original assembly function is `NativeCancelFieldAssembly.Parameters.field`. No `cancellationField` constant was invented or used. C contains the previously produced axis/arm/constants and no desired field-nonzero assertion. No extra hstay, successful capture, orientation transport, degree, scalar coefficient or nonzero certificate is a final input. The axis includes y=0 and both possible canonical signs σ=±1. This statement is only the axis complement of DS190's nonaxis branch; it is not a combined whole-q-ball or whole-field theorem.

## New actual geometry

`NativeQAxisGeometry.orientation_projection_iff` proves that the original q-coordinate and its actual level projection have the same positive oriented uq sign. It uses the already proved whole actual closed flow segment, the actual `F.f_flow_eq_sub_of_mem_regularFlowDomain`, and the original chart's Morse normal form. Every flow point has height below gq because both endpoint levels do. For index1, uq=0 would force its actual Morse value to be at least gq, a contradiction. The real coordinate curve is continuous by the actual chart-flow derivative theorem. The intermediate value theorem therefore transports the sign between the two endpoints. No desired sign preservation or new ODE solution is assumed.

`NativeQAxisGeometry.q_level_ge_axis_end` proves the real lower-level capture bound. The existing actual p-axis endpoint `χp (ρB • B.axis)` has height gp+ρB²/2 and has actual projection χq u₀ by the frozen axis theorem. If the original q-point has that same projection and lies below this height, F.add and F's genuine injectivity identify it with the **positive actual flow** of that p-axis endpoint. The existing index-zero flow-ray theorem keeps it in the original p rm chart ball. It is already in the original q rm chart ball, contradicting D.disjoint. This is a real capture proof using the same B.entry/orbit; it does not assume capture or redo Claude's two-arm enumeration.

For the actual canonical DS185 radius, ρB²=2γ+η/2, so the lower bound is precisely lo₂=gp+γ+η/4. All endpoints, charts, unit axis and the projection are the original C data.

## Completing the actual axis branch

The main proof derives the DS184 ν/γ/η relations, actual strip and regular-domain bounds, actual q annular radii uA/uB and m′ bound on the same raw inputs. It identifies the actual middle oriented tube with C.data.orientedTube using C's exported fixed lo/hi equalities. For a q-point in the raw band, the already proved public CP1 core `flow_segment_mem_qChartBall_of_raw` supplies the full actual segment. This can build tube membership itself; no circular projection-ball membership premise is added.

Inside the oriented tube, the sign theorem gives σ*uq(y)>0. The existing actual `exists_smul_posPart_of_stay` makes ζ=0 from posPart(y)=0, and `TransverseField.Z_eq_zero_iff` gives actual Z=0. The literal middle β and q β are1. Claude's frozen `PBallNonzero.pb_pi_of_zeta_zero` identifies the actual projection with the same selected χq u₀. The new capture lemma gives lo₂≤gx; `ψq_add_plateau` therefore gives ψq=1−middleψ on the exact canonical scales. Applying the actual uq functional to a proposed zero and multiplying by σ yields the scalar expression contradicted by the existing `CancelModel.axis_ineq_q`.

Outside the oriented tube, the existing q model theorem handles σ*uq≤0 or ψq=1. In the remaining selected-arm case, ψq≠1 gives the upper band bound. If the lower band bound also holds, the actual CP1 core constructs tube membership and the sign theorem constructs its orientation, contradicting being outside. Otherwise the point lies below the band; the canonical uB bound forces ψq=0, and uq of the actual model field is nonzero. These cases cover every axis point, including the origin.

The last step uses the existing **same-field** `k.pullback_field_q_of_sq_lt`. A zero of actual k.field would have zero actual chart pullback, contradicting the proved literal axis formula. The definitions of k, the model fields, the chart pushes and the localized middle field are unchanged.

## Actual compilation, exact example and provenance

Official Lean4.35.0, commit `eb6cafb7290e8bd5f2937522d8d804f58f02bafc`. Target001 exits0 ({records['NativeQAxisNonzeroTarget']['seconds']:.3f}s), Geometry001 exits0 ({records['NativeQAxisGeometry']['seconds']:.3f}s), and selected Nonzero004 exits0 ({records['NativeQAxisNonzero']['seconds']:.3f}s). Geometry001 has one unused T2 section-variable warning; Nonzero004 has unused/unreachable-tactic warnings for an already-closed scalar conversion. These are retained cosmetic diagnostics, not errors or admissions. Earlier failed main attempts and exact source snapshots are preserved: let-binder introduction, numeric/record alias normalization and scalar alias normalization were repaired without changing the target or adding a hypothesis.

The single logical owned gate `AuditQAxisNonzero-001` actually exits0 ({records['AuditQAxisNonzero']['seconds']:.3f}s). It checks all **{total}** declarations in the three new mathematical modules ({counts}), including private/generated declarations, and separately audits both exact-example declarations (ordinary fiveModel manifold instance and `exact_qaxis_example`). Every checked declaration has only standard `propext`, `Classical.choice`, `Quot.sound` dependencies and no axiom/unsafe/partial/implementedBy flag. The exact example states the actual canonical `k.field` conclusion on the original inputs and whole-axis hypotheses; no hidden desired premise is added. Terminal and example axiom lists are printed.

[DEPENDENCY_SOURCES.json]({b}/DEPENDENCY_SOURCES.json) binds seven narrow provider sources/objects, five matching actual successful compiler receipts, the frozen canonical full-constants READY and root-supplied identities. The PBall source matches author main002; outside target main005; repaired scale main004; q-field formula main003; original CP1 core main010. Root-supplied Claude identity `3d06fd3f05c019ba4a9956aba0c8b9421896524a`, q-formula identity `eb7f5a8f3a8954c7b5188976cc5bef7c24655af0` and scale prefix `881a05` are recorded as supplied, without an independent Git commit-to-blob claim. Frozen axis and DS184 objects are reused. No old bank or mathematical module was rebuilt/re-audited.

Only this new scope was written. No DS190, Claude outside/p-ball source, old frozen mathematics, Git, shared state, UI or model runtime was changed. The immediate consumer is root's combined q-ball theorem with DS190's complementary posPart≠0 branch. Whole-field nonzero, cancellation and the original Freedman theorem remain unproved by this scope.
'''
(b/'REPORT.md').write_text(report)
files={str(p.relative_to(b)):sha(p) for p in sorted(b.rglob('*')) if p.is_file()
       and 'objects' not in p.relative_to(b).parts
       and p.name not in {'READY_FOR_ROOT.json','READY_FOR_COMMIT.json'}}
ready=dict(status=status,scope=str(b),proof_commit=None,owned_modules=counts,owned_count=total,
    exact_example_count=2,independent_semantic_review='PENDING',human_expert='NOT_REVIEWED',
    original_theorem='NOT_COMPLETE',files=files,
    object_sha256={str(p.relative_to(b)):sha(p) for p in sorted((b/'objects').glob('*')) if p.is_file()},
    selected_receipts={m:r['receipt'] for m,r in records.items()},old_math_modified_or_rebuilt=False,
    no_git_state_ui_newmodel_foreign_mutations=True,
    manifest_self_files_excluded=['READY_FOR_ROOT.json','READY_FOR_COMMIT.json'],
    created_at=datetime.datetime.now(datetime.timezone.utc).isoformat())
encoded=json.dumps(ready,indent=2)+'\n'
(b/'READY_FOR_ROOT.json').write_text(encoded);(b/'READY_FOR_COMMIT.json').write_text(encoded)
for path,digest in files.items():assert sha(b/path)==digest
print(json.dumps(dict(status=status,scope=str(b),owned_modules=counts,files=len(files),
    ready_sha256=sha(b/'READY_FOR_ROOT.json'),sources=sources),indent=2))
