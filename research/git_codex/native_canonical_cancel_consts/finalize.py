from pathlib import Path
import datetime, hashlib, json

b = Path(__file__).resolve().parent
sha = lambda p: hashlib.sha256(Path(p).read_bytes()).hexdigest()
selected = {
    'NativeCanonicalCancelConsts': '001',
    'NativeCanonicalMiddleParameters': '002',
    'AuditCanonicalCancelConsts': '001',
}
records = {}
for module, attempt in selected.items():
    source = b/'source'/f'{module}.lean'
    receipt = b/'build'/f'{module}-{attempt}.json'
    r = json.loads(receipt.read_text())
    assert r['exit_code'] == 0
    assert r['source_sha256'] == r['source_sha256_after'] == sha(source)
    assert r['log_sha256'] == sha(r['log'])
    records[module] = dict(source=str(source), source_sha256=sha(source),
        receipt=str(receipt), receipt_sha256=sha(receipt), log=r['log'],
        log_sha256=r['log_sha256'], exit_code=0, seconds=r['seconds'])
assert set(selected) == {p.stem for p in (b/'source').glob('*.lean')}
audit_log = Path(records['AuditCanonicalCancelConsts']['log']).read_text()
counts = {}
for line in audit_log.splitlines():
    if line.startswith('MODULE\t'):
        _, module, count = line.split('\t')
        counts[module] = int(count)
assert set(counts) == {'NativeCanonicalCancelConsts','NativeCanonicalMiddleParameters'}
assert all(counts.values())
total = sum(counts.values())
assert f'COUNT\t{total}' in audit_log
assert 'STD3\t#[propext, Classical.choice, Quot.sound]' in audit_log
status = f'AUTHOR_COMPILED_ALL{total}_STD3_SAFETY_PASS'
deps = json.loads((b/'DEPENDENCY_SOURCES.json').read_text())
for path, data in deps['sources'].items():
    assert sha(path) == data['sha256'], f'Changed dependency source: {path}'
    assert sha(data['object']) == data['object_sha256'], f'Changed dependency object: {path}'

exact = '\n'.join(line for line in audit_log.splitlines()
    if not line.startswith(('AUDIT\t','MODULE\t','COUNT\t','STD3\t'))).strip()
(b/'exact-types.txt').write_text('Actual official Lean 4.35.0 #check and #print axioms output.\n'
    'Selected receipt: build/AuditCanonicalCancelConsts-001.json\n\n'+exact+'\n')
sources = {str(b/'source'/f'{m}.lean'): sha(b/'source'/f'{m}.lean') for m in selected}
(b/'SOURCE_HASHES.json').write_text(json.dumps(sources,indent=2)+'\n')
result = dict(status=status, proof_commit=None, human_expert='NOT_REVIEWED',
    independent_semantic_review='PENDING', original_theorem='NOT_COMPLETE',
    owned_count=total, owned_modules=counts,
    allowed_axioms=['propext','Classical.choice','Quot.sound'],
    safety='PASS all private/generated; no owned axiom/unsafe/partial/implementedBy',
    records=records,
    terminal_theorem='Poincare4D.NativeRelativeCriticalSwap.CanonicalCancelConsts.exists_canonical_full_cancel_consts',
    produced_type='Nonempty (CanonicalFullCancelConsts D F hp hq epsilon)',
    record_fields=['cone : CanonicalBufferCone D F hp hq epsilon',
        'consts : NativeFullCancelConsts cone.data cone.sigma epsilon'],
    companion_theorem='Poincare4D.NativeRelativeCriticalSwap.CanonicalCancelConsts.exists_canonical_full_cancel_parameters',
    original_inputs_only=['same actual D with literal crit={p,q}',
        'same actual RelativeGradientFlow F','hp/hq','smooth original g','epsilon>0',
        'nativeGoodPairAt epsilon','all original r0^2<2epsilon and 8epsilon<rm^2',
        'g p+2epsilon<g q'],
    internally_produced=['canonical buffer cone including actual flow entry, arm, unit axis and sign',
        'complete actual hdB and strict normalized hcone constants',
        'actual NativeMiddleField.Parameters on the same data and widths'],
    extra_axisdata_entry_orientation_hdB_hcone_regular_domain_or_success_input=False,
    remaining_raw_condition=None,
    discharged_full_consts_conditions=['2gamma<3epsilon','3epsilon<rmp^2',
        'gp+r0p^2/2<lo','whole lo/hi regular-flow-domain containment',
        'c2 in original strip','c2<hi'],
    middle_parameter_values=dict(nu='cone.data.nu',eta='bufferEta',
        c1='gp+cone.data.gamma',c2='gq-cone.data.nu',delta='consts.delta',
        deltaPrime='consts.deltaPrime',sigma='cone.sigma',lam='1/(nu-eta)+1'),
    additional_proved=['nu-eta>0','1/(nu-eta)<lam','lam>0'],
    dependency_evidence=deps,
    no_git_state_ui_foreign_mutations=True, old_math_recompiled=False,
    not_proved=['complete cancellation field','0/1 cancellation','Whitney/DET',
        'global product','Casson standardness','original Freedman theorem'])
(b/'RESULT.json').write_text(json.dumps(result,indent=2,ensure_ascii=False)+'\n')

report = f'''# Canonical full native cancellation constants

**{status}.** The original quantitative native good pair now internally produces canonical actual data and complete cancellation constants. The same output also supplies the existing actual middle-field parameters. Independent semantic review: **PENDING**. Human expert: **NOT_REVIEWED**. Original theorem: **NOT_COMPLETE**. No proof commit or Git operation is claimed.

## Exact input and output

The principal theorem is [exists_canonical_full_cancel_consts]({b}/source/NativeCanonicalCancelConsts.lean:39), in namespace `Poincare4D.NativeRelativeCriticalSwap.CanonicalCancelConsts`. Its compiler-printed full type is in [exact-types.txt]({b}/exact-types.txt).

It takes the existing native capped-cylinder manifold context, the same `D : GradientLikeStrip fiveModel g a b {{p,q}}`, `F : RelativeGradientFlow D`, hp/hq, smooth original g, ε>0, `F.nativeGoodPairAt ε p q hp hq`, `∀ r hr, r₀(r)²<2ε ∧ 8ε<rm(r)²`, and `g p+2ε<g q`. The actual Hausdorff context is retained. It returns `Nonempty (CanonicalFullCancelConsts D F hp hq ε)`.

The [record]({b}/source/NativeCanonicalCancelConsts.lean:32) contains `cone : CanonicalBufferCone D F hp hq ε` and `consts : NativeFullCancelConsts cone.data cone.σ ε`. The latter is Claude's actual full record, including δ, δ′, τ positivity, 2δ<δ′, δ′²<ε, τ²≤1/4, 4δ²<ε, the whole actual oriented p-ball hdB estimate, and the strict normalized hcone implication. These estimates concern exactly the same original D/F, p/q charts, internally selected entry/arm/axis/sign and fixed DS185 annuli. No new replacement flow, chart or successful geometry is introduced.

There is no external AxisData, flow-entry, arm/orientation, derivative, hdB, hcone, regular-domain or additional successful-data premise. The original nontrivial good-pair and quantitative chart/gap hypotheses remain explicit. No necessary raw condition is left unproved in this specialization.

## Closing the actual full-constants interface

The new proof first calls the frozen `CancelBufferCone.exists_canonical_buffer_cone` internally. Thus C is an output, rather than an input supplied by a caller. This retains ν=ε₂, γ=ε₁, `ρA=sqrt(2ε₁−η/2)`, `ρB=sqrt(2ε₁+η/2)`, lo=c₁−η and hi=c₂+η, where ε₁=(rp²/2+ε)/2, ε₂=(rq²/2+ε)/2 and η=min(ε₁−rp²/2,ε₂−rq²/2)/2.

The proof then calls the real DS184 `nativeCancellationBuffers` theorem on the same original inputs. Its `eps_left` gives γ<ε and hence 2γ<3ε; the original 8ε<rmp² gives 3ε<rmp². Its literal `level_left` becomes `gp+rp²/2<C.data.lo`. Rewriting C's exported fixed equalities identifies its whole lo/hi window with DS184's actual window. Open-window membership is weakened to closed-window membership and passed directly to `buf.tube_flow_domain`, proving the requested regular-flow-domain containment. DS184's actual strip bounds, c₁<c₂ and η>0 give c₂∈(a,b) and c₂<hi. These are raw numeric/domain deductions, with no successful hdB or hcone assumed.

[The final call]({b}/source/NativeCanonicalCancelConsts.lean:67) is to Claude's proved `FullCancelConsts.nativeFullCancelConstsTarget_holds` with exactly those deductions and C's internally proved sign/forward-arm facts. Its hdB and constants proof is reused, not duplicated. The reference interface is `Cancellation/Setup/CancelField.lean:1073–1089` and its existence constructor at 2726–2759; the new sources do not import or rebuild that reference bank.

## Actual middle-field parameters

[CanonicalFullCancelConsts.middleParameters]({b}/source/NativeCanonicalMiddleParameters.lean:36) constructs the existing `NativeMiddleField.Parameters D F hq` with literal values ν=C.cone.data.ν, η=bufferEta, c₁=gp+C.cone.data.γ, c₂=gq−C.cone.data.ν, δ=C.consts.δ, δ′=C.consts.δ′, σ=C.cone.σ and lam=1/(ν−η)+1. The [values theorem]({b}/source/NativeCanonicalMiddleParameters.lean:71) proves all eight equalities by reflexivity.

All record obligations are discharged: δ and its width relation are the actual full constants, index/sign/level data are C's actual fields, and DS184 supplies η positivity, strip membership and the same whole-window regular domain. For hwidth, δ′²<ε and ν<ε give `2δ′²+2ν<4ε<8ε<rmq²`, using the original q-chart inequality. DS184's `eta_right` proves ν−η>0. The companion lemmas prove 1/(ν−η)<lam and lam>0.

[exists_canonical_full_cancel_parameters]({b}/source/NativeCanonicalMiddleParameters.lean:102) takes only the same original inputs and internally returns both canonical full constants C and actual middle parameters M, together with all eight value equalities. The helper taking C is accompanied by this original-input producer; C is not an external certificate in the terminal existence statement.

## Actual verification and provenance

Official Lean 4.35.0 executable, commit `eb6cafb7290e8bd5f2937522d8d804f58f02bafc`. `NativeCanonicalCancelConsts-001` actually exits0 ({records['NativeCanonicalCancelConsts']['seconds']:.3f}s). `NativeCanonicalMiddleParameters-002` actually exits0 ({records['NativeCanonicalMiddleParameters']['seconds']:.3f}s). Both successful mathematical logs are empty. The earlier middle-parameters attempt001 had a binder-parenthesis syntax error; its receipt, full log and exact attempted source are preserved.

`AuditCanonicalCancelConsts-001` actually exits0 ({records['AuditCanonicalCancelConsts']['seconds']:.3f}s). It audits only the two new mathematical modules: {counts['NativeCanonicalCancelConsts']} and {counts['NativeCanonicalMiddleParameters']} declarations, **all {total} including private/generated declarations**. Every transitive axiom dependency lies in `propext`, `Classical.choice`, `Quot.sound`; every owned declaration passes the no axiom/unsafe/partial/implementedBy checks. Both terminal existence statements and the middle-parameters definition have compiler-printed standard-three axiom lists. No old mathematical module, foundation or reference bank was rebuilt.

[DEPENDENCY_SOURCES.json]({b}/DEPENDENCY_SOURCES.json) binds the five targeted supplier source hashes and object hashes. The four selected supplier compiler receipts checked here are actual exit0 and match their current sources. Parent-supplied Claude proof identity `d7710c64a6eaa5feb0ea56398e128eb1892b4fe6` and handoff prefix `7ca952974` are recorded as supplied identities; no independent Git commit-to-blob claim is made. The prior frozen canonical-buffer-cone READY is hash-bound. All old frozen and foreign sources remain unchanged.

## Scope left open

This completes the requested original-good-pair to full-constants specialization and actual middle-parameters assembly. It does not construct or prove the complete cancellation field, its required nonzero/flow conclusions, 0/1 cancellation, Whitney/DET, a global product, Casson standardness or the original Freedman theorem. Independent semantic review and human expert review remain pending as marked above.
'''
(b/'REPORT.md').write_text(report)
files = {str(p.relative_to(b)):sha(p) for p in sorted(b.rglob('*')) if p.is_file()
    and 'objects' not in p.relative_to(b).parts
    and p.name not in {'READY_FOR_ROOT.json','READY_FOR_COMMIT.json'}}
objects = {str(p.relative_to(b)):sha(p) for p in sorted((b/'objects').glob('*')) if p.is_file()}
ready = dict(status=status,scope=str(b),proof_commit=None,human_expert='NOT_REVIEWED',
    independent_semantic_review='PENDING',original_theorem='NOT_COMPLETE',owned_count=total,
    owned_modules=counts,files=files,object_sha256=objects,
    selected_receipts={m:records[m]['receipt'] for m in selected},
    dependency_source_sha256={p:d['sha256'] for p,d in deps['sources'].items()},
    only_new_owned_audited=True,no_git_state_ui_foreign_mutations=True,
    manifest_self_files_excluded=['READY_FOR_ROOT.json','READY_FOR_COMMIT.json'],
    created_at=datetime.datetime.now(datetime.timezone.utc).isoformat())
encoded=json.dumps(ready,indent=2,ensure_ascii=False)+'\n'
(b/'READY_FOR_ROOT.json').write_text(encoded)
(b/'READY_FOR_COMMIT.json').write_text(encoded)
for path, digest in files.items(): assert sha(b/path)==digest
print(json.dumps(dict(status=status,owned_modules=counts,scope=str(b),
    files=len(files),ready_sha256=sha(b/'READY_FOR_ROOT.json'),
    source_sha256=sources),indent=2))
