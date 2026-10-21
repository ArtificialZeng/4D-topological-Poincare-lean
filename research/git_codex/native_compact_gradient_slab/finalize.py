from pathlib import Path
import datetime, hashlib, json

b = Path(__file__).resolve().parent
sha = lambda p: hashlib.sha256(Path(p).read_bytes()).hexdigest()
selected = {'NativeCompactGradientSlab':'002','AuditCompactGradientSlab':'001'}
records = {}
for module, attempt in selected.items():
    source = b/'source'/f'{module}.lean'
    receipt = b/'build'/f'{module}-{attempt}.json'
    data = json.loads(receipt.read_text())
    assert data['exit_code'] == 0
    assert data['source_sha256'] == data['source_sha256_after'] == sha(source)
    assert data['log_sha256'] == sha(data['log'])
    records[module] = dict(source=str(source),source_sha256=sha(source),
        receipt=str(receipt),receipt_sha256=sha(receipt),log=data['log'],
        log_sha256=data['log_sha256'],exit_code=0,seconds=data['seconds'])
assert set(selected) == {p.stem for p in (b/'source').glob('*.lean')}
audit = Path(records['AuditCompactGradientSlab']['log']).read_text()
count = int(next(line.split('\t')[1] for line in audit.splitlines() if line.startswith('COUNT\t')))
seed_count = int(next(line.split('\t')[1] for line in audit.splitlines() if line.startswith('SEED_COUNT\t')))
assert count > 0 and seed_count == 2
assert f'MODULE\tNativeCompactGradientSlab\t{count}' in audit
assert 'STD3\t#[propext, Classical.choice, Quot.sound]' in audit
assert audit.count('SEED_AUDIT\t') == seed_count
deps = json.loads((b/'DEPENDENCY_SOURCES.json').read_text())
assert sha(deps['assembly']['source']) == deps['assembly']['source_sha256']
assert sha(deps['assembly']['object']) == deps['assembly']['object_sha256']
assert sha(deps['original_structure']['source']) == deps['original_structure']['source_sha256']
exact = '\n'.join(line for line in audit.splitlines()
    if not line.startswith(('AUDIT\t','SEED_AUDIT\t','MODULE\t','COUNT\t','SEED_COUNT\t','STD3\t'))).strip()
(b/'exact-types.txt').write_text('Actual official Lean4.35 #check and #print axioms output.\n'
    'Selected gate: build/AuditCompactGradientSlab-001.json\n\n'+exact+'\n')
sources = {str(b/'source'/f'{m}.lean'):sha(b/'source'/f'{m}.lean') for m in selected}
(b/'SOURCE_HASHES.json').write_text(json.dumps(sources,indent=2)+'\n')
status = f'AUTHOR_COMPILED_ALL{count}_PLUS{seed_count}_SEED_STD3_SAFETY_PASS'
result = dict(status=status,scope=str(b),proof_commit=None,independent_semantic_review='PENDING',
    human_expert='NOT_REVIEWED',original_theorem='NOT_COMPLETE',
    owned_count=count,seed_count=seed_count,all_audited_count=count+seed_count,
    allowed_axioms=['propext','Classical.choice','Quot.sound'],
    safety='All new main declarations incl private/generated plus both named seed declarations; no axiom/unsafe/partial/implementedBy',
    records=records,
    main_theorem='Poincare4D.NativeRelativeCriticalSwap.NativeCompactGradientSlab.isCompact_heightSlab',
    exact_API='isCompact_heightSlab D hg {c d} (hac : a<=c) (hdb : d<=b) : IsCompact (g preimage Icc c d)',
    generic_crit=True,manifold='same actual native capped-cylinder fiveModel',
    supplied_inputs_only=['actual original GradientLikeStrip D','global smooth original g','a<=c','d<=b'],
    weaker_API='isCompact_heightSlab_of_continuous D (hg : Continuous g) hac hdb',
    additional_compactSlab_or_properness_or_flow_or_c_le_d_or_T2_input=False,
    mechanism=['outside tsupport D.V, D.V x=0 and hence dfV=0',
        'D.neg on whole closed original strip contradicts this unless x is critical',
        'slab contained in compact tsupport D.V union finite original crit',
        'global continuity makes the slab closed, hence compact closed subset'],
    seed_consumer='same actual NativeCancelFieldAssembly.Parameters carrier and field tsupport compact, using only honest middle endpoint bounds',
    seed_endpoint_bounds_remain_explicit=['a<=middle.c1-middle.eta/2','middle.c2+middle.eta/2<=b'],
    remaining_typed_obstruction=None,dependencies=deps,
    only_new_math_compiled_and_audited=True,old_math_modified_or_rebuilt=False,
    no_git_state_ui_model_or_foreign_mutations=True,
    not_proved=['existence of original D from new weaker hypotheses','root canonical S wrapper',
        'complete cancellation or 0/1 elimination','original Freedman theorem'])
(b/'RESULT.json').write_text(json.dumps(result,indent=2)+'\n')
report = f'''# Compact actual gradient-strip height slabs

**{status}.** The requested compact-slab premise is proved from the existing original GradientLikeStrip fields. No typed obstruction remains. Independent semantic review: **PENDING**. Human expert: **NOT_REVIEWED**. Original theorem: **NOT_COMPLETE**. No proof commit or Git operation is claimed.

## Actual API

Import `NativeCompactGradientSlab` from this scope's `objects/`. Namespace: `Poincare4D.NativeRelativeCriticalSwap.NativeCompactGradientSlab`.

The requested theorem is `isCompact_heightSlab D hg hac hdb : IsCompact (g ⁻¹' Icc c d)`, with implicit real c,d, `hac : a≤c`, `hdb : d≤b`. Here D is exactly `GradientLikeStrip fiveModel g a b crit` on the actual capped-cylinder W, crit is any original finite critical set, and hg is the original global `ContMDiff fiveModel 𝓘(ℝ,ℝ) ∞ g`. There is no properness, compact-slab, flow F, c≤d, index, good-pair or T2 premise in this theorem. The empty-interval case is automatic.

The weaker `isCompact_heightSlab_of_continuous D hg hac hdb` takes only `hg : Continuous g`. `heightStrip_subset_support_union_crit D` exports the actual full-strip covering lemma. All complete compiler-printed types and terminal axioms are in [exact-types.txt]({b}/exact-types.txt).

## Why the existing actual D is sufficient

The literal structure [GradientLikeStrip](/Users/zeng/.codex/.chatgpt-projects/g-p-6ad1415d97d4819196422fe58fd19182/stable435/differential-geometry/DifferentialGeometry/Topology/Morse/Strip/Foundations/GradientLike.lean:559) has `compact : IsCompact (tsupport V)` at line563. Its `neg` at line575 is strict negativity of the actual differential along V for **every** point of `g ⁻¹' Icc a b` outside the original finite crit. This is the full closed interval, not just an open strip or an unstated smaller regular domain.

For x in that original strip, suppose x is neither in tsupport D.V nor in crit. The existing `image_eq_zero_of_notMem_tsupport` gives the actual tangent vector `D.V x=0`. Applying the real differential and the linear `NormedSpace.fromTangentSpace` then gives dfV=0; simplification directly contradicts D.neg. Therefore the original full strip is contained in `tsupport D.V ∪ (crit : Set W)`.

The first set is compact by D.compact and the second is compact because crit is finite. The target height slab is contained in the original strip by a≤c and d≤b. Global continuity makes `g ⁻¹' Icc c d` closed, so the existing compact closed-subset theorem proves its compactness. No desired compactness certificate, global properness of g, abstract substitute field or altered critical set is assumed.

The input D retains all its existing original structure hypotheses. This does not construct D from weaker Morse data or prove an arbitrary smooth height proper globally; the conclusion applies to closed height intervals inside the supplied original gradient-like strip.

## Concrete existing consumer

The gate's `CompactGradientSlabSeed.assembly_compact_seed` takes an actual `k : NativeCancelFieldAssembly.Parameters D F hp hq`, and only the honest raw bounds `a≤k.middle.c₁−k.middle.η/2` and `k.middle.c₂+k.middle.η/2≤b`. It internally calls the new theorem and passes its output to the existing actual `k.isCompact_carrier` and `k.isCompact_tsupport_field`. Both conclusions concern the **same existing** assembly carrier and field. There is no compact-slab input in this seed.

Those numeric endpoint bounds remain explicit for general raw assembly parameters, whose middle levels are independent. Root's canonical wrapper owns their elimination: DS184's `a<c₁−η`, `c₂+η<b` and η>0 imply both half-η bounds immediately. This scope does not modify or duplicate that end-to-end canonical wrapper.

## Actual compiler and audit evidence

Official Lean4.35.0, commit `eb6cafb7290e8bd5f2937522d8d804f58f02bafc`. `NativeCompactGradientSlab-002` actually exits0 ({records['NativeCompactGradientSlab']['seconds']:.3f}s), with an empty successful log. Attempt001 omitted `include D` for the compactness statements, whose conclusions do not syntactically mention D; that declaration-context error and its exact source/log/receipt are retained. The selected actual type explicitly binds D, as requested.

The single new-owned gate `AuditCompactGradientSlab-001` actually exits0 ({records['AuditCompactGradientSlab']['seconds']:.3f}s). It covers **all {count} declarations of the new mathematical module**, including its private/generated declaration, and separately checks **both {seed_count} named seed declarations** (the ordinary fiveModel manifold instance and the actual assembly consumer). All {count+seed_count} have only `propext`, `Classical.choice`, `Quot.sound` dependencies and pass the no axiom/unsafe/partial/implementedBy checks. Principal and seed terminal axiom lists are also printed. No old bank, mathematical module or repeated library inventory was rebuilt or audited.

The environment is inherited from `NativeCancelFieldAssembly`. [DEPENDENCY_SOURCES.json]({b}/DEPENDENCY_SOURCES.json) binds the exact old assembly source/object, its matching actual successful main005 receipt, and the narrowly read original GradientLike structure source and anchors. No independent Git commit-to-blob claim is made.

Only this new scope was written. No old or foreign math, Git, shared state, UI, service or model runtime was changed. The original theorem and cancellation conclusions remain incomplete; the requested local compactness premise itself is discharged.
'''
(b/'REPORT.md').write_text(report)
files = {str(p.relative_to(b)):sha(p) for p in sorted(b.rglob('*')) if p.is_file()
    and 'objects' not in p.relative_to(b).parts
    and p.name not in {'READY_FOR_ROOT.json','READY_FOR_COMMIT.json'}}
ready = dict(status=status,scope=str(b),proof_commit=None,owned_count=count,seed_count=seed_count,
    all_audited_count=count+seed_count,independent_semantic_review='PENDING',human_expert='NOT_REVIEWED',
    original_theorem='NOT_COMPLETE',files=files,
    object_sha256={str(p.relative_to(b)):sha(p) for p in sorted((b/'objects').glob('*')) if p.is_file()},
    selected_receipts={m:d['receipt'] for m,d in records.items()},
    old_math_modified_or_rebuilt=False,no_git_state_ui_model_or_foreign_mutations=True,
    manifest_self_files_excluded=['READY_FOR_ROOT.json','READY_FOR_COMMIT.json'],
    created_at=datetime.datetime.now(datetime.timezone.utc).isoformat())
encoded=json.dumps(ready,indent=2)+'\n'
(b/'READY_FOR_ROOT.json').write_text(encoded)
(b/'READY_FOR_COMMIT.json').write_text(encoded)
for path,digest in files.items():assert sha(b/path)==digest
print(json.dumps(dict(status=status,scope=str(b),owned_count=count,seed_count=seed_count,
    files=len(files),ready_sha256=sha(b/'READY_FOR_ROOT.json'),sources=sources),indent=2))
