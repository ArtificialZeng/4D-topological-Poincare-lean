#!/usr/bin/env python3
"""Record exact product proof, immutable receipts and honest remaining DAG."""
import datetime, hashlib, json, pathlib, re
root = pathlib.Path(__file__).resolve().parent.parent
worktree = root.parents[2]
sha = lambda p: hashlib.sha256(p.read_bytes()).hexdigest()
write = lambda p, d: p.write_text(json.dumps(d, indent=2, ensure_ascii=False) + '\n')
v = json.loads((root/'build/verification.json').read_text())
assert v['status'] == 'PASS'
r = v['current_successful_receipts']
task = 'CX-CODEX1-ACTUAL-INTERIOR-LEVEL-PRODUCT'
contract = pathlib.Path('/Users/zeng/Lean4D-worktrees/integration/coord/lead/tasks')/task/'TASK.md'
status = f"TRUE_RAW_ACTUAL_INTERIOR_LEVEL_PRODUCT_PROVED; ALL{v['owned_declaration_count']}_STD3_SAFETY_PASS"
refs = lambda p: {'path': str(p), 'sha256': sha(p)}
freeze = json.loads((root/'TARGET_FREEZE.json').read_text())
assert freeze['source_sha256'] == sha(root/'source/InteriorLevelTarget.lean')
freeze.setdefault('original_pre_proof_freeze_status', freeze['status'])
freeze.update(status=status, remaining_gap_for_frozen_target=None, temporary_core_hypotheses=[], current_successful_receipts=r, all_owned_gate_receipt=r['AuditInteriorLevel']['receipt'])
write(root/'TARGET_FREEZE.json', freeze)
for n in ['01','02','03']:
    p = root/f'CHECKPOINT{n}.json'
    d = json.loads(p.read_text())
    d.setdefault('original_author_checkpoint_status', d['status'])
    d.update(final_status=status, all_owned_gate_receipt=r['AuditInteriorLevel']['receipt'], expanded_consumer_receipt=r['InteriorLevelConsumers']['receipt'], remaining_gap_for_checkpoint=None)
    write(p,d)
write(root/'CHECKPOINT04.json', {'status':status, 'claims':['exact expanded original-input consumer','ambient forward/clock/backflow smoothness','all-owned private/generated std3 and safety'], 'current_successful_receipts':r, 'verification':refs(root/'build/verification.json'), 'commit_sha':None})
theorems = {
    'final':'Poincare4D.InteriorLevelMain.actualInteriorLevelProductTarget_holds',
    'compact_time_room_open':'Poincare4D.InteriorLevelRoom.open_centralRoom',
    'original_height_on_room':'Poincare4D.InteriorLevelRoom.height_on_room',
    'explicit_homeomorphism':'Poincare4D.InteriorLevelMain.product_of_uniform',
    'exact_consumer':'Poincare4D.InteriorLevelConsumers.exact_raw_product_target',
    'expanded_original_consumer':'Poincare4D.InteriorLevelConsumers.expanded_original_level_product_consumer',
    'ambient_backflow_smooth':'Poincare4D.InteriorLevelSmooth.ambient_backflow_smooth',
}
gap_lean = '''∀ x : CappedCylinder (U : Set P), x ∈ Σ → ∃ t : ℝ, 0 < t ∧
  (∀ s ∈ Icc 0 t, Ψ s x ∈ C) ∧ Ψ t x ∈ L ∧
  (∀ s ∈ Ico 0 t, Ψ s x ∉ L)'''
gap = {'status':'OPEN', 'not_a_raw_target_input':True,
       'description':'Retain the actual selected old model pushes while assembling a protected original connector; prove whole-orbit confinement to its protected corridor until finite first hitting of the prescribed old collar/lower target, with regularity needed by the intended cancellation consumer.',
       'typed_context':'SAME W=CappedCylinder U. Σ,C,L : Set W are the intended original connector section, protected compact corridor and prescribed old collar/lower target. Ψ : ℝ→W→W must be the actual complete flow of the future glued field agreeing with the original model pushes. These are future construction objects, not desired-success hypotheses introduced into this packet.',
       'full_Lean_type':gap_lean}
outside = ['protected original model-field retention and connector assembly', 'long corridor finite first hitting and its regularity', 'actual good-pair selection and global normalization', 'relative low/high cancellation and proper scheduling', 'Whitney framing/DET/M3', 'SAME-W global proper product and original topological Poincare theorem']
rows = '\n'.join(f"| {m} | build/{pathlib.Path(d['receipt']).name} | 0 |" for m,d in r.items())
report = f'''# Actual interior old-level product — proved

{status}. The frozen raw target is proved with no temporary Core input or missing hypothesis. The original Poincare theorem is not claimed. The contract is the user-reported root1c8d12cc6ac7597ee41f589fd3217bc214338e33; the prior unit-flow packet is host104b398a2b1a3e7ed10a2b3953311d5145344324. No Git command was used; coordinator commit is pending.

## Exact inputs and output

Inputs are SAME OriginalMorseData D₀ on SAME actual W=CappedCylinder U, compact K (empty permitted), open O containing K, actual interiority and noncriticality on O, a real old level a, and ∀x∈K,g x=a. There is no supplied successful field, flow, embedding, chart or homeomorphism; no global GradientLikeStrip, wide-band end regularity or Boundaryless W. Target001 compiled before any proof module was created, and its bytes remain frozen.

The producer internally calls the proved actual interior unit-flow theorem to obtain A,F,T. It sets V={{x | ∀s∈Icc(-T)T,F.flow s x∈A.N}} and τ=T/2. Joint continuity and compactness of the CLOSED time interval give open V; the genuine uniform stay puts K in V; time zero puts V in A.N⊆O. The existing native derivative/FTC theorem proves g(F.flow t x)=g x+t for every x∈V and |t|<τ, for positive and negative times.

The image is exactly Y={{y | |g y-a|<τ ∧ F.flow (-(g y-a)) y∈V}}. Its two conditions are open by continuity. A closed level equality is not inserted into Y. For y∈Y, put t=g y-a and z=F.flow(-t)y. The actual flow group law gives F.flow t z=y. Unit height at z proves g z=a. This DERIVES the inverse's level membership and proves Y⊆A.N⊆O. Time zero proves K⊆Y.

The actual homeomorphism has the whole source Ioo(-τ)τ × {{x:W // x∈V ∧ g x=a}} and whole target Y. Its forward value is the SAME F.flow t x; inverse time is g y-a and inverse base is F.flow (-(g y-a)) y. Both full inverse laws and both continuity proofs compile; exact height is a+t and time zero marks every central level point. The same actual produced field has compact support inside O, both native/five unit rate on A.N and a whole open end neighbourhood on which it is zero and F is fixed for ALL real times. No different physical W is used.

The exact raw consumer and the expanded original-input consumer both compile. The latter exposes literal vector/flow functions, native/five complete integral and smooth action laws, compact support, whole open-end stationarity, actual room/image set equalities, the full homeomorphism, explicit inverse formulas, both full inverse laws and continuity. The optional ambient clock, forward formula and backward point formula are genuinely C∞ on their actual ambient domains (indeed globally for these produced functions). No smooth structure or dimension-four atlas on the restricted level is asserted.

## Bounded supplier check and verification

The bounded check is recorded in environment/FLOWBOX_CHECK.md. DG PartnerBirth.exists_flowBox requires a MorseStrip/GradientLikeStrip and trajectory clearance; the planar flowbox is for ℂ. Neither has these raw inputs and the literal old-level inverse, so the explicit compact-time construction was used. No generic regular-level atlas was rebuilt.

| Module | Current source-bound receipt | Exit |
|---|---|---|
{rows}

Compiler: {v['official_compiler']['version_output']}. All {v['owned_declaration_count']} owned declarations across {v['owned_module_count']} modules pass the std3/safety gate, including {v['private_declaration_count']} private and {v['internal_detail_declaration_count']} internal/generated declarations (overlapping subsets). The audit enumerates declarations by owning module, with exporting disabled, checks every transitive axiom dependency against propext/Classical.choice/Quot.sound, and rejects owned axioms, unsafe/partial declarations and implementedBy overrides. It requires nonempty coverage of every owned module and the exact raw/expanded consumers.

build/verification.json checks all {v['compiler_attempts_checked']} actual compiler attempts, all source snapshots/log/environment hashes, frozen target-before-proof chronology, current source/object binding, audit counts and selected named suppliers. Every build uses official435, autoImplicit=false, finite heartbeats and a 240-second timeout. {len(v['failure_receipts'])} failed attempt remains intact: Main001 lacked an explicit τ<T inequality for the subset proof; its snapshot/log preserves that error and the elaborator's provisional sorryAx print. Main002 supplies the derived inequality and exits0 with std3 only. Current owned declarations contain no proof gap. Harmless unused-variable/section lints remain.

The selected prior corridor Target/Field/Flow/Uniform objects have matching current-source actual success receipts. Inherited named supplier bindings are retained and verified. The inherited CappedNativeCompleteness object still lacks a matching current-source/selected-object receipt in its old bank; its actual object hash and named source reference are recorded, without inventing historical hashes or rebuilding dependencies. All imported axiom consequences used here are checked by the new owned audit. This is not an all-dependency source rebuild.

## Honest remaining DAG

The first consumer still needs an ACTUAL protected original connector with the selected old model pushes retained, followed by whole-orbit confinement and finite first hitting of its prescribed old collar/lower target. With the typed future construction context in PROVENANCE.json, the unproved local obligation is:

```lean
{gap_lean}
```

This obligation is not a premise of the frozen Target. The product here gives short signed time coordinates for an arbitrary compact regular subset of one old level. It does not turn an arbitrary bounded path into an orbit or keep an orbit in a prescribed long corridor. Nor does it glue the background field to the selected critical-chart model pushes. After those steps, regular hitting maps and the actual basin/good-pair/cancellation consumers still have to be supplied.

The remaining DAG is protected original model-field/connector assembly → long finite hitting and regularity → actual good-pair and local cancellation interface → global relative cancellation/normalization and proper scheduling → Whitney framing/DET/M3/marked middle geometry → SAME-W global proper product → original topological Poincare. The short local product does not close those nodes.

## Handoff

TARGET_FREEZE.json, CHECKPOINT01–04.json, PROVENANCE.json, HANDOFF_FINAL.json and ARTIFACTS.json record the real checkpoints and exact source/receipt hashes. build/PACKET_CHECK.json checks the final manifest and is a metadata receipt, not a Lean compiler receipt. All new writes are confined to actual_interior_level_product. All predecessor scopes and failures remain preserved. No Git, new models, push, foreign/integration writes or account/API/billing change occurred.
'''
(root/'REPORT.md').write_text(report)
bindings = json.loads((root/'environment/supplier_bindings.json').read_text())
base = root.parent/'interior_corridor_unit_flow'
DG = pathlib.Path('/Users/zeng/.codex/.chatgpt-projects/g-p-6ad1415d97d4819196422fe58fd19182/stable435/differential-geometry/DifferentialGeometry')
apis = [contract] + [base/'source'/(m+'.lean') for m in ['InteriorCorridorTarget','InteriorCorridorUniform']] + [DG/'Topology/Morse/Handle/Partners/PartnerBirth.lean',DG/'Analysis/ODE/Flow/Planar/PlanarFlowBox.lean']
result = {
    'task':task,'scope':str(root),'status':status,'recorded_at':datetime.datetime.now(datetime.timezone.utc).isoformat(),
    'root_contract_user_reported':'1c8d12cc6ac7597ee41f589fd3217bc214338e33','prior_host_commit_user_reported':'104b398a2b1a3e7ed10a2b3953311d5145344324',
    'theorems':theorems,'target_freeze':refs(root/'TARGET_FREEZE.json'),
    'checkpoints':[refs(root/f'CHECKPOINT{n}.json') for n in ['01','02','03','04']],
    'raw_inputs':freeze['raw_inputs'],'excluded_raw_inputs':freeze['excluded_raw_inputs'],
    'empty_K_allowed':True,'remaining_gap_for_frozen_target':None,'temporary_core_hypotheses':[],
    'remaining_application_gap':gap,'outside_scope':outside,
    'construction':'Actual complete interior unit-flow supplier, open compact-time room, native FTC on that room, explicit open image and original-height/backflow inverse, actual homeomorphism on whole subtypes.',
    'named_original_apis':[refs(p) for p in apis],
    'owned_sources':[refs(p) for p in sorted((root/'source').glob('*.lean'))],
    'imports':{p.stem:re.findall(r'^import\s+(\S+)',p.read_text(),re.M)for p in sorted((root/'source').glob('*.lean'))},
    'owned_receipts':r,'official_compiler':v['official_compiler'],
    'environment':refs(root/'environment/environment.json'),'build_wrapper':refs(root/'environment/build.py'),
    'build_bounds':{'timeout_seconds':240,'autoImplicit':False,'finite_heartbeats':True},
    'verification':refs(root/'build/verification.json'),
    'audit_counts':{k:v[k]for k in ['owned_module_count','owned_declaration_count','private_declaration_count','internal_detail_declaration_count','module_counts']},
    'compiler_attempts_checked':v['compiler_attempts_checked'],'failed_compiler_receipts':[refs(pathlib.Path(p)) for p in v['failure_receipts']],
    'supplier_binding_verification':v['supplier_binding_verification'],'legacy_binding_note':bindings['schema_note'],
    'report':refs(root/'REPORT.md'),'commit_sha':None,'commit_policy':'No Git; coordinator commits; consecutive authorized checkpoints completed without ordinary review wait.',
    'no_models_or_push_or_foreign_writes':True,
}
write(root/'PROVENANCE.json',result)
handoff = {k:result[k]for k in ['task','scope','status','theorems','target_freeze','checkpoints','raw_inputs','excluded_raw_inputs','empty_K_allowed','remaining_gap_for_frozen_target','temporary_core_hypotheses','remaining_application_gap','outside_scope','owned_receipts','verification','audit_counts','report','commit_sha','commit_policy']}
handoff.update(provenance=refs(root/'PROVENANCE.json'),final_manifest=str(root/'ARTIFACTS.json'))
write(root/'HANDOFF_FINAL.json',handoff)
excluded = {root/'ARTIFACTS.json',root/'build/PACKET_CHECK.json'}
files = sorted(p for p in root.rglob('*')if p.is_file() and p not in excluded and 'objects' not in p.relative_to(root).parts and '__pycache__' not in p.parts)
manifest = {'task':task,'scope':str(root),'status':status,'commit_sha':None,'no_git_used':True,
    'commit_paths':sorted(str(p.relative_to(worktree))for p in set(files)|excluded),
    'files':[{'path':str(p.relative_to(worktree)),'sha256':sha(p)}for p in files],
    'unhashed_self_and_generated_check_paths':sorted(str(p.relative_to(worktree))for p in excluded),
    'objects_not_requested_for_commit':[refs(p)for p in sorted((root/'objects').glob('*.olean'))],
    'remaining_gap_for_frozen_target':None,'temporary_core_hypotheses':[],'remaining_application_gap':gap,'outside_scope':outside}
write(root/'ARTIFACTS.json',manifest)
print(status)
