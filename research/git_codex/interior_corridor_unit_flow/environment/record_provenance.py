#!/usr/bin/env python3
"""Record actual interior-corridor proofs, honest application gap and manifest."""
import datetime
import hashlib
import json
import pathlib
import re

root = pathlib.Path(__file__).resolve().parent.parent
worktree = root.parents[2]
sha = lambda p: hashlib.sha256(p.read_bytes()).hexdigest()
write = lambda p, d: p.write_text(json.dumps(d, indent=2, ensure_ascii=False) + '\n')
v = json.loads((root / 'build/verification.json').read_text())
assert v['status'] == 'PASS' and v['owned_declaration_count'] == 83
r = v['current_successful_receipts']
task_id = 'CX-CODEX1-INTERIOR-CORRIDOR-UNIT-FLOW'
task_dir = pathlib.Path('/Users/zeng/Lean4D-worktrees/integration/coord/lead/tasks') / task_id
bindings = json.loads((root / 'environment/supplier_bindings.json').read_text())
status = 'TRUE_RAW_INTERIOR_UNIT_FIELD_COMPLETE_FLOW_UNIFORM_TIME_PROVED; ALL83_STD3_SAFETY_PASS'
theorems = {
    'field': 'Poincare4D.InteriorCorridorField.interiorCorridorUnitFieldTarget_holds',
    'complete_flow': 'Poincare4D.InteriorCorridorFlow.exists_complete_corridor_flow',
    'open_end_stationarity': 'Poincare4D.InteriorCorridorFlow.fixed_on_endOpen',
    'uniform_tube': 'Poincare4D.InteriorCorridorUniform.exists_uniform_time_tube',
    'final': 'Poincare4D.InteriorCorridorUniform.interiorCorridorUnitFlowTarget_holds',
    'expanded_original': 'Poincare4D.InteriorCorridorConsumers.expanded_original_corridor_consumer',
}
gap_type = '''-- Same W := CappedCylinder (U : Set P).
-- Y : (x : W) -> TangentSpace nativeModel x is the FUTURE field
-- agreeing with the selected ORIGINAL Morse-chart model pushes.
-- Psi : Real -> W -> W is its ACTUAL complete flow,
-- with hPsi : forall x, IsMIntegralCurve (fun t => Psi t x) Y.
-- Sigma is the chosen original transverse connector section,
-- C the protected compact corridor including retained model collars,
-- L the designated old model collar or actual lower-level target.
forall x : W, x ∈ Sigma -> exists tau : Real, 0 < tau ∧
  (forall s ∈ Icc 0 tau, Psi s x ∈ C) ∧
  Psi tau x ∈ L ∧
  (forall s ∈ Ico 0 tau, Psi s x ∉ L)'''
# Store an actual Lean notation version as well as the explanatory ASCII form.
gap_lean = '''∀ x : CappedCylinder (U : Set P), x ∈ Σ → ∃ τ : ℝ, 0 < τ ∧
  (∀ s ∈ Icc 0 τ, Ψ s x ∈ C) ∧ Ψ τ x ∈ L ∧
  (∀ s ∈ Ico 0 τ, Ψ s x ∉ L)'''
outside = ['protected prescribed long passage/finite hitting with retained original model charts',
           'global relative low/high cancellation and scheduling', 'Whitney/DET/M3',
           'remaining smooth-input, SAME-W proper product and original Poincare theorem']
p = root / 'TARGET_FREEZE.json'
d = json.loads(p.read_text())
assert d['source_sha256'] == sha(root / 'source/InteriorCorridorTarget.lean') == v['frozen_targets']['InteriorCorridorTarget']
d.setdefault('original_pre_proof_freeze_status', d['status'])
d.update({'status': status, 'remaining_gap_for_frozen_targets': None, 'temporary_core_hypotheses': [],
          'current_successful_receipts': r, 'all_owned_gate_receipt': r['AuditCorridor']['receipt'], 'commit_sha': None})
write(p, d)
for num in ['01', '02', '03']:
    p = root / ('CHECKPOINT' + num + '.json')
    d = json.loads(p.read_text())
    d.setdefault('original_author_checkpoint_status', d['status'])
    d.update({'status': 'ACTUAL_CHECKPOINT' + num + '_PROVED; ALL83_STD3_SAFETY_PASS',
              'expanded_consumer_receipt': r['InteriorCorridorConsumers']['receipt'],
              'all_owned_gate_receipt': r['AuditCorridor']['receipt'],
              'remaining_gap_for_checkpoint': None, 'temporary_core_hypotheses': [], 'commit_sha': None})
    write(p, d)
imports = {p.stem: re.findall(r'^import\s+(\S+)', p.read_text(), re.M)
           for p in sorted((root / 'source').glob('*.lean'))}
originals = [
    (task_dir / 'TASK.md', 'Exact root contract, read first'),
    (task_dir / 'SOURCE_ANALYSIS.md', 'Named true APIs; not present at first read, read when supplied during this run'),
    (worktree / 'research/git_codex/native_local_rate_normalization/source/NativeLocalRateCutoff.lean', 'Sealed compact finite-bump cutoff, directly used twice for a real compact buffer/open unit room'),
    (worktree / 'research/git_codex/actual_global_spatial_family_field/NativeSpatialFieldAssembly.lean', 'Actual native interior local right inverse and constrained spatial partition, directly reused'),
    (worktree / 'research/git_codex/actual_regular_level_smooth_transport/NativeSmoothRegularFlow.lean', 'Actual complete smooth native family with uniqueness-derived stationarity'),
    (worktree / 'research/git_codex/native_relative_critical_swap/NativeFieldModelTransport.lean', 'Same-W native/five field transport and actual derivative identity'),
    (worktree / 'research/git_codex/native_relative_critical_swap/NativeGradientFlowModel.lean', 'Same-W native/five integral-curve and joint-smooth-flow transport'),
    (worktree / 'research/git_codex/native_relative_critical_swap/NativeRelativeGradientFlow.lean', 'Existing full-strip consumer and actual native complete-flow pattern, not instantiated with a false corridor strip'),
    (worktree / 'research/git_codex/native_pair_restriction/source/NativePairRestrictionCancel.lean', 'Existing exact cancellation still consumes genuine GradientLikeStrip and actual good pair'),
    (pathlib.Path('/Users/zeng/Lean4D-worktrees/claude/research/git_claude/native_bridge_producer/NativeBridgeProducer.lean'), 'Read-only exact bounded-path bridge consumer: actual D, tangency, chart interiority, injective/index-ordered heights and real bounded path'),
    (pathlib.Path('/Users/zeng/Lean4D-worktrees/codex-desk/research/git_codex/native_handle_next_leaf/REPORT.md'), 'Named bounded next-interface diagnosis; no independent proof claim copied from it'),
]
for p, _ in originals:
    assert p.is_file(), p
rows = []
for module in ['InteriorCorridorTarget', 'InteriorCorridorField', 'InteriorCorridorFlow',
               'InteriorCorridorUniform', 'InteriorCorridorConsumers', 'AuditCorridor']:
    p = pathlib.Path(r[module]['receipt'])
    rows.append(f'| {module} | [build/{p.name}]({p}) | 0 |')
fence = chr(96) * 3
report = f'''# {task_id} — actual local flow leaf complete

The exact raw field and uniform complete-flow targets are proved on SAME W=CappedCylinder U with the actual nativeModel/fiveModel. Inputs are only literal OriginalMorseData U g f₀ f₁, compact K, prescribed open O containing K, and actual native interiority/noncriticality at every point of O. The output contains a genuinely smooth compactly supported native vector field V, an actual complete smooth native/five flow F, an OPEN N with K⊆N⊆O and dg(V)=1 on N, and ONE T>0 valid for every x∈K and both signs of time. The WHOLE intermediate orbit interval stays in N and g(F t x)=g x+t for |t|≤T.

V has compact topological support inside O and is zero on an OPEN neighbourhood of BOTH complete physical ends. The actual complete-flow stationarity theorem proves that every point of this whole open end room is fixed for every real time. Completeness, actual manifold derivative equations, joint smooth/continuous action and end fixing are constructed outputs; no desired vector field, flow, strip or successful trajectory is an input. Empty K is allowed throughout.

This is the local flow producer requested by the contract. Protected prescribed LONG passage/finite hitting remains an honest application gap below; no global cancellation or low-index removal is claimed.

## Frozen raw targets and real checkpoints

Target002 compiled and froze both exact raw targets before any proof-module build. The source remains byte-identical. CHECKPOINT01/02/03.json bind actual field, complete-flow and uniform-height proof checkpoints, continued without ordinary review wait. Field003, Flow002 and Uniform001 are the current accepted mathematical receipts.

The field proof first uses the sealed finite compact cutoff to produce β=1 on K with compact tsupport β⊆O. At each point of K, continuity gives an OPEN nonzero neighbourhood for β, contained in tsupport β. Thus K⊆interior B for the ACTUAL compact buffer B=tsupport β. The proof does not infer openness of the level set β=1.

For H(x,s)=g(x) on B×{{0}}, the existing native interior local right-inverse supplier gives the exact local field data point by point, and the existing constrained partition constructs an actual smooth seed Y with dg(Y)=−1 on B. Sigma compactness needed by that partition is derived internally from D₀.sublevels. No entire-height-band end regularity is requested: every point of the compact joint set is genuinely interior, so the native interior supplier is used DIRECTLY.

A SECOND sealed cutoff φ is one on B with compact support inside O. V=−φ•Y then has dg(V)=1 on N=interior B, actual compact support in O and an open zero-field room about both full physical ends. Native and five-model unit equations are both proved through the actual derivative/model-change identities. The native tangent model is Euclidean4 × EuclideanSpace ℝ (Fin 1), matching the real half-space model; an unrelated Euclidean derivative is not substituted.

The actual V is tangent to both ends because it is zero on their open room. The existing capped-native compact-field completeness supplier and global joint-C∞ supplier construct F. Native and five integral-curve laws, initial/addition laws, joint smoothness and continuity are actual outputs on the SAME point function. The supplier's proved uniqueness-derived stationarity outside tsupport V fixes every end point for ALL real times. No reference Boundaryless-W flow accessor is used.

Compact K, joint continuity of F and open N containing F(0,K)=K give an actual product time tube: the compact-uniform neighbourhood theorem produces δ>0, and T=δ/2 gives closed |s|≤T containment for ALL x∈K. A real order lemma places every s∈uIcc 0 t inside the same absolute-time bound. The actual native manifold chain rule gives derivative 1 along this WHOLE orbit interval; the fundamental theorem of calculus proves g(F t x)=g x+t, for positive and negative t. K or N is not asserted invariant for all time.

The exact raw field/full-flow consumers and an expanded ORIGINAL-input consumer compile. The latter exposes the actual vector and point functions, both model equations/integral laws, complete smooth continuous action, compact prescribed support, one open whole-end zero/fixed room, ONE uniform time, whole intermediate confinement and the literal original-g height formula.

## Official435 receipts and safety

| Module | Current source-bound receipt | Exit |
|---|---|---|
{chr(10).join(rows)}

Compiler: {v['official_compiler']['version_output']}. All {v['owned_declaration_count']} declarations across {v['owned_module_count']} modules pass the all-owned gate, including {v['private_declaration_count']} private and {v['internal_detail_declaration_count']} internal/generated declarations (overlapping subsets). Every transitive axiom dependency is standard propext/Classical.choice/Quot.sound; owned axioms, unsafe/partial declarations and implementedBy overrides are rejected.

build/verification.json checks all {v['compiler_attempts_checked']} actual bounded attempts, immutable snapshots/logs/environment hashes, the Target002 freeze and target-before-proof chronology, all current source/object hashes, exact consumer/module coverage and selected read-only supplier provenance. autoImplicit=false, finite heartbeats and a 240-second timeout are enforced. All {len(v['failure_receipts'])} failures remain with original source snapshots/logs: Target001 (missing namespace for the actual five-model names); Field001/002 (record layout and explicit native tangent-bundle model for scalar multiplication); Flow001 (record layout). Current sources have later exit-0 receipts. Harmless unused-variable/style lints remain. The first final metadata check also caught a mechanical template count65 instead of83; its original script snapshot, observed traceback and separate non-compiler record are preserved as build/PACKET_CHECK-001.*. The corrected final check passes; no Lean source changed.

Seven selected suppliers have source-matching actual exit-0 receipts. Legacy formats may omit historical object/log/snapshot hashes, which are not invented. The selected CappedNativeCompleteness object is inherited and has no matching current-source/selected-object receipt in its old bank; its actual object hash and named source reference are recorded as an explicit binding limit. The actual completeness interface is directly consumed, and all imported axiom consequences are checked by the new proof gate. No predecessor or foreign source was rebuilt or edited.

## First genuine remaining corridor condition — OPEN, not a Final hypothesis

The exact old native bridge producer still starts with a genuine global GradientLikeStrip D and end tangency/chart-interiority/injective/index-ordered-height inputs; its original geometric path condition is γ:Path p₀ q with g(q)≤a and ∀t,g(γ(t))≤b. The existing original strip constructor still requires BOTH original end functions noncritical throughout the WHOLE numerical band [a,b]. This new local field does not fabricate such a D. It has rate +1 only on N and is zero elsewhere near ends, and it has not been glued to the selected old model fields. The native pair-restriction/local-rate cancellation consumers still require that genuine strip and actual good pair.

After retaining the original selected chart-model pushes and constructing a genuine protected connector, the first substantive LOCAL dynamical obligation is whole-orbit confinement UNTIL finite first hitting of the designated old collar/lower target. With SAME W, Y the future actual native glued field, Ψ its actual complete flow (∀x,IsMIntegralCurve (fun t=>Ψ t x) Y), Σ the specified original transverse connector section, C the protected compact corridor including retained model collars, and L the designated old collar/lower target, its full pointwise Lean type is:

{fence}lean
{gap_lean}
{fence}

Here Σ,C,L have type Set (CappedCylinder (U:Set P)) and Ψ has type ℝ→CappedCylinder (U:Set P)→CappedCylinder (U:Set P). For a selected old p-chart/rm one actual collar target can be written (D.chart p hp).χ '' {{y | morseNorm 5 y < D.rm p hp}}; a lower target is {{x | g x≤a}}. These sets must come from the intended original geometric construction, not arbitrary desired-success inputs. The displayed obligation is a precise UNPROVED next local interface, not an existing named theorem or a raw premise added to this packet. For descending use of the present positive background, replace Ψ s x by F.flow (-s) x; the raw theorem gives only its |s|≤T instance for x∈K, not a prescribed long hitting time.

No supplied original path/collar data in this contract establishes that confinement/finite hitting condition or the required model-field gluing. A continuous bounded path need not be g-monotone or an orbit of the new field. Therefore no protected long-tube consumer is claimed closed and no cancellation source is refactored. Already proved actual topological attachment, countable same-W decomposition and native bridge are not redone.

The remaining DAG is actual original protected connector/model gluing → long passage/finite hitting and its regularity → local arm/classifier/cancellation interface → global relative low/high cancellation and proper scheduling → Whitney/DET/M3/marked middle geometry → SAME-W product/Poincare. The remaining original smooth-input hypothesis is not removed here. Global index ordering, cancellation or a proper product are not consequences of this short-time field leaf.

## Handoff

No Core input or proof gap remains for the frozen raw field/flow targets. The long protected passage gap above is recorded separately. All writes are confined to interior_corridor_unit_flow. No Git, models, push, foreign/integration writes or account/API/billing changes occurred. The root contract and preceding host SHA are user-reported in provenance; no new commit SHA is claimed. Coordinator commits after writer completion. TARGET_FREEZE.json, CHECKPOINT01/02/03.json, PROVENANCE.json, HANDOFF_FINAL.json and ARTIFACTS.json form the packet; build/PACKET_CHECK.json verifies final manifest hashes and is not a compiler receipt.
'''
(root / 'REPORT.md').write_text(report)
result = {
    'task': task_id, 'recorded_at': datetime.datetime.now(datetime.timezone.utc).isoformat(),
    'scope': str(root), 'status': status, 'theorems': theorems,
    'target_freezes': [{'path': str(root / 'TARGET_FREEZE.json'), 'sha256': sha(root / 'TARGET_FREEZE.json')}],
    'checkpoints': [{'path': str(root / ('CHECKPOINT' + n + '.json')), 'sha256': sha(root / ('CHECKPOINT' + n + '.json'))} for n in ['01', '02', '03']],
    'raw_inputs': json.loads((root / 'TARGET_FREEZE.json').read_text())['raw_inputs'],
    'excluded_raw_inputs': json.loads((root / 'TARGET_FREEZE.json').read_text())['excluded_raw_inputs'],
    'empty_K_allowed': True, 'remaining_gap_for_frozen_targets': None, 'temporary_core_hypotheses': [],
    'remaining_application_gap': {'status': 'OPEN', 'description': outside[0], 'full_Lean_type': gap_lean,
                                  'typed_context_and_explanation': gap_type, 'not_a_raw_final_input': True},
    'outside_scope': outside, 'original_apis': [{'path': str(p), 'sha256': sha(p), 'use': use} for p, use in originals],
    'construction': 'Two actual compact cutoffs and a compact buffer; existing native interior joint-field assembly; compact positive unit field; actual native completeness/smoothness/uniqueness; compact continuous uniform tube and native FTC.',
    'imports': imports, 'supplier_binding_verification': v['supplier_binding_verification'],
    'legacy_binding_note': bindings['schema_note'], 'official_compiler': v['official_compiler'],
    'environment': {'path': str(root / 'environment/environment.json'), 'sha256': sha(root / 'environment/environment.json')},
    'build_wrapper': {'path': str(root / 'environment/build.py'), 'sha256': sha(root / 'environment/build.py'), 'timeout_seconds': 240, 'autoImplicit': False, 'finite_heartbeats': True},
    'owned_receipts': r,
    'verification': {'path': str(root / 'build/verification.json'), 'sha256': sha(root / 'build/verification.json'), 'verifier': str(root / 'environment/verify_receipts.py'), 'verifier_sha256': sha(root / 'environment/verify_receipts.py')},
    'audit_counts': {k: v[k] for k in ['owned_module_count', 'owned_declaration_count', 'private_declaration_count', 'internal_detail_declaration_count', 'module_counts']},
    'compiler_attempts_checked': v['compiler_attempts_checked'],
    'failed_compiler_receipts': [{'path': p, 'sha256': sha(pathlib.Path(p))} for p in v['failure_receipts']],
    'packet_metadata_check_failure': {'path': str(root / 'build/PACKET_CHECK-001.json'), 'sha256': sha(root / 'build/PACKET_CHECK-001.json')},
    'upstream_commits_user_reported': bindings['host_commits_user_reported'], 'commit_sha': None,
    'commit_policy': 'No Git; coordinator commits. Actual consecutive checkpoints completed without ordinary review wait.',
    'no_models_or_push_or_foreign_writes': True,
    'report': {'path': str(root / 'REPORT.md'), 'sha256': sha(root / 'REPORT.md')},
}
write(root / 'PROVENANCE.json', result)
handoff = {k: result[k] for k in ['task', 'scope', 'status', 'theorems', 'target_freezes', 'checkpoints',
           'raw_inputs', 'excluded_raw_inputs', 'empty_K_allowed', 'remaining_gap_for_frozen_targets',
           'temporary_core_hypotheses', 'remaining_application_gap', 'outside_scope', 'owned_receipts',
           'verification', 'audit_counts', 'legacy_binding_note', 'commit_sha', 'commit_policy', 'report']}
handoff.update({'provenance': {'path': str(root / 'PROVENANCE.json'), 'sha256': sha(root / 'PROVENANCE.json')},
                'final_manifest': str(root / 'ARTIFACTS.json')})
write(root / 'HANDOFF_FINAL.json', handoff)
excluded_paths = {root / 'ARTIFACTS.json', root / 'build/PACKET_CHECK.json'}
files = sorted(p for p in root.rglob('*') if p.is_file() and 'objects' not in p.relative_to(root).parts
               and '__pycache__' not in p.parts and p not in excluded_paths)
manifest = {
    'task': task_id, 'scope': str(root), 'status': status, 'commit_sha': None, 'no_git_used': True,
    'commit_paths': sorted(str(p.relative_to(worktree)) for p in set(files) | excluded_paths),
    'files': [{'path': str(p.relative_to(worktree)), 'sha256': sha(p)} for p in files],
    'unhashed_self_and_generated_check_paths': sorted(str(p.relative_to(worktree)) for p in excluded_paths),
    'objects_not_requested_for_commit': [{'path': str(p), 'sha256': sha(p)} for p in sorted((root / 'objects').glob('*.olean'))],
    'remaining_gap_for_frozen_targets': None, 'temporary_core_hypotheses': [],
    'remaining_application_gap': result['remaining_application_gap'], 'outside_scope': outside,
}
write(root / 'ARTIFACTS.json', manifest)
print('Actual corridor field/complete-flow/uniform-time packet, honest passage gap, handoff and manifest recorded.')
