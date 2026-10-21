#!/usr/bin/env python3
"""Record this completed scoped packet from actual compiler/audit receipts."""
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
assert v['status'] == 'PASS'
receipts = v['current_successful_receipts']
task = pathlib.Path('/Users/zeng/Lean4D-worktrees/integration/coord/lead/tasks/CX-CODEX1-NATIVE-LOCAL-RATE-NORMALIZATION/TASK.md')
bindings = json.loads((root / 'environment/supplier_bindings.json').read_text())
port = json.loads((root / 'environment/timechange_port.json').read_text())
status = 'CP1_CP2_CP3_EXACT_TARGETS_PROVED; ALL141_OWNED_STD3_SAFETY_PASS'
raw_geometry = ['a <= a1 < a2 <= b', 'selected FULL original R-prime chart images fit the new OPEN subband', 'every other original critical CENTRE avoids the new CLOSED subband']
cancel_inputs = ['original many-critical nativeGoodPairAt for selected p/q', 'epsilon > 0', 'selected original r0^2 < 2*epsilon and 8*epsilon < rm^2', 'g(p) + 2*epsilon < g(q)', 'original OriginalMorseData with the same f0/f1']
outside_scope = ['producing full selected-chart fit and centre separation from a global selection scheme', 'arbitrary/all-pair selection and same-index trajectory avoidance', 'global scheduling/normalization N', 'DET/W11, proper product, and original Poincare theorem']
no_inputs = ['other-small-ball clearance', 'desired scalar/field/pair/flow success', 'global SigmaCompactSpace on W', 'Boundaryless W']
theorems = {
    'scalar_field': 'Poincare4D.NativeRelativeCriticalSwap.NativeLocalRateField.nativeLocalRateNormalizationTarget_holds',
    'actual_flow_timechange': 'Poincare4D.NativeRelativeCriticalSwap.NativeLocalRateFlow.nativeLocalRateFlowTarget_holds',
    'cancel_original': 'Poincare4D.NativeRelativeCriticalSwap.NativeLocalRateCancel.nativeLocalRateCancelOriginalTarget_holds',
    'expanded_scalar_field': 'Poincare4D.NativeRelativeCriticalSwap.NativeLocalRateConsumers.expanded_scalar_field_consumer',
    'expanded_flow': 'Poincare4D.NativeRelativeCriticalSwap.NativeLocalRateConsumers.expanded_timechanged_flow_consumer',
    'expanded_original': 'Poincare4D.NativeRelativeCriticalSwap.NativeLocalRateConsumers.expanded_original_cancellation_consumer',
}

# Update checkpoint status only; the original frozen sources/receipts stay intact.
for filename, source, key in [
    ('TARGET_FREEZE.json', 'NativeLocalRateTarget', 'target_sha256'),
    ('FLOW_TARGET_FREEZE.json', 'NativeLocalRateFlowTarget', 'flow_target_sha256'),
]:
    path = root / filename
    d = json.loads(path.read_text())
    assert d['source_sha256'] == sha(root / 'source' / (source + '.lean')) == v[key]
    d.setdefault('original_freeze_status', d['status'])
    d.update({'status': status, 'current_successful_receipts': receipts,
              'all_owned_gate_receipt': receipts['AuditLocalRate']['receipt'],
              'remaining_gap_for_frozen_targets': None, 'temporary_core_hypotheses': [], 'commit_sha': None})
    write(path, d)
for num in ['01', '02', '03']:
    path = root / ('CHECKPOINT' + num + '.json')
    d = json.loads(path.read_text())
    d.setdefault('original_author_checkpoint_status', d['status'])
    d.update({'status': 'ACTUAL_CP' + num + '_PROVED; ALL_OWNED_STD3_SAFETY_PASS',
              'all_owned_gate_receipt': receipts['AuditLocalRate']['receipt'],
              'verification': str(root / 'build/verification.json'),
              'temporary_core_hypotheses': [], 'remaining_gap_for_frozen_targets': None})
    write(path, d)

config = json.loads((root / 'environment/environment.json').read_text())
imports = {p.stem: re.findall(r'^import\s+(\S+)', p.read_text(), re.M)
           for p in sorted((root / 'source').glob('*.lean'))}
owned = set(imports)
base = pathlib.Path('/Users/zeng/.codex/.chatgpt-projects/g-p-6ad1415d97d4819196422fe58fd19182/stable435')
mathlib = base / 'formal/.lake/packages/mathlib'
dg = base / 'differential-geometry'
banks = [pathlib.Path(p) for p in config['LEAN_PATH'].split(':')] + [pathlib.Path(config['lean']).parent.parent / 'lib/lean']
suppliers = []
names = (set(sum(imports.values(), [])) - owned) | {'NativeRelativeGradientFlow', 'NativeOpenEndPair', 'NativeHighPairPreservation', 'NativeBasinCaptured', 'NativeCommonEpsilonBridge', 'NativeIndexZeroBasinTube'}
for name in sorted(names):
    rel = pathlib.Path(name.replace('.', '/'))
    obj = next((p / rel.with_suffix('.olean') for p in banks if (p / rel.with_suffix('.olean')).is_file()), None)
    assert obj, name
    item = {'module': name, 'actual_read_only_object': str(obj), 'object_sha256': sha(obj)}
    source = next((p for p in [obj.parent.parent / 'source' / (name + '.lean'),
                               obj.parent.parent / (name + '.lean'),
                               mathlib / rel.with_suffix('.lean'), dg / rel.with_suffix('.lean')]
                   if p.is_file()), None)
    if source:
        item.update({'read_only_source_reference': str(source), 'source_sha256': sha(source)})
    if name == 'NativeRelativeGradientFlow':
        item['legacy_binding_limit'] = 'Inherited actual API object; no matching current-source build receipt is claimed. The full ten-field schema and actual flow producer are used by compiled owned code. No predecessor rebuild.'
    suppliers.append(item)

originals = [
    (task, 'Exact task and formula; task authority read before broad searches'),
    (dg / 'DifferentialGeometry/Topology/Morse/Strip/Foundations/GradientLike.lean', 'Actual GradientLikeStrip rate/unit/neg/model fields; no reference Boundaryless flow accessor'),
    (mathlib / 'Mathlib/Geometry/Manifold/BumpFunction.lean', 'Actual local smooth bump API, used in a finite compact-cover construction'),
    (mathlib / 'Mathlib/Geometry/Manifold/ContMDiffMFDeriv.lean', 'Actual smooth tangent-map and derivative API'),
    (worktree / 'research/git_codex/native_relative_critical_swap/NativeRelativeGradientFlow.lean', 'Actual full flow schema and native tangent compact-field flow producer; inherited object limitation above'),
    (worktree / 'research/git_codex/native_pair_restriction/source/NativePairRestrictionCancel.lean', 'Read-only predecessor API and pair_mem helper; its old other-ball-clearance target is not invoked'),
    (worktree / 'research/git_codex/native_normal_chart_interior/source/NativeNormalChartInterior.lean', 'Actual normal-chart interiority; used to keep the cutoff support away from physical ends'),
    (pathlib.Path(port['read_only_source']), 'DS179 integral/order-isomorphism/native-uniqueness proof reused and generalized; exact local diff recorded'),
]
for p, _ in originals:
    assert p.is_file(), p

rows = []
for name in ['NativeLocalRateTarget', 'NativeLocalRateScalar', 'NativeLocalRateCutoff', 'NativeLocalRateGeometry', 'NativeLocalRateField', 'NativeLocalRateFlowTarget', 'NativeLocalRateTimeChange', 'NativeLocalRateFlow', 'NativeLocalRateCancel', 'NativeLocalRateConsumers', 'AuditLocalRate']:
    p = pathlib.Path(receipts[name]['receipt'])
    rows.append(f'| {name} | [build/{p.name}]({p}) | 0 |')
report = f'''# CX-CODEX1-NATIVE-LOCAL-RATE-NORMALIZATION

All three exact frozen targets are proved. The actual old g-field is multiplied by a smooth positive bounded scalar, giving a genuine two-point gradient strip without the old other-small-ball clearance hypothesis. An actual full native/five flow is constructed, its unbounded oriented time change preserves the original basins/capture/good-pair data, and actual root cancellation preserves OriginalMorseData with the same original end functions.

The explicit original inputs remain: smooth g, old MorseStrip and many-critical D/F, p/q membership, a≤a₁<a₂≤b, full selected original R′ chart images inside the new OPEN band, and every other original critical CENTRE outside the new CLOSED band. Other old small balls may intersect that band. Cancellation also takes the original many-critical good pair, ε>0, selected old radius bounds, the value gap and the original Morse record. No desired field/flow/pair-success certificate, other-ball clearance, global sigma compactness or Boundaryless W is assumed.

## CP1: actual scalar and field

The raw Target002 compiled before all proof-module builds and remains byte-identical. FlowTarget001 separately froze the exact CP2/CP3 targets before their proof builds. Both freezes and build chronology are checked by the receipt verifier.

K is the new closed band intersected with the finite union of the OTHER old closed r₀ model balls. The proof establishes compactness, strict old derivative negativity on K, actual native interiority and disjointness from the selected closed rm balls. It uses actual chart disjointness and centre exclusion, without shrinking selected charts or deducing clearance from numeric adjacency.

A finite compact cover by actual smooth bumps constructs φ∈[0,1], equal to one on K, with compact support in the open set {{dg(V)<0}} away from the selected closed rm balls. That open set is additionally contained in other full old chart images, which supplies actual interiority and excludes the physical ends. The finite construction needs no global SigmaCompactSpace instance.

With r=dg(V), den=(1−φ)+φ(−r) and λ=den⁻¹, the proof establishes 0<den≤1 and −r≤den. Thus λ≥1 and −1≤λr≤0 globally. Compact support yields a uniform finite upper bound B, as well as a positive uniform lower bound for den. Unit derivative follows either from old r=−1 or from φ=1 on the exact correction set. λ is one near both selected closed rm balls and both literal physical ends, and tsupport(λ−1) is compact in the actual native interior.

The actual new Dpair has Vpair=λ•D.V in both five/native models, full original selected chart records and rm, original model laws and global compact support. New endpoint regularity and compact MorseStrip are derived from original data and the produced strict negativity law; no hreg input is added. During normalization g and W are unchanged.

## CP2: actual flow and orbit transfer

Existing F really preserves both physical ends. Differentiating their constant height along F derives native tangency of the original field. Because λ=1 there, the new field is tangent too. The actual native compact-field completeness/smooth-flow API then constructs a full new RelativeGradientFlow, including all ten genuine laws, rather than assuming one as a Core input.

The old F trajectories on physical ends themselves solve the new native ODE. Native uniqueness proves literal equality of old and new end trajectories for every real time. Elsewhere the point trajectories agree after an orientation-preserving real order isomorphism fixing zero. The inverse-integral construction proves surjectivity and unbounded forward time from the positive uniform scalar bounds. Nonnegative hitting, all-real hitting, exact original indexZeroBasin, nativeCaptured and nativeGoodPairAt are transferred using the unchanged FULL selected charts/rm and actual arm points.

The time-change mathematics is explicitly reused from DS179, generalized to independent new strip endpoints and finite critical indexing. Its original statement unnecessarily shared those parameters. The local port retains the integral/order-isomorphism/native-uniqueness argument and includes explicit scalar-map elaboration repairs. The original source hash and exact diff are in environment/timechange_port.json and environment/timechange_port.diff.txt. No duplicate supplier result or hidden desired-flow success is claimed.

## CP3: actual cancellation and original record

The constructed Dpair/Fpair, transported old good pair and original selected numeric bounds form the internal RawCancelPair. The real NativeOpenEndPair producer returns h, ModifiedWithin, MorseStrip, removal of critical points in the selected window and equality on a genuinely OPEN neighbourhood of both original ends. Only this cancellation step changes the function to h.

The existing single-window survivor and OriginalMorseData bridge is reused. Expanded original-data consumers expose removal of the selected p/q, exact surviving native critical locus, germ/index equality, sublevels bounded by the original g-sublevel max(c,a₂), compact sublevels/properness, unchanged f₀/f₁, and the three old neighbourhoods intersected with the actual open equality set. No countable patch or Codex2 h-field construction is duplicated.

## Official435 checks and receipts

| Module | Current source-bound receipt | Exit |
|---|---|---|
{chr(10).join(rows)}

The all-owned audit passes for all {v['owned_declaration_count']} declarations in {v['owned_module_count']} modules, including {v['private_declaration_count']} private and {v['internal_detail_declaration_count']} internal/generated declarations (overlapping subsets). Every transitive axiom dependency is in propext/Classical.choice/Quot.sound. Owned axioms, unsafe/partial declarations and implementedBy overrides are rejected. All three exact raw consumers and three expanded consumers compile.

Official compiler: {v['official_compiler']['version_output']}. Every build uses the pinned compiler, autoImplicit=false, finite heartbeats and a 240-second timeout. build/verification.json checks all {v['compiler_attempts_checked']} actual attempts, snapshots/logs/environment hashes, both raw freezes and chronology, current source/object hashes, exact consumer/module coverage, and eight selected source/object/success-receipt supplier bindings. Re-run the owned environment/verify_receipts.py from any working directory.

All {len(v['failure_receipts'])} failure receipts, original logs and exact source snapshots are preserved: Target001; Scalar001–002; Cutoff001–004; Geometry001; Field001–002; TimeChange001–002; Flow001. They document syntax, finite-product/bump elaboration, tangent scalar-map and dependent-chart transport repairs. Current accepted sources have later exit-0 receipts. Harmless unused-parameter lints remain in some logs.

Provenance distinguishes legacy formats: several prior actual success receipts predate source snapshots, so none are invented. The inherited NativeRelativeGradientFlow object has no matching current-source build receipt in its old bank; no source rebuild is claimed. Its exact ten-field API and actual native flow producer are directly consumed by this scope, with all transitive axioms checked. Other selected suppliers have actual source/object/success-receipt bindings in environment/supplier_bindings.json.

## Handoff and honest boundary

No missing Core input or proof gap remains for the frozen CP1/CP2/CP3 targets under their explicit raw hypotheses. This closes the requested other-small-ball-clearance gap. Full selected-chart fit, centre exclusion and the original good-pair/radius/gap inputs remain explicit; the packet does not select arbitrary pairs, prove same-index avoidance, normalize all pairs, or prove N/DET/W11/product/Poincare.

All writes are confined to this new exclusive scope. No Git, model calls, pushes, integration/other-author writes or account/API/billing changes occurred. The user-reported dispatch is fd5e494b2 and prior restriction host commit c72c69846; they are provenance reports, not Git checks performed here. No new commit SHA is claimed: the coordinator commits after writer completion. CHECKPOINT01/02/03.json, TARGET_FREEZE.json, FLOW_TARGET_FREEZE.json, PROVENANCE.json, HANDOFF_FINAL.json and ARTIFACTS.json provide the concrete packet. build/PACKET_CHECK.json checks the final manifest hashes without pretending to be a compiler receipt.
'''
(root / 'REPORT.md').write_text(report)

result = {
    'task': 'CX-CODEX1-NATIVE-LOCAL-RATE-NORMALIZATION',
    'recorded_at': datetime.datetime.now(datetime.timezone.utc).isoformat(),
    'scope': str(root), 'status': status, 'theorems': theorems,
    'target_freezes': [{'path': str(root / f), 'sha256': sha(root / f)} for f in ['TARGET_FREEZE.json', 'FLOW_TARGET_FREEZE.json']],
    'checkpoints': [{'path': str(root / ('CHECKPOINT' + n + '.json')), 'sha256': sha(root / ('CHECKPOINT' + n + '.json'))} for n in ['01', '02', '03']],
    'raw_geometry': raw_geometry, 'additional_cancellation_inputs': cancel_inputs,
    'excluded_raw_inputs': no_inputs, 'temporary_core_hypotheses': [],
    'remaining_gap_for_frozen_targets': None, 'outside_scope': outside_scope,
    'scalar_formula': 'r=dg(D.V); K=closed new band intersect other CLOSED r0 chart balls; den=(1-phi)+phi*(-r); lam=den^-1',
    'actual_construction': 'Internally chosen finite-bump phi and scalar bound; genuine same-g Dpair; native tangency derived from old F; actual full new native/five flow; proved unbounded oriented time change; original basins/capture/goodpair; actual root cancellation and original record preservation.',
    'original_apis': [{'path': str(p), 'sha256': sha(p), 'use': use} for p, use in originals],
    'imports': imports, 'read_only_import_and_api_objects': suppliers,
    'supplier_binding_verification': v['supplier_binding_verification'],
    'legacy_binding_note': bindings['binding_schema_note'],
    'timechange_reuse': {'path': str(root / 'environment/timechange_port.json'), 'sha256': sha(root / 'environment/timechange_port.json'), **port},
    'official_compiler': v['official_compiler'],
    'environment': {'path': str(root / 'environment/environment.json'), 'sha256': sha(root / 'environment/environment.json')},
    'build_wrapper': {'path': str(root / 'environment/build.py'), 'sha256': sha(root / 'environment/build.py'), 'timeout_seconds': 240, 'autoImplicit': False, 'finite_heartbeat_limits': True},
    'owned_receipts': receipts,
    'verification': {'path': str(root / 'build/verification.json'), 'sha256': sha(root / 'build/verification.json'), 'verifier': str(root / 'environment/verify_receipts.py'), 'verifier_sha256': sha(root / 'environment/verify_receipts.py')},
    'audit_counts': {k: v[k] for k in ['owned_module_count', 'owned_declaration_count', 'private_declaration_count', 'internal_detail_declaration_count', 'module_counts']},
    'compiler_attempts_checked': v['compiler_attempts_checked'],
    'failed_compiler_receipts': [{'path': p, 'sha256': sha(pathlib.Path(p))} for p in v['failure_receipts']],
    'upstream_commits_user_reported': bindings['host_commits_user_reported'],
    'commit_sha': None, 'commit_policy': 'No Git; coordinator commits. Authorized consecutive checkpoints completed without review wait.',
    'write_boundary': str(root), 'no_models_or_push_or_other_scope_writes': True,
    'report': {'path': str(root / 'REPORT.md'), 'sha256': sha(root / 'REPORT.md')},
}
write(root / 'PROVENANCE.json', result)
handoff = {k: result[k] for k in ['task', 'status', 'theorems', 'target_freezes', 'checkpoints', 'raw_geometry', 'additional_cancellation_inputs', 'excluded_raw_inputs', 'temporary_core_hypotheses', 'remaining_gap_for_frozen_targets', 'outside_scope', 'owned_receipts', 'verification', 'audit_counts', 'legacy_binding_note', 'commit_sha', 'commit_policy', 'report']}
handoff.update({'provenance': {'path': str(root / 'PROVENANCE.json'), 'sha256': sha(root / 'PROVENANCE.json')}, 'final_manifest': str(root / 'ARTIFACTS.json')})
write(root / 'HANDOFF_FINAL.json', handoff)

# Acyclic hashes: the manifest does not hash itself or its final checker output.
excluded = {root / 'ARTIFACTS.json', root / 'build/PACKET_CHECK.json'}
files = sorted(p for p in root.rglob('*') if p.is_file() and 'objects' not in p.relative_to(root).parts and '__pycache__' not in p.parts and p not in excluded)
paths = [str(p.relative_to(worktree)) for p in files]
manifest = {
    'task': result['task'], 'scope': str(root), 'status': status, 'commit_sha': None, 'no_git_used': True,
    'manifest_excludes_itself_and_packet_check_from_hashes': True,
    'commit_paths': sorted(paths + [str(p.relative_to(worktree)) for p in excluded]),
    'files': [{'path': str(p.relative_to(worktree)), 'sha256': sha(p)} for p in files],
    'unhashed_self_and_generated_check_paths': sorted(str(p.relative_to(worktree)) for p in excluded),
    'objects_not_requested_for_commit': [{'path': str(p), 'sha256': sha(p)} for p in sorted((root / 'objects').glob('*.olean'))],
    'remaining_gap_for_frozen_targets': None, 'temporary_core_hypotheses': [],
    'raw_geometry': raw_geometry, 'additional_cancellation_inputs': cancel_inputs, 'outside_scope': outside_scope,
}
write(root / 'ARTIFACTS.json', manifest)
print('Actual CP1/CP2/CP3 REPORT, PROVENANCE, freezes, checkpoints, HANDOFF and final scoped manifest recorded.')
