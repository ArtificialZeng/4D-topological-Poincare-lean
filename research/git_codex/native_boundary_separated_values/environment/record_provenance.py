#!/usr/bin/env python3
"""Record the actual boundary-separated proof packet and scoped manifest."""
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
assert v['status'] == 'PASS' and v['owned_declaration_count'] == 85
r = v['current_successful_receipts']
status = 'TRUE_BOUNDARY_SEPARATED_FINAL_CP2_AND_OPTIONAL_WINDOWS_PROVED; ALL85_STD3_SAFETY_PASS'
task_id = 'CX-CODEX1-NATIVE-BOUNDARY-SEPARATED-VALUES'
task = pathlib.Path('/Users/zeng/Lean4D-worktrees/integration/coord/lead/tasks/' + task_id + '/TASK.md')
bindings = json.loads((root / 'environment/supplier_bindings.json').read_text())
port = json.loads((root / 'environment/family_port.json').read_text())
theorems = {
    'finite_forbidden_cp1': 'Poincare4D.NativeBoundaryShift.nativeFiniteForbiddenShiftTarget_holds',
    'actual_separated_family': 'Poincare4D.NativeBoundaryFamily.exists_separated_family',
    'final': 'Poincare4D.NativeBoundaryMain.nativeBoundarySeparatedValuesTarget_holds',
    'three_stratum_cp2': 'Poincare4D.NativeBoundaryMain.nativeBoundaryIsolatedWindowsTarget_holds',
    'optional_numeric_windows': 'Poincare4D.NativeBoundaryNumeric.nativeBoundaryNumericWindowsTarget_holds',
    'expanded_original_consumer': 'Poincare4D.NativeBoundaryConsumers.expanded_original_three_stratum_consumer',
}
outside = [
    'critical-index 2/3 and controlled local index moves',
    'good-pair existence, same-index obstructions and protected trajectories',
    'cancellation scheduling and coverage',
    'Whitney/DET and marked geometric 2-3 cancellation',
    'SAME-W proper product and original topological Poincare theorem',
    'remaining original smooth-input hypothesis',
]
excluded = ['finite total native or end-critical sets', 'original distinct native values',
            'original end/native noncollision', 'pairwise distinct end-event values',
            'successful shift/family/h/isolated-window certificate', 'disjoint old numerical windows',
            'good pairs', 'Boundaryless W']
for filename, module in [('TARGET_FREEZE.json', 'NativeBoundaryTarget'), ('NUMERIC_TARGET_FREEZE.json', 'NativeBoundaryNumericTarget')]:
    p = root / filename
    d = json.loads(p.read_text())
    assert sha(root / 'source' / (module + '.lean')) == d['source_sha256'] == v['frozen_targets'][module]
    d.setdefault('original_pre_proof_freeze_status', d['status'])
    d.update({'status': status, 'remaining_gap_for_frozen_targets': None, 'temporary_core_hypotheses': [],
              'current_successful_receipts': r, 'all_owned_gate_receipt': r['AuditBoundary']['receipt'], 'commit_sha': None})
    write(p, d)
for num in ['01', '02', '03']:
    p = root / ('CHECKPOINT' + num + '.json')
    d = json.loads(p.read_text())
    d.setdefault('original_author_checkpoint_status', d['status'])
    d.update({'status': 'ACTUAL_CHECKPOINT' + num + '_PROVED; ALL85_STD3_SAFETY_PASS',
              'expanded_consumer_receipt': r['NativeBoundaryConsumers']['receipt'],
              'all_owned_gate_receipt': r['AuditBoundary']['receipt'],
              'remaining_gap_for_checkpoint': None, 'temporary_core_hypotheses': [], 'commit_sha': None})
    write(p, d)
imports = {p.stem: re.findall(r'^import\s+(\S+)', p.read_text(), re.M)
           for p in sorted((root / 'source').glob('*.lean'))}
old = worktree / 'research/git_codex/native_distinct_critical_values'
originals = [
    (task, 'Exact root contract, read first'),
    (old / 'source/NativeDistinctShift.lean', 'Sealed actual open-region/narrow-band single-shift and derived global smallness, directly reused'),
    (old / 'source/NativeDistinctFamily.lean', 'Sealed PointPacket directly reused; only finite-forbidden constructor/encoded recursion ported locally'),
    (old / 'source/NativeDistinctCountable.lean', 'Sealed countability and finite-below critical indices, reused for spatial and numerical local finiteness'),
    (old / 'source/NativeDistinctFamilyTarget.lean', 'SAME genuine spatial-family output type consumed without weakening'),
    (old / 'source/NativeDistinctAssembly.lean', 'All sealed patch/germ/critical/index/smallness/properness/compact-sublevel/open-end/original-record helpers reused unchanged'),
    (old / 'source/NativeDistinctConsumers.lean', 'Named previous exact and regular-gap interfaces, read-only'),
    (worktree / 'research/git_codex/actual_countable_morse_supplier/InputsSupplier.lean', 'Actual badValues_locally_finite from original proper/smooth/Morse three-stratum data'),
    (worktree / 'research/git_codex/actual_refined_original_geometry_peer/ActualIsolatedCriticalValueGap.lean', 'Actual original-data punctured COMMON regular gap, reused'),
    (worktree / 'research/git_codex/actual_refined_original_geometry_peer/ActualNativeRegularGap.lean', 'Literal original bottom/top restriction equalities, reused'),
]
for p, _ in originals:
    assert p.is_file(), p
rows = []
for module in ['NativeBoundaryTarget', 'NativeBoundaryShift', 'NativeBoundaryFamily', 'NativeBoundaryMain',
               'NativeBoundaryNumericTarget', 'NativeBoundaryNumeric', 'NativeBoundaryConsumers', 'AuditBoundary']:
    p = pathlib.Path(r[module]['receipt'])
    rows.append(f'| {module} | [build/{p.name}]({p}) | 0 |')
report = f'''# {task_id} — true raw Final and all event windows proved

From the literal OriginalMorseData U g f₀ f₁ on the SAME original W and the resident Nonempty P, this packet constructs h and its full original Morse record. The native critical points and actual native Morse indices are exactly the old ones; their new heights are distinct and avoid EVERY critical value of BOTH original end functions. The end functions remain fixed. Native smoothness, properness, compact sublevels, |h−g|<1/2 globally and equality on ONE open neighbourhood of both whole physical ends are actual outputs.

Each actual h-critical point also has a closed window containing exactly that native critical point and NO bottom or top critical event anywhere, including the centre and endpoints. Both endpoints are regular on all three strata and the window is a genuine native MorseStrip. The optional numerical interface is also complete: the closed single-critical windows can be chosen pairwise disjoint and numerically locally finite. This is not pairing or coverage for cancellation windows.

## Frozen targets and real construction

Target001 froze raw Final, true finite-forbidden CP1 and the original-data three-stratum CP2 before all new proof-module builds. NumericTarget001 separately froze the optional numerical-family target before its proof. Both sources remain byte-identical, and target-before-proof chronology is checked. CHECKPOINT01/02/03.json bind actual exit-0 checkpoints, continued without ordinary review wait.

CP1 reuses the sealed native single-shift in a prescribed open region and old-height band. It strengthens only the real-value selection: an arbitrary independently given finite set F of forbidden VALUES becomes the finite set of forbidden epsilon differences t−g(p), together with zero. The already proved sufficiently-small shift event is intersected with this finite avoidance event and |epsilon|<1/4. The resulting ACTUAL shifted value lies in (g(p)−1/4,g(p)+1/4) and avoids F. The old PointPacket carries full critical/index/support/original-record preservation and the derived uniform bound. No bump or transition estimate is redone.

For the actual end-event set E, the existing badValues_locally_finite producer proves that E intersected with any bounded closed interval is finite, using ORIGINAL proper/smooth/Morse end data. At the stage for p, F is the union of the finitely many earlier NEW native values and E intersected with [g(p)−1/4,g(p)+1/4]. Avoiding these finitely many values avoids the ENTIRE original end-event set, because the actual shifted centre value is proved to stay in the open band. Native/end values may originally coincide, and end events may coincide with each other or occur infinitely often globally.

Only the necessary constructor/encoded well-founded recursion is ported into NativeBoundaryFamily. BoundaryPacket extends the sealed PointPacket with noEnd; it does not duplicate the single-shift or all150 predecessor theory. Earlier compact supports contain no other old critical point, so the new centre lies in their open complement. The strengthened constructor still constructs truly spatially disjoint supports and distinct NEW native values. The sealed finite-below critical-index theorem and actual support-height containment give local finiteness. environment/family_port.json binds the old/new source hashes and the exact diff, explaining this precise generalization.

The resulting SAME SpatialFamily type is passed directly to ALL old assembly helpers. The old actual patch, local germs, criticality/indices, global smallness, compact sublevels/properness, closed locally finite union and one open whole-end equality set, and full OriginalMorseData construction are reused without reproof. The assembled value at each original critical point is exactly its chosen single-shift value, transferring no-end-collision to h. The original protected neighbourhood is retained; the bottom/top product neighbourhoods are exactly the old ones intersected with that one open equality set. There is no arbitrary infinite intersection of open sets.

## Three-stratum windows and optional numerical family

The actual original-data punctured-common-gap supplier is applied to the constructed h/Dh. The new no-end-collision theorem supplies the MISSING centre regularity for f₀/f₁; punctured regularity alone is never used to infer it. Taking one quarter of the punctured-gap radius gives actual closed windows [h(p)−δ,h(p)+δ]. At other heights in the window the common gap excludes all critical events; at the centre, native injectivity gives exactly p and proved end noncollision excludes both end strata.

The same gap also proves 4δ≤|h(q)−h(p)| for EVERY other native critical q. Independent radius choices therefore give disjoint CLOSED windows. Their radii are bounded by 1/4. If a numerical window meets (−infinity,c+1), its centre satisfies h(p)<c+2; the existing actual finite-below theorem for Dh then proves numerical local finiteness. These windows do not reorder indices globally and do not claim cancelling-pair coverage.

Four exact raw consumers compile: finite-forbidden CP1, Final, three-stratum CP2 and optional numerical windows. The expanded literal original-data consumer exposes smoothness/properness/compact sublevels, exact critical/index equality, uniform smallness, native injectivity, noncollision with every original end event, literal bottom/top function equalities, actual numerical windows, one open whole-end equality set and exact original-neighbourhood intersection equations. It has no desired perturbation or successful isolated-window input.

## Official435 evidence

| Module | Current source-bound receipt | Exit |
|---|---|---|
{chr(10).join(rows)}

Official compiler: {v['official_compiler']['version_output']}. The all-owned gate passes for all {v['owned_declaration_count']} declarations across {v['owned_module_count']} modules, including all private/generated declarations present ({v['private_declaration_count']} private and {v['internal_detail_declaration_count']} internal/generated). All transitive axioms belong to propext/Classical.choice/Quot.sound; owned axioms, unsafe/partial declarations and implementedBy overrides are rejected.

All {v['compiler_attempts_checked']} actual bounded builds exited 0; there were {len(v['failure_receipts'])} failed attempts in this packet. No failure evidence was removed. Current logs contain harmless unused-variable/style lints. Each build binds its exact immutable source snapshot, log, environment and current object; autoImplicit=false, finite heartbeat limits and a 240-second timeout are enforced. build/verification.json checks these hashes, both raw freezes/chronology, exact consumer/module coverage, the constructor-port hashes/diff and nine selected read-only supplier bindings.

Supplier provenance is honest about legacy formats. All nine selected sources have actual source-matching exit-0 receipts. Several older receipts omit historical object/log/snapshot hashes; current object/log hashes are recorded separately and absent historical fields are never invented. Sealed previous sources/objects/receipts were not rebuilt or edited. See environment/supplier_bindings.json and PROVENANCE.json.

## Honest boundary and handoff

No Core input or proof gap remains for the frozen Final, CP1, CP2 or optional numerical targets. Original compatible smooth/Morse data remain the literal raw input. Critical-index 2/3, good-pair existence, same-index obstructions/protected trajectories, cancellation scheduling/coverage, Whitney/DET/marked2-3, SAME-W proper product and the remaining original smooth-input/Poincare work are outside this packet. No globally ordered-by-index numerical height on a proper noncompact manifold is asserted.

All writes are confined to native_boundary_separated_values. No Git, model calls, push, foreign/integration writes or account/API/billing changes occurred. Root contract 5a364d58c and preceding HOST COMMITTED status are user reports, not Git verifications. No new commit SHA is claimed; the coordinator commits after writer completion. TARGET_FREEZE.json, NUMERIC_TARGET_FREEZE.json, CHECKPOINT01/02/03.json, PROVENANCE.json, HANDOFF_FINAL.json and ARTIFACTS.json form the final packet. build/PACKET_CHECK.json checks final manifest/metadata hashes and is not a fabricated compiler receipt.
'''
(root / 'REPORT.md').write_text(report)
result = {
    'task': task_id, 'recorded_at': datetime.datetime.now(datetime.timezone.utc).isoformat(),
    'scope': str(root), 'status': status, 'theorems': theorems,
    'target_freezes': [{'path': str(root / f), 'sha256': sha(root / f)} for f in ['TARGET_FREEZE.json', 'NUMERIC_TARGET_FREEZE.json']],
    'checkpoints': [{'path': str(root / ('CHECKPOINT' + n + '.json')), 'sha256': sha(root / ('CHECKPOINT' + n + '.json'))} for n in ['01', '02', '03']],
    'raw_inputs': ['literal OriginalMorseData U g f0 f1 on SAME original W', 'original manifold/T2 instances', 'resident Nonempty P in raw Final'],
    'excluded_raw_inputs': excluded, 'empty_and_finite_critical_sets_allowed': True,
    'remaining_gap_for_frozen_targets': None, 'temporary_core_hypotheses': [], 'outside_scope': outside,
    'constructor_generalization': port,
    'sealed_assembly_and_preservation_reused_unchanged': True,
    'original_apis': [{'path': str(p), 'sha256': sha(p), 'use': use} for p, use in originals],
    'imports': imports, 'supplier_binding_verification': v['supplier_binding_verification'],
    'legacy_binding_note': bindings['schema_note'], 'official_compiler': v['official_compiler'],
    'environment': {'path': str(root / 'environment/environment.json'), 'sha256': sha(root / 'environment/environment.json')},
    'build_wrapper': {'path': str(root / 'environment/build.py'), 'sha256': sha(root / 'environment/build.py'), 'timeout_seconds': 240, 'autoImplicit': False, 'finite_heartbeats': True},
    'owned_receipts': r,
    'verification': {'path': str(root / 'build/verification.json'), 'sha256': sha(root / 'build/verification.json'), 'verifier': str(root / 'environment/verify_receipts.py'), 'verifier_sha256': sha(root / 'environment/verify_receipts.py')},
    'audit_counts': {k: v[k] for k in ['owned_module_count', 'owned_declaration_count', 'private_declaration_count', 'internal_detail_declaration_count', 'module_counts']},
    'compiler_attempts_checked': v['compiler_attempts_checked'],
    'failed_compiler_receipts': [{'path': p, 'sha256': sha(pathlib.Path(p))} for p in v['failure_receipts']],
    'upstream_commits_user_reported': bindings['host_commits_user_reported'], 'commit_sha': None,
    'commit_policy': 'No Git; coordinator commits. Actual consecutive checkpoints completed without ordinary review wait.',
    'no_models_or_push_or_foreign_writes': True,
    'report': {'path': str(root / 'REPORT.md'), 'sha256': sha(root / 'REPORT.md')},
}
write(root / 'PROVENANCE.json', result)
handoff = {k: result[k] for k in ['task', 'scope', 'status', 'theorems', 'target_freezes', 'checkpoints',
           'raw_inputs', 'excluded_raw_inputs', 'empty_and_finite_critical_sets_allowed', 'remaining_gap_for_frozen_targets',
           'temporary_core_hypotheses', 'outside_scope', 'owned_receipts', 'verification', 'audit_counts',
           'legacy_binding_note', 'commit_sha', 'commit_policy', 'report']}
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
    'remaining_gap_for_frozen_targets': None, 'temporary_core_hypotheses': [], 'outside_scope': outside,
}
write(root / 'ARTIFACTS.json', manifest)
print('Actual boundary-separated Final, CP1/CP2/optional windows, REPORT, handoff and scoped manifest recorded.')
