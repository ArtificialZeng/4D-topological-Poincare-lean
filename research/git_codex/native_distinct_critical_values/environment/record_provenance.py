#!/usr/bin/env python3
"""Create final scoped records from real frozen targets/builds/audit."""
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
assert v['status'] == 'PASS' and v['owned_declaration_count'] == 150
r = v['current_successful_receipts']
status = 'TRUE_RAW_FINAL_AND_CP1_CP2_CP3_PROVED; ALL150_OWNED_STD3_SAFETY_PASS'
task_id = 'CX-CODEX1-NATIVE-DISTINCT-CRITICAL-VALUES'
task = pathlib.Path('/Users/zeng/Lean4D-worktrees/integration/coord/lead/tasks/' + task_id + '/TASK.md')
bindings = json.loads((root / 'environment/supplier_bindings.json').read_text())
theorems = {
    'final': 'Poincare4D.NativeDistinctAssembly.nativeDistinctCriticalValuesTarget_holds',
    'finite_cp1': 'Poincare4D.NativeDistinctFinite.nativeFiniteDistinctTarget_holds',
    'countability': 'Poincare4D.NativeDistinctCountable.nativeCriticalCountabilityTarget_holds',
    'actual_spatial_cp2': 'Poincare4D.NativeDistinctFamily.nativeSpatialFamilyTarget_holds',
    'expanded_original_and_regular_gaps': 'Poincare4D.NativeDistinctConsumers.expanded_original_distinct_and_regular_gaps',
    'regular_window': 'Poincare4D.NativeDistinctConsumers.unique_critical_regular_window',
}
outside = [
    'actual index-ordering moves after distinct heights',
    'good-pair existence and same-index obstruction avoidance',
    'cancellation scheduling and coverage',
    'Whitney/DET and geometric 2-3 cancellation',
    'SAME-W proper product and original topological Poincare theorem',
]
excluded = ['finite total critical set', 'distinct original critical heights',
            'successful simultaneous shift/assembly certificate', 'disjoint numerical windows',
            'good pair or cancellation input', 'Boundaryless W']

for filename, module in [('TARGET_FREEZE.json', 'NativeDistinctTarget'), ('FAMILY_TARGET_FREEZE.json', 'NativeDistinctFamilyTarget')]:
    p = root / filename
    d = json.loads(p.read_text())
    assert sha(root / 'source' / (module + '.lean')) == d['source_sha256'] == v['frozen_targets'][module]
    d.setdefault('original_pre_proof_freeze_status', d['status'])
    d.update({'status': status, 'remaining_gap_for_frozen_targets': None, 'temporary_core_hypotheses': [],
              'current_successful_receipts': r, 'all_owned_gate_receipt': r['AuditDistinct']['receipt'], 'commit_sha': None})
    write(p, d)
for num in ['01', '02', '03']:
    p = root / ('CHECKPOINT' + num + '.json')
    d = json.loads(p.read_text())
    d.setdefault('original_author_checkpoint_status', d['status'])
    d.update({'status': 'ACTUAL_CP' + num + '_PROVED; ALL150_STD3_SAFETY_PASS',
              'expanded_consumer_receipt': r['NativeDistinctConsumers']['receipt'],
              'all_owned_gate_receipt': r['AuditDistinct']['receipt'],
              'remaining_gap_for_checkpoint': None, 'temporary_core_hypotheses': [], 'commit_sha': None})
    write(p, d)

imports = {p.stem: re.findall(r'^import\s+(\S+)', p.read_text(), re.M)
           for p in sorted((root / 'source').glob('*.lean'))}
old = worktree / 'research/git_codex/actual_native_critical_value_shift'
base = pathlib.Path('/Users/zeng/.codex/.chatgpt-projects/g-p-6ad1415d97d4819196422fe58fd19182/stable435')
ref = base / 'differential-geometry/DifferentialGeometry/Topology/Morse/Rearrangement/DistinctValues.lean'
originals = [
    (task, 'Exact root contract, read first'),
    (old / 'ActualNativeCriticalValueShift.lean', 'Named strong actual support-band shift and its existing native-interior outer construction'),
    (old / 'ActualNonzeroShift.lean', 'Named actual nonneutral shift interface, read-only'),
    (old / 'NativeShiftMorseData.lean', 'Existing actual original-record builder, directly reused'),
    (old / 'LocalBumpShift.lean', 'Existing actual native-interior bump/transition producer, directly reused without reproof'),
    (old / 'CompactPerturbation.lean', 'Existing local isolation and original compact perturbation infrastructure'),
    (ref, 'Finite distinctness architecture and eight-line finite real-value avoidance lemma; Boundaryless shift is NOT used'),
    (worktree / 'research/git_codex/actual_refined_original_geometry_peer/ActualNativeRegularGap.lean', 'Actual native/end-restriction regular-gap API'),
    (worktree / 'research/git_codex/actual_refined_original_geometry_peer/ActualIsolatedCriticalValueGap.lean', 'Actual common RegularAt punctured gap, reused for expanded regular-window consumer'),
]
for p, _ in originals:
    assert p.is_file(), p
rows = []
for module in ['NativeDistinctTarget', 'NativeDistinctShift', 'NativeDistinctFinite', 'NativeDistinctCountable',
               'NativeDistinctFamilyTarget', 'NativeDistinctFamily', 'NativeDistinctAssembly',
               'NativeDistinctConsumers', 'AuditDistinct']:
    p = pathlib.Path(r[module]['receipt'])
    rows.append(f'| {module} | [build/{p.name}]({p}) | 0 |')
report = f'''# {task_id} — true raw Final proved

Starting only from the literal OriginalMorseData U g f₀ f₁ on the original W=CappedCylinder U (and the raw resident Nonempty P), the proof constructs an actual native-smooth proper height h with compact sublevels, the SAME original Morse record/end functions, exactly the original native critical points and unchanged actual native Morse indices. Its values are injective on the ENTIRE original critical set. The global bound |h−g|<1/2 is proved, and h=g on one genuinely OPEN neighbourhood of both whole physical ends.

There is no finite-total-critical-set, distinct-original-heights, successful shift/assembly, disjoint numerical windows, good-pair or Boundaryless-W premise. Finite and empty critical sets are included automatically. This is the requested distinct-height normalization producer, not full index ordering, cancellation normalization N or the original Poincare theorem.

## Frozen targets and real checkpoints

Target002 froze the exact raw Final, finite CP1 and countability leaf before any new proof-module build. FamilyTarget001 separately froze true spatial CP2 before its construction. Both current source hashes and target-before-proof chronology pass environment/verify_receipts.py. Frozen sources remain byte-identical. CHECKPOINT01/02/03.json bind actual exit-0 author checkpoints, with no review wait between them.

CP1 is an actual finite induction, for any finite original critical subset S and any η>0. It reuses the existing native-interior local bump/transition producer and OriginalMorseData builder from actual_native_critical_value_shift. The outer wrapper prescribes an arbitrary open region and a narrow band around the chosen critical height. ModifiedWithin keeps both old and new values in that narrow band wherever a change occurs, deriving the global quantitative bound. The bump or transition estimate is not reproved, and a new MorseChart or fictitious Boundaryless W is not assumed.

At each finite step the genuine sufficiently small shift avoids the finitely many previously selected values. Every OTHER original critical value remains unchanged. Exact whole-W criticality and indices compose through all steps; a finite union of compact interior supports gives true open-end equality. The finite output retains the original protected neighbourhood, while bottom/top product neighbourhoods are exactly the old ones minus that union. An η/2 budget for the preceding construction and next shift proves total change <η. The empty subset is the identity case.

CP2 first derives finiteness of original critical points below every real bound from compact sublevels and finite-on-compact. Countable union over natural upper bounds gives countability of all actual critical points and values. Actual critical points are locally finite, and critical values in every bounded-above interval are finite; no global finite critical set enters.

The countable construction uses an encoding of the actual critical subtype and well-founded recursion on its natural code. Before constructing the correction at p, only finitely many earlier supports exist. Each earlier support contains no other original critical point, so p lies in their OPEN complement. The reused shift supplier then constructs a new compact interior support inside that complement. A finite forbidden set of earlier NEW values, together with zero, chooses a genuine nonzero small shift. This proves spatial pairwise disjointness and injectivity of all chosen new critical values, including when original values coincide. No infinite forbidden-value choice or infinitude hypothesis is needed.

Each new support lies in the narrower old-height band (g(p)−1/4,g(p)+1/4), hence in the required (g(p)−1,g(p)+1). If a support meets the open set g<g(x)+1, its original centre has g(p)<g(x)+2. Only finitely many original critical centres satisfy this, proving local finiteness of the ACTUAL support family. These are compact closed supports for the function corrections: equality outside each K and closedness also place the topological support of each difference inside K.

CP3 patches the literal single-shift functions spatially on those disjoint supports and uses g elsewhere. At every support point, the open complement of all OTHER supports gives a true germ of its single-shift function, even at support boundary points. Outside the closed locally finite union there is a genuine old-g germ. These proved germs give smoothness, exact criticality, Morse nondegeneracy and index preservation. At each original critical point the assembled height equals its chosen single-shift value, giving injectivity on the whole critical set.

Smallness is pointwise <1/2 because at most one correction acts at a point. The new c-sublevel is a closed subset of the original compact (c+1/2)-sublevel, giving actual compact sublevels; compact real preimages then prove actual properness. The locally finite union of compact supports is closed. Its complement is ONE open neighbourhood of both complete physical ends, since every support lies in the actual native interior. This avoids an invalid infinite intersection of open end neighbourhoods. The final original record retains the protected neighbourhood and intersects the old bottom/top product neighbourhoods with that one open set, keeping f₀/f₁ literally unchanged.

## Actual consumer and checks

Four exact raw consumers compile: Final, finite CP1, countability and spatial CP2. The expanded original-data consumer exposes native smoothness, properness/compact sublevels, critical/index equality, distinct values, uniform smallness and exact old-neighbourhood intersection formulas. It also consumes the existing actual punctured COMMON regular-gap producer: every original critical point has regular endpoints h(p)±δ/2 for the native height AND both original end functions, a genuine native MorseStrip, and no other critical point in that entire closed window. Distinctness is used to turn the punctured gap into a unique-critical-point window.

| Module | Current source-bound receipt | Exit |
|---|---|---|
{chr(10).join(rows)}

Official compiler: {v['official_compiler']['version_output']}. All builds use the pinned compiler, autoImplicit=false, finite heartbeat limits and a 240-second timeout. The all-owned audit covers all {v['owned_declaration_count']} declarations in all {v['owned_module_count']} modules, including every private/generated declaration present ({v['private_declaration_count']} private; {v['internal_detail_declaration_count']} internal/generated). Only propext/Classical.choice/Quot.sound are allowed transitively; owned axioms, unsafe/partial declarations and implementedBy overrides are rejected.

build/verification.json checks all {v['compiler_attempts_checked']} actual attempts, immutable snapshots/logs/environment hashes, both raw freezes and chronology, every current source/object hash, exact consumer/module coverage, and nine selected read-only supplier bindings. All {len(v['failure_receipts'])} failures remain with their exact source snapshots and logs: Target001 (unused reference import had no object in the inherited overlay), Shift001 (inequality orientation and field spelling), Finite001 (ambiguous set lemma), Countable001 (subtype preimage and already-reduced goal), Family001 (structure projection before rewriting), Assembly001 (set-membership reduction before linear arithmetic). No failed evidence was removed. Harmless unused-variable/style/deprecation lints remain in current logs.

Supplier provenance respects old formats. All selected old sources have actual source-matching exit-0 receipts, but several legacy receipts omit historical object/log/snapshot hashes. Current object/log hashes are recorded separately; absent historical bindings are not invented. No predecessor or foreign source was rebuilt or edited. The actual imported consequences are consumed by the new kernel-checked proofs and the all-owned transitive axiom gate.

## Honest handoff

No missing Core input or proof gap remains for these frozen targets. The remaining normalization DAG outside this packet is: actual index ordering and good-pair/same-index-obstruction control; cancellation scheduling/coverage; Whitney/DET/geometric2-3 cancellation; then SAME-W proper product and the original topological Poincare theorem. This packet produces distinct heights and true regular gaps; it does not claim any of those later nodes.

All writes are confined to the new exclusive native_distinct_critical_values scope. No Git, models, push, foreign/integration writes or account/API/billing changes occurred. User-reported root contract 851e6cb19 and prior local-rate host commit d92c0873f are provenance reports, not Git verifications. Current commit SHA is null: the coordinator commits after writer completion. Final packet: TARGET_FREEZE.json, FAMILY_TARGET_FREEZE.json, CHECKPOINT01/02/03.json, PROVENANCE.json, HANDOFF_FINAL.json, ARTIFACTS.json and build/PACKET_CHECK.json. The final packet check is manifest metadata verification, not a fabricated compiler receipt.
'''
(root / 'REPORT.md').write_text(report)
result = {
    'task': task_id, 'recorded_at': datetime.datetime.now(datetime.timezone.utc).isoformat(),
    'scope': str(root), 'status': status, 'theorems': theorems,
    'target_freezes': [{'path': str(root / f), 'sha256': sha(root / f)} for f in ['TARGET_FREEZE.json', 'FAMILY_TARGET_FREEZE.json']],
    'checkpoints': [{'path': str(root / ('CHECKPOINT' + n + '.json')), 'sha256': sha(root / ('CHECKPOINT' + n + '.json'))} for n in ['01', '02', '03']],
    'raw_inputs': ['literal OriginalMorseData U g f0 f1 on original W', 'original smooth P manifold/T2 instances', 'resident Nonempty P in raw Final'],
    'excluded_raw_inputs': excluded, 'empty_and_finite_critical_sets_allowed': True,
    'remaining_gap_for_frozen_targets': None, 'temporary_core_hypotheses': [], 'outside_scope': outside,
    'actual_support_construction': 'Encoded well-founded recursion; finite previous-support complement; reused native-interior shift; finite forbidden new values plus zero; actual pairwise disjoint and height-controlled locally finite supports.',
    'actual_assembly': 'Spatial patch, proved old/single-shift germs, exact criticality/indices, uniform <1/2, compact sublevels/properness, one open complement preserving both entire ends and the same original record/end functions.',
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
    'upstream_commits_user_reported': bindings['host_commits_user_reported'],
    'commit_sha': None, 'commit_policy': 'No Git; coordinator commits. Consecutive actual checkpoints completed without ordinary review wait.',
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
print('Actual full Final/CP1/CP2/CP3 REPORT, provenance, checkpoints and scoped manifest recorded.')
