#!/usr/bin/env python3
"""Seal the proved variable-rate packet without rebuilding any Lean module."""
import datetime, hashlib, json, pathlib, re

root = pathlib.Path(__file__).resolve().parent.parent
worktree = root.parents[2]
sha = lambda p: hashlib.sha256(p.read_bytes()).hexdigest()
ref = lambda p: {'path': str(p), 'sha256': sha(p)}
write = lambda p, d: p.write_text(json.dumps(d, indent=2, ensure_ascii=False) + '\n')
v = json.loads((root/'build/verification.json').read_text())
assert v['status'] == 'PASS'
r = v['current_successful_receipts']
task = 'CX-CODEX1-ACTUAL-VARIABLE-RATE-PROTECTED-CONNECTOR'
status = 'TRUE_CP1_VARIABLE_RATE_AND_CP2_ORIGINAL_SPEED_MATCHED_PASSAGE_PROVED; ALL143_OWNED_PLUS29_REUSED_STD3_SAFETY_PASS'
assert v['owned_declaration_count'] == 143
assert v['reused_path_modules_std3_safety']['declaration_count'] == 29

freezes = []
for filename, module in [('TARGET_FREEZE.json', 'VariableRateTarget'), ('SPEED_TARGET_FREEZE.json', 'VariableRateSpeedTarget')]:
    p = root/filename
    d = json.loads(p.read_text())
    assert d['source_sha256'] == sha(root/'source'/f'{module}.lean')
    d.setdefault('original_pre_proof_freeze_status', d['status'])
    d.update(status=status, remaining_gap_for_frozen_targets=None, temporary_core_hypotheses=[],
             current_successful_receipts=r, all_owned_gate_receipt=r['AuditVariableRate']['receipt'])
    write(p, d)
    freezes.append(d)
for n in ['00', '01', '02']:
    p = root/f'CHECKPOINT{n}.json'
    d = json.loads(p.read_text())
    d.setdefault('original_author_checkpoint_status', d['status'])
    d.update(final_status=status, all_owned_gate_receipt=r['AuditVariableRate']['receipt'],
             exact_consumer_receipts=[r[m]['receipt'] for m in ['VariableRateConsumers', 'VariableRateSpeedConsumers']],
             remaining_gap_for_checkpoint=None)
    write(p, d)
write(root/'CHECKPOINT03.json', {
    'status': status, 'recorded_at': datetime.datetime.now(datetime.timezone.utc).isoformat(),
    'claims': ['CP1 and CP2 exact raw targets and expanded original-data consumers compile',
               'ALL143 owned declarations including private/generated: transitive std3/safety PASS',
               'ALL29 unchanged reused path declarations: transitive std3/safety PASS',
               'all18 original compiler attempts and five failures preserved and hash verified'],
    'current_successful_receipts': r, 'verification': ref(root/'build/verification.json'),
    'remaining_gap_for_frozen_targets': None, 'temporary_core_hypotheses': [], 'commit_sha': None})

theorems = {
    'inverse_height_parameter': 'Poincare4D.VariableRateArc.local_parameter',
    'actual_local_velocity': 'Poincare4D.VariableRateLocal.exists_local_velocity',
    'actual_negative_extension': 'Poincare4D.VariableRateSeed.exists_actual_negative_extension',
    'compact_negative_seed': 'Poincare4D.VariableRateSeed.exists_negative_seed',
    'cp1_field': 'Poincare4D.VariableRateField.actualVariableRateFieldTarget_holds',
    'cp1_passage': 'Poincare4D.VariableRateMain.passage_of_field',
    'cp1_full_target': 'Poincare4D.VariableRateMain.actualVariableRateProtectedTarget_holds',
    'exact_raw_cp1_field': 'Poincare4D.VariableRateConsumers.exact_raw_field_target',
    'exact_raw_cp1_passage': 'Poincare4D.VariableRateConsumers.exact_raw_protected_connector_target',
    'expanded_cp1': 'Poincare4D.VariableRateConsumers.expanded_variable_rate_original_field_consumer',
    'actual_integral_clock': 'Poincare4D.VariableRateClock.exists_integral_clock',
    'actual_speed_profile': 'Poincare4D.VariableRateProfile.exists_speed_profile',
    'actual_retimed_velocity': 'Poincare4D.VariableRateRetiming.retimed_velocity',
    'cp2_full_target': 'Poincare4D.VariableRateRetiming.actualRateMatchedProtectedTarget_holds',
    'exact_raw_cp2': 'Poincare4D.VariableRateSpeedConsumers.exact_raw_rate_matched_target',
    'expanded_cp2': 'Poincare4D.VariableRateSpeedConsumers.expanded_normalized_original_speed_consumer'}
gap = {
    'status': 'OPEN', 'not_a_hidden_success_input': True,
    'allowed_residual_leaves': [
        'A genuine continuous path joining the selected marked points in the correct SAME actual regular INTERIOR level component.',
        'Actual old unit band transport whose field agrees with the NORMALIZED original model fields on the explicit disjoint endpoint rooms.'],
    'closed_by_this_packet': [
        'Unit-height/unit-rate restriction on CP1 arc and original endpoint fields is removed.',
        'CP2 produces positive smooth speed, genuine integral clock and smooth inverse, retimed curve, duration and OriginalEndpointGerms internally.'],
    'first_missing_consumer': 'For the selected original critical pair supply that continuous-level path and compatible normalized original-field placement; retain full ORIGINAL model BALLS and whole original V0 gluing, then supply protected families/basins and actual cancellation interface.',
    'why_not_closed': 'No particular regular-level connectivity follows here from whole-W contractibility. Full open field germs do not by themselves establish entire model balls, selected-pair reachability, protected families/basins, or cancellation.'}
outside = ['selected-pair continuous interior-level path and normalized original-field placement',
           'full ORIGINAL model BALL retention, whole original V0 gluing and protected families/basins',
           'actual cancellation, proper global scheduling and index normalization',
           'Whitney framing/DET/M3', 'SAME-W proper global product and original topological Poincare theorem']
rows = '\n'.join(f"| {m} | [build/{pathlib.Path(d['receipt']).name}](build/{pathlib.Path(d['receipt']).name}) | 0 |" for m, d in r.items())
failed = '\n'.join(f"- [build/{pathlib.Path(p).name}](build/{pathlib.Path(p).name})" for p in v['failure_receipts'])
report = f'''# Actual variable-rate protected connector — CP1 and CP2 proved

{status}. Both pre-proof frozen raw contracts are proved. There is no remaining proof gap for these targets and no temporary Core success hypothesis. This is a local protected-passage result; actual cancellation and the original topological Poincare theorem remain open.

The original root contract is user-reported 5feefab46839080e95c667ad88d6c7fae3a2214a. The predecessor actual_smooth_level_path host commit is user-reported 8f58199e1d654bf0ac3ec964486fb870455dd79e. No current-packet host commit is claimed. The exact same-scope ten-minute administrative continuation is integration f7349c9e280c6fe6ea721b7e0ba2731292bb6663, user-reported. It authorized sealing the already completed mathematics and audit without a rebuild. No Git command was used.

## CP1: exact variable-rate contract and construction

Input retains the SAME original Morse data, actual W=CappedCylinder U and original g. O is an open native-interior noncritical corridor. For a<b and delta>0, gamma is genuinely smooth on the OPEN extended interval (a-delta,b+delta), lies there in O, and has strictly positive actual native dg(gamma'(t)) throughout that interval. No equation g(gamma(t))=t or unit-rate premise is used. Two original globally smooth fields Xi have negative actual rate on disjoint open endpoint rooms. Honest short endpoint subarcs and the literal compatibility Xi(gamma(t))=-gamma'(t) on every central curve point in those rooms are the CP1 endpoint inputs. Their arbitrary negative speeds are preserved.

Set H=g composed with gamma. The chain rule gives H'=dg gamma'>0. The real inverse function theorem supplies a genuinely smooth inverse-height parameter sigma on a local open height room. Strict monotonicity identifies sigma(g(gamma(s)))=s for every relevant central arc point in the room. The existing native tangent-trivialization extension evaluated at that parameter produces an actual smooth local ambient velocity agreeing with gamma'.

Use Mathlib's actual convex smooth-section gluing on the fibers of native TW, constrained at a point x by all equations v=-gamma'(t) with gamma(t)=x and t in [a,b]. Near the trace the local negative velocities supply sections; outside the compact closed trace use zero. Sigma-compactness follows from the actual Morse sublevels. The resulting globally smooth Z retains the full negative curve velocity, without normalizing its rate. Its actual smooth rate dgZ is negative on the compact trace. A genuine compact buffer and cutoff in O intersected with this negative-rate room give an actual compact descending seed.

Blend that seed with the two original Xi using disjoint compact endpoint cutoffs. Convex negativity uses the actual negative seed rate, with no hidden value -1. The resulting globally smooth field Y agrees literally with Xi on full OPEN buffers, agrees with -gamma' on the whole central segment, and has compact support in O. Reuse the existing ProtectedField/CompleteProtectedFlow types and actual compact native completeness producer: these APIs impose no unit-height equation. This yields a complete jointly smooth flow on the SAME W, native/five integral-curve laws, and all-time stationarity on an open neighborhood of both physical ends.

Actual uniqueness, followed by endpoint continuity and the group law, proves F.flow(s-t)(gamma(s))=gamma(t) on the entire closed segment. For signed r with s-r in [a,b], the height is exactly g(gamma(s-r)); no false equation g=s-r is asserted. Strict monotonicity of g composed with gamma gives positive finite first-hit time s-a from gamma(s) to gamma(a), whole closed trace containment, and every earlier height strictly above g(gamma(a)).

## CP2: original endpoint-speed matching is constructed

Input is the previously constructed actual unit-height DerivedConnector for the SAME old g and actual unit band field B.field, plus raw original smooth Xi on disjoint open Hi. Define the actual model speed r_i=-dgXi. The honest placement hypotheses are r_i>0 and the literal Xi=r_i*B.field on Hi. There is no raw OriginalEndpointGerms record, successful time change, chosen speed profile, inverse, retimed curve, or hitting-success input.

Along the old globally smooth connector gamma0, the actual r_i composed with gamma0 are smooth. Choose genuine compact real buffers in disjoint endpoint-height rooms, within the old constant-alpha plateaus and the preimages of Hi where those speeds are positive. Their smooth cutoffs p0,p1 give the actual globally positive profile

```text
v(u) = p0(u) r0(u) + p1(u) r1(u) + (1-p0(u)-p1(u)).
```

It equals the original speeds on full open endpoint-height rooms and equals 1 outside a compact set. The existing DS179/native scalar time-change constructions were checked: their flow-facing result needs already given flows and returns less inverse regularity than this curve construction needs. The source-faithful reciprocal-integral argument is therefore specialized and strengthened here, without assuming a desired new flow.

The genuine clock is tau(u)=integral from a to u of 1/v(s). Compact departure from 1 gives a finite global upper bound on v, hence a positive lower bound on tau'. Thus tau is strictly increasing and onto the real line. The integral derivative and smooth inverse theorem give a global smooth increasing inverse lambda with lambda'=v composed with lambda, both inverse equations, tau(a)=0 and lambda(0)=a. The duration T=tau(b)>0 is produced, with lambda(T)=b.

The actual retimed curve Gamma=gamma0 composed with lambda is globally native-smooth. A positive extended-interval margin is derived from the genuine old band endpoints. The exact native chain rule gives Gamma'(t)=v(lambda(t))*gamma0'(lambda(t)); its actual g-rate is v(lambda(t))>0. On each produced endpoint room the old plateau velocity is -B.field and v=r_i, proving Xi(Gamma(t))=-Gamma'(t). One genuine short width is chosen by continuity. PositiveArc and OriginalEndpointGerms are thereby produced internally, and the proved CP1 supplies the complete SAME-W protected flow and genuine-height first-hit outputs. Neither original Xi is replaced by its normalization.

## Exact consumers and verification

Both raw targets were author-compiled and frozen before their respective proof stages; both target source hashes are unchanged. Exact CP1 field/passage and CP2 rate-matched consumers, plus expanded original native/five consumers, compile. The terminal outputs include actual compact support, full original open germs, negative rates in both models, joint smoothness, integral-curve equations, physical-end stationarity and genuine original-height passage.

| Module | Current source-bound receipt | Exit |
|---|---|---|
{rows}

Official compiler: {v['official_compiler']['version_output']}. All compiles used the official435 wrapper, autoImplicit=false, finite heartbeats and a 240-second bound. AuditVariableRate-001 exited 0, checking all 143 owned declarations in 13 modules, including 3 private and 15 internal/generated declarations (overlap), plus separately all 29 declarations of the two unchanged reused path modules. Transitive axioms are restricted to propext, Classical.choice and Quot.sound; owned/reused axioms, unsafe/partial definitions and implementedBy overrides are rejected. Coverage is nonempty in every owned and reused module. This is the actual all-owned gate, not a hand-picked public theorem list.

[build/verification.json](build/verification.json) binds all 18 compiler attempts to exact source snapshots, logs and environment hashes; verifies current source/object hashes, target-before-proof chronology, exact consumer names, audit counts, the inherited read-only overlay and 41 selected named suppliers. Of these suppliers, 38 have actual source/selected-object matching success receipts. Three inherited receipt-binding limits remain explicit: CappedNativeCompleteness, NativeConstrainedFieldGluing and NativeFlowUniqueness. Legacy receipts without historical object/log/snapshot hashes are not retroactively assigned such hashes. Current hashes are labeled current checks. The inherited supplier metadata's old two-module compile note describes the predecessor packet; this packet compiled no unchanged dependency and created no new namespace overlay. This is not a complete dependency-source rebuild or independent mathematical review.

All five failed compiler attempts, original snapshots and logs are preserved:

{failed}

Seed001/002 exposed elaboration and section-smoothness notation issues; the correction uses the actual smooth zero section and C-infinity section gluing. Clock001 corrected the real inverse smoothness API and explicit shifted limit proof. Profile001 corrected interval membership elaboration and supplied a genuine compact real buffer. Retiming001 made scalar tangent evaluation and dependent endpoint equalities explicit. The current sources have no proof hole; provisional error-recovery axioms, if printed in archived failures, are not current successful declarations. There are no recorded metadata-check failures at this sealing point.

## Honest remaining DAG and handoff

Both frozen targets are closed. The selected-original-pair application still requires a genuine continuous path in the correct regular INTERIOR level component and compatible band placement for the NORMALIZED original model fields. Whole-W contractibility does not supply those leaves here. Next: those two inputs → full ORIGINAL model BALL retention and whole original V0 gluing, protected families/basins → actual selected-pair cancellation → proper scheduling and global index normalization → Whitney framing/DET/M3 → SAME-W proper global product → original topological Poincare. No all-pair selection, model-ball producer, actual cancellation or full theorem is claimed.

TARGET_FREEZE.json and SPEED_TARGET_FREEZE.json retain their original chronology. CHECKPOINT00–03.json, PROVENANCE.json, HANDOFF_FINAL.json and ARTIFACTS.json seal the exact packet; build/PACKET_CHECK.json checks final metadata hashes and complete scope coverage. All new writes stay in actual_variable_rate_connector. All source and failure history remains. No new model, Git, push, foreign write, account/API/billing change occurred. The coordinator commits; current commit_sha is null.
'''
(root/'REPORT.md').write_text(report)
taskdir = pathlib.Path('/Users/zeng/Lean4D-worktrees/integration/coord/lead/tasks')/task
bindings = json.loads((root/'environment/supplier_bindings.json').read_text())
apis = [taskdir/'TASK.md', taskdir/'CONTINUATION.md']
apis += sorted(set(pathlib.Path(s['source']) for s in bindings['suppliers']))
p = {
    'task': task, 'scope': str(root), 'status': status,
    'recorded_at': datetime.datetime.now(datetime.timezone.utc).isoformat(),
    'root_contract_user_reported': '5feefab46839080e95c667ad88d6c7fae3a2214a',
    'continuation_contract_user_reported': 'f7349c9e280c6fe6ea721b7e0ba2731292bb6663',
    'prior_host_commit_user_reported': '8f58199e1d654bf0ac3ec964486fb870455dd79e',
    'continuation_scope': 'Separate finite ten-minute administrative completion only; no Lean rebuild, new theorem scope or repeated declaration census.',
    'theorems': theorems, 'target_freeze': ref(root/'TARGET_FREEZE.json'),
    'speed_target_freeze': ref(root/'SPEED_TARGET_FREEZE.json'),
    'checkpoints': [ref(root/f'CHECKPOINT{n}.json') for n in ['00','01','02','03']],
    'raw_inputs': {'cp1': freezes[0]['raw_inputs'], 'cp2': freezes[1]['raw_inputs']},
    'excluded_raw_inputs': {'cp1': freezes[0]['excluded_raw_inputs'], 'cp2': freezes[1]['excluded_raw_inputs']},
    'remaining_gap_for_frozen_targets': None, 'temporary_core_hypotheses': [],
    'remaining_application_gap': gap, 'outside_scope': outside,
    'named_original_apis': [ref(p) for p in apis],
    'owned_sources': [ref(p) for p in sorted((root/'source').glob('*.lean'))],
    'imports': {p.stem: re.findall(r'^import\s+(\S+)', p.read_text(), re.M) for p in sorted((root/'source').glob('*.lean'))},
    'owned_receipts': r, 'official_compiler': v['official_compiler'],
    'environment': ref(root/'environment/environment.json'), 'build_wrapper': ref(root/'environment/build.py'),
    'build_bounds': {'timeout_seconds': 240, 'autoImplicit': False, 'finite_heartbeats': True},
    'verification': ref(root/'build/verification.json'),
    'audit_counts': {k: v[k] for k in ['owned_module_count','owned_declaration_count','private_declaration_count','internal_detail_declaration_count','module_counts']},
    'reused_path_modules_std3_safety': v['reused_path_modules_std3_safety'],
    'required_unchanged_supplier_compiles': [], 'compiler_attempts_checked': v['compiler_attempts_checked'],
    'failed_compiler_receipts': [ref(pathlib.Path(p)) for p in v['failure_receipts']],
    'metadata_failure_receipts': [ref(pathlib.Path(p)) for p in v['metadata_failure_receipts']],
    'supplier_binding_verification': v['supplier_binding_verification'],
    'legacy_binding_note': bindings['schema_note'], 'supplier_overlay': v['supplier_overlay'],
    'report': ref(root/'REPORT.md'), 'commit_sha': None,
    'commit_policy': 'No Git; coordinator commits; exact authorized consecutive checkpoints completed without ordinary review wait.',
    'no_models_or_push_or_foreign_writes': True}
write(root/'PROVENANCE.json', p)
keys = ['task','scope','status','theorems','target_freeze','speed_target_freeze','checkpoints','raw_inputs','excluded_raw_inputs','remaining_gap_for_frozen_targets','temporary_core_hypotheses','remaining_application_gap','outside_scope','owned_receipts','verification','audit_counts','report','commit_sha','commit_policy','reused_path_modules_std3_safety','required_unchanged_supplier_compiles','metadata_failure_receipts']
h = {k: p[k] for k in keys}
h.update(provenance=ref(root/'PROVENANCE.json'), final_manifest=str(root/'ARTIFACTS.json'))
write(root/'HANDOFF_FINAL.json', h)
excluded = {root/'ARTIFACTS.json', root/'build/PACKET_CHECK.json'}
files = sorted(p for p in root.rglob('*') if p.is_file() and p not in excluded and 'objects' not in p.relative_to(root).parts and '__pycache__' not in p.parts)
write(root/'ARTIFACTS.json', {
    'task': task, 'scope': str(root), 'status': status, 'commit_sha': None, 'no_git_used': True,
    'commit_paths': sorted(str(p.relative_to(worktree)) for p in set(files)|excluded),
    'files': [{'path': str(p.relative_to(worktree)), 'sha256': sha(p)} for p in files],
    'unhashed_self_and_generated_check_paths': sorted(str(p.relative_to(worktree)) for p in excluded),
    'objects_not_requested_for_commit': [ref(p) for p in sorted((root/'objects').glob('*.olean'))],
    'read_only_inherited_object_links_not_requested_for_commit': ref(root/'environment/supplier_overlay.json'),
    'remaining_gap_for_frozen_targets': None, 'temporary_core_hypotheses': [],
    'remaining_application_gap': gap, 'outside_scope': outside})
print(status)
