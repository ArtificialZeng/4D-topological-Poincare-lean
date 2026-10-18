"""Freeze the independent native product-flow/original-upper crossing review, writing only resume-014.
The completed whole-source gate is not rerun; all fixed inputs are rechecked.
"""
from pathlib import Path
from datetime import datetime, timezone
import hashlib, json

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[3]
AUTHOR = ROOT / 'research/terminal_codex_wave_20261018/proper_joint_handles/resume-009'
sha = lambda p: hashlib.sha256(Path(p).read_bytes()).hexdigest()
load = lambda p: json.loads(Path(p).read_text())
rel = lambda p: str(Path(p).relative_to(ROOT))


def save(name, value):
    (HERE / name).write_text(json.dumps(value, indent=2, ensure_ascii=False) + '\n')


def main():
    v = load(HERE / 'verification.json')
    assert v['pass'] and v['all_stages_exit_zero']
    frozen = load(HERE / 'SOURCE_FREEZE.json')
    owners = load(HERE / 'module-census.json')
    rows = load(HERE / 'compiled-declarations.json')
    av = load(AUTHOR / 'verification.json')
    assert v['fresh_whole_source_count'] == len(frozen['source_order']) == 22
    assert v['mathematical_whole_sources'] == 20 and v['auditor_whole_sources'] == 2
    assert v['compiled_declaration_count'] == len(rows) == av['compiled_declaration_count']
    assert v['mathematical_declarations'] == len(rows) and v['auditor_declarations'] == 0
    assert v['private_count'] == sum(r['private'] for r in rows) == av['private_count']
    assert v['internal_count'] == sum(r['internal'] for r in rows) == av['internal_count']
    assert v['mathematical_stage_loader_count'] == v['reused_accepted_prerequisite_count'] + 20
    assert v['full_native_loader_count'] == v['source_header_count'] == v['mathematical_stage_loader_count'] + 2
    assert v['all_fresh_objects_equal_author_certified']
    before = load(HERE / 'hashes-before.json')
    assert before == load(HERE / 'hashes-after.json')
    for name, expected in before.items():
        assert sha(ROOT / name) == expected, ('Fixed input changed', name)
    preserved = {}
    for label in ['author', 'previous']:
        fixed = load(HERE / (label + '-before.json'))
        assert fixed == load(HERE / (label + '-after.json'))
        assert all(sha(ROOT / name) == expected for name, expected in fixed.items())
        preserved[label] = len(fixed)
    frozen = load(HERE / 'SOURCE_FREEZE.json')
    assert sha(AUTHOR / 'final-freeze.json') == frozen['author_final_manifest_sha256']
    assert sha(AUTHOR / 'verification.json') == frozen['author_verification_sha256']
    af = load(AUTHOR / 'final-freeze.json')
    assert af['status'] == 'AUTHOR_COMPLETE_FROZEN_PENDING_NONAUTHOR_REVIEW'
    assert all(sha(AUTHOR / name) == expected for name, expected in af['sha256'].items())
    fresh = load(HERE / 'fresh-object-identities.json'); assert len(fresh) == 22
    for record in fresh.values():
        assert sha(ROOT / record['source']) == record['source_sha256']
        assert sha(ROOT / record['object']) == record['sha256'] == record['certified_author_sha256']
    rows = load(HERE / 'compiled-declarations.json')
    assert len(rows) == len({r['name'] for r in rows}) == v['compiled_declaration_count']
    assert sum(r['private'] and r['internal'] for r in rows) == v['private_count']
    assert all(not any(r[n] for n in ['own_axiom', 'unsafe', 'partial', 'implemented_by']) for r in rows)
    assert {a for r in rows for a in r['axioms']} == {'propext', 'Classical.choice', 'Quot.sound'}
    owners = load(HERE / 'module-census.json')
    assert all(owners[n] == 0 for n in frozen['auditors'])
    for name in frozen['mathematical_source_order']:
        assert (HERE / (name + '.log')).read_bytes() == b''
    assert (HERE / 'NativeCrossingAuditCheck.log').read_text().strip() == 'AUDIT_MODULE_DECLARATIONS\t0'
    assert load(HERE / 'supplier-comparison.json')['exact_old_conclusion_and_inputs_after_new_conjunct_projection']
    refs = load(HERE / 'semantic-reference-source-lock.json')
    assert all(sha(ROOT / name) == record['sha256'] for name, record in refs.items())
    assert not load(HERE / 'accepted-provenance.json')['additionally_locked_trace_metadata_without_prior_proof_receipt']
    steering = HERE.parent / 'STEERING.md'; steering_text = steering.read_text()
    stale = 'Current assignment: resume-014' not in steering_text
    now = datetime.now(timezone.utc).isoformat()
    save('steering-observation.json', dict(source=rel(steering), sha256=sha(steering),
        text=steering_text, reread_utc=now,
        stale_assignment_file=stale, interpretation='STEERING still names resume-013 if stale; the latest explicit user message and resume-014/RESUME.md assign the current review and take precedence. Prior work remains frozen.'))
    math_lines = sum(len((ROOT / frozen['sources'][n]['source']).read_text().splitlines())
                     for n in frozen['mathematical_source_order'])
    all_lines = sum(len((ROOT / record['source']).read_text().splitlines()) for record in frozen['sources'].values())
    assert math_lines + sum(len((ROOT / frozen['sources'][n]['source']).read_text().splitlines()) for n in frozen['auditors']) == all_lines == 1911
    v.update(
        status='INDEPENDENT_REVIEW_PASS_PENDING_ROOT_ACCEPTANCE', review_assignment_complete=True,
        independent_mathematical_review=True, independent_mathematical_review_complete=True,
        mathematical_review_pass=True, source_defects=[],
        complete_source_bodies_read=frozen['source_order'], source_line_count=all_lines,
        mathematical_source_line_count=math_lines,
        actual_loader_count=v['full_native_loader_count'],
        actual_mathematical_loader_count=v['mathematical_stage_loader_count'],
        loader_count_explanation=f"{v['reused_accepted_prerequisite_count']} accepted prerequisites +20 fresh mathematical targets = {v['mathematical_stage_loader_count']} mathematical-stage loaders; the two fresh zero-declaration auditors give {v['full_native_loader_count']} full readers/headers. No old auditor root is imported.",
        private_internal_intersection=sum(r['private'] and r['internal'] for r in rows),
        noninternal_count=sum(not r['internal'] for r in rows),
        mathematical_findings={
            'literal_same_original_W_and_native_J_prod_real': True,
            'original_normal_retained_as_normal_extra_parameter_horizontal': True,
            'actual_relative_chart_target_neighborhood_derived': True,
            'native_smoothness_gives_real_halfspace_extension': True,
            'coordinate_tangency_realized_without_assumed_product_flow': True,
            'actual_extension_cutoff_agreement_and_global_normal_zero': True,
            'halfspace_confinement_from_actual_trace_solutions_and_uniqueness': True,
            'local_flow_on_full_product_open_initial_neighborhoods': True,
            'interior_branch_uses_actual_interior_not_boundaryless_W': True,
            'separate_bottom_top_invariance_both_directions': True,
            'compact_support_finite_cover_uniform_time_and_native_continuation': True,
            'actual_native_uniqueness_group_law_support_invariance_stationarity': True,
            'arbitrary_time_joint_continuity_from_actual_compact_solution_family': True,
            'actual_scalar_trace_completeness_and_cutoff_equilibrium_confinement': True,
            'real_line_boundaryless_only_not_W_or_product': True,
            'spatial_offactive_and_original_Deep_stationarity_proved': True,
            'active_membership_iff_from_group_inversion': True,
            'actual_parameter_bounds_before_active_unit_time_tracking': True,
            'no_global_unit_parameter_velocity_claim': True,
            'endpoint_inverse_active_and_offactive_cases_match_exact_product_parameters': True,
            'both_endpoint_maps_continuous_preserve_each_original_end_and_fix_Deep': True,
            'scalar_band_zero_derivative_sign_preservation_without_band_confinement': True,
            'actual_original_entire_upper_sublevel_thresholds_and_comparison_signs': True,
            'literal_forward_inverse_subtype_formulas_both_end_iff_and_Deep_fixing': True,
            'actual_nonempty_rounded_handle_witness_transported_to_original_upper': True,
            'original_lower_handle_quotient_composite_not_new_surrogate': True,
            'exact_lower_handle_inverse_formulas_and_separate_end_preimages': True,
            'single_original_supplier_call_same_all_original_witnesses_and_controls': True,
            'literal_original_supplier_header_retained_after_new_conjunct_projection': True,
            'genuine_original_puncture_smoothing_c_hc_Type0_retained': True,
            'isolation_and_original_both_end_regularity_remain_real_output_arrows': True,
            'no_wanted_flow_endpoint_or_upper_map_hidden_in_terminal_inputs': True,
        },
        prerequisite_authorship_disclosure='This reviewer authored no target and identified no authored proof in the selected proper-handle prerequisite closure. Earlier E-K proof work is not imported; own prior gate code is mechanical reuse only.',
        terminal_producer='Poincare4D.NativeSuspensionFlow.exists_original_handle_attachment',
        actual_original_supplier='Poincare4D.NativeSuspensionFlow.exists_actual_joint_handles_and_original_upper_attachments',
        previous_supplier='Poincare4D.NativeComparisonTransport.exists_actual_joint_handles_and_native_comparison_suspensions',
        actual_upper_map='Poincare4D.NativeSuspensionFlow.SuspensionDynamics.roundedToOriginalUpper',
        actual_quotient_map='Poincare4D.NativeSuspensionFlow.SuspensionDynamics.originalHandleAttachment',
        next_missing_consumer='General simultaneous shared-critical-value/end-critical crossing, and explicit compatibility/gluing with separately selected native regular slab transport.',
        product_native_flow_proved=True, original_upper_sublevel_comparison_proved=True,
        original_lower_handle_quotient_consumer_proved=True, conditional_isolated_interior_crossing_proved=True,
        shared_critical_values_eliminated=False, simultaneous_shared_value_crossing_proved=False,
        original_end_critical_crossing_proved=False, prescribed_regular_overlap_agreement_proved=False,
        full_handle_calculus_DET_S2_proved=False, original_poincare_complete=False, root_acceptance_claimed=False,
        author_fixed_file_count=preserved['author'], previous_fixed_artifact_count=preserved['previous'],
        final_preservation_recheck_pass=True, author_final_freeze_rechecked_at_handoff=True,
        report='REPORT.md', handoff='HANDOFF.md', source_manifest='source-sha256.json',
        artifact_manifest='artifact-sha256.json', final_freeze='FINAL_REVIEW_FREEZE.json', recorded_utc=now)
    save('verification.json', v)
    progress = load(HERE / 'progress.json')
    progress.update(status='INDEPENDENT_REVIEW_PASS_PENDING_ROOT_ACCEPTANCE', complete=True,
        milestone='Independent all22 source semantic review and official435 fresh22/std3/strict-safety gate complete; entire original upper sublevel and original quotient consumer checked, conditional scope retained. Full target logs, native census and exact immutable preservation/freeze delivered. Root acceptance separate.',
        compiled_declarations=len(rows), auditor_declarations=0,
        full_loader_count=v['full_native_loader_count'], mathematical_loader_count=v['mathematical_stage_loader_count'],
        report='REPORT.md', verification='verification.json', final_freeze='FINAL_REVIEW_FREEZE.json',
        root_acceptance_claimed=False, fresh_compile_started=True, updated_utc=now)
    save('progress.json', progress)
    sources = {record['source']: record['sha256'] for record in frozen['sources'].values()}
    for p in sorted(HERE.rglob('*')):
        if p.is_file() and p.suffix in ['.lean', '.py', '.input']: sources[rel(p)] = sha(p)
    save('source-sha256.json', sources)
    excluded = {'events.jsonl', 'process.json', 'previous-process.json', 'stderr.log',
                'FINAL.txt', 'exit.json', 'artifact-sha256.json', 'FINAL_REVIEW_FREEZE.json'}
    artifacts = {rel(p): sha(p) for p in sorted(HERE.rglob('*'))
                 if p.is_file() and p.name not in excluded}
    save('artifact-sha256.json', artifacts)
    artifacts[rel(HERE / 'artifact-sha256.json')] = sha(HERE / 'artifact-sha256.json')
    save('FINAL_REVIEW_FREEZE.json', dict(
        status='INDEPENDENT_REVIEW_PASS_PENDING_ROOT_ACCEPTANCE', recorded_utc=now,
        nonauthor_review=True, reviewer_authored_targets=[], identified_selected_prerequisite_authorship=[],
        model='gpt-6.1-sol', model_reasoning_effort='max',
        author_final_manifest=rel(AUTHOR / 'final-freeze.json'),
        author_final_manifest_sha256=sha(AUTHOR / 'final-freeze.json'),
        verification_sha256=sha(HERE / 'verification.json'), report_sha256=sha(HERE / 'REPORT.md'),
        sources=sources, artifacts=artifacts, fresh_sources=22, mathematical_sources=20,
        mathematical_declarations=len(rows), auditor_declarations=0, reviewer_compiled_helpers=0,
        mathematical_loader_count=v['mathematical_stage_loader_count'], full_loader_and_header_count=v['full_native_loader_count'],
        accepted_prerequisite_pairs=v['reused_accepted_prerequisite_count'], changed_to_accepted_peer_paths=v['changed_author_old_paths_to_accepted_peers'],
        fixed_gate_hashes=len(before), author_fixed_files=preserved['author'],
        previous_fixed_artifacts=preserved['previous'], all_twenty_two_fresh_objects_equal_author_certified=True,
        earlier_proofs_rebuilt=False, entire_old_declaration_recensus=False,
        excluded_mutable_or_self_manifest_names=sorted(excluded),
        exclusions_explanation='Live orchestration/process/events/stderr/final-response files are not immutable proof evidence. Artifact manifest cannot hash itself and is bound here; the final manifest cannot hash itself. All static review code, reader inputs, logs, fresh objects, exact loader/census/provenance/preservation and result metadata are included.',
        product_native_flow_proved=True, original_upper_sublevel_comparison_proved=True,
        shared_critical_values_eliminated=False, conditional_isolated_interior_crossing_proved=True,
        simultaneous_shared_value_or_end_critical_crossing_proved=False,
        original_poincare_complete=False, root_acceptance_claimed=False))
    result = load(HERE / 'FINAL_REVIEW_FREEZE.json')
    assert all(sha(ROOT / name) == expected for name, expected in result['sources'].items())
    assert all(sha(ROOT / name) == expected for name, expected in result['artifacts'].items())
    print('FINAL INDEPENDENT REVIEW PASS', len(artifacts), 'frozen static artifacts;',
          len(sources), 'review source identities;', len(before), 'fixed inputs unchanged')


if __name__ == '__main__': main()
