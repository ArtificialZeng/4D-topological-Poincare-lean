"""Freeze the independent native comparison review, writing only resume-013.
The completed whole-source gate is not rerun; all fixed inputs are rechecked.
"""
from pathlib import Path
from datetime import datetime, timezone
import hashlib, json

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[3]
AUTHOR = ROOT / 'research/terminal_codex_wave_20261018/proper_joint_handles/resume-008'
sha = lambda p: hashlib.sha256(Path(p).read_bytes()).hexdigest()
load = lambda p: json.loads(Path(p).read_text())
rel = lambda p: str(Path(p).relative_to(ROOT))


def save(name, value):
    (HERE / name).write_text(json.dumps(value, indent=2, ensure_ascii=False) + '\n')


def main():
    v = load(HERE / 'verification.json')
    assert v['pass'] and v['all_stages_exit_zero']
    assert v['fresh_whole_source_count'] == 12 and v['mathematical_declarations'] == 97
    assert v['compiled_declaration_count'] == 97 and v['auditor_declarations'] == 0
    assert v['private_count'] == 5 and v['internal_count'] == 16
    assert v['full_native_loader_count'] == 7208 and v['mathematical_stage_loader_count'] == 7206
    assert v['source_header_count'] == 7208 and v['reused_accepted_prerequisite_count'] == 7196
    assert v['changed_author_old_paths_to_accepted_peers'] == 49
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
    fresh = load(HERE / 'fresh-object-identities.json'); assert len(fresh) == 12
    for record in fresh.values():
        assert sha(ROOT / record['source']) == record['source_sha256']
        assert sha(ROOT / record['object']) == record['sha256'] == record['certified_author_sha256']
    rows = load(HERE / 'compiled-declarations.json')
    assert len(rows) == len({r['name'] for r in rows}) == 97
    assert sum(r['private'] and r['internal'] for r in rows) == 5
    assert all(not any(r[n] for n in ['own_axiom', 'unsafe', 'partial', 'implemented_by']) for r in rows)
    assert {a for r in rows for a in r['axioms']} == {'propext', 'Classical.choice', 'Quot.sound'}
    owners = load(HERE / 'module-census.json')
    assert all(owners[n] == 0 for n in frozen['auditors'])
    for name in frozen['mathematical_source_order']:
        assert (HERE / (name + '.log')).read_bytes() == b''
    assert (HERE / 'NativeComparisonAuditCheck.log').read_text().strip() == 'AUDIT_MODULE_DECLARATIONS\t0'
    assert load(HERE / 'supplier-comparison.json')['exact_old_conclusion_and_inputs_after_new_conjunct_projection']
    refs = load(HERE / 'semantic-reference-source-lock.json')
    assert all(sha(ROOT / name) == record['sha256'] for name, record in refs.items())
    assert not load(HERE / 'accepted-provenance.json')['additionally_locked_trace_metadata_without_prior_proof_receipt']
    steering = HERE.parent / 'STEERING.md'; steering_text = steering.read_text()
    assert 'resume-013' in steering_text
    now = datetime.now(timezone.utc).isoformat()
    save('steering-observation.json', dict(source=rel(steering), sha256=sha(steering),
        text=steering_text, reread_utc=now,
        interpretation='Current task explicitly assigns resume-013 native comparison/suspension nonauthor review; earlier work remains frozen.'))
    math_lines = sum(len((ROOT / frozen['sources'][n]['source']).read_text().splitlines())
                     for n in frozen['mathematical_source_order'])
    all_lines = sum(len((ROOT / record['source']).read_text().splitlines()) for record in frozen['sources'].values())
    assert math_lines == 1154 and all_lines == 1197
    v.update(
        status='INDEPENDENT_REVIEW_PASS_PENDING_ROOT_ACCEPTANCE', review_assignment_complete=True,
        independent_mathematical_review=True, independent_mathematical_review_complete=True,
        mathematical_review_pass=True, source_defects=[],
        complete_source_bodies_read=frozen['source_order'], source_line_count=all_lines,
        mathematical_source_line_count=math_lines,
        actual_loader_count=7208, actual_mathematical_loader_count=7206,
        loader_count_explanation='Full reader imports both fresh zero-declaration auditors: 7196 accepted prerequisites + 10 fresh math + 2 fresh auditors = 7208. The author/math-stage root omits the two auditors and is7206. Both match their recursively resolved source headers.',
        private_internal_intersection=5, noninternal_count=81,
        mathematical_findings={
            'literal_same_original_W_and_native_J_prod_real_model': True,
            'product_boundary_exact_original_ends_times_real': True,
            'no_boundaryless_W_or_product_assumption': True,
            'interior_genuine_partial_coordinates_only_at_spatial_interior': True,
            'nonzero_spatial_direction_v_zero_parameter_selected': True,
            'actual_zero_parameter_tangent_proved_from_coordinate_formula': True,
            'actual_spatial_slice_rate_minus_one': True,
            'original_end_values_proved_in_original_regular_bands': True,
            'bottom_top_actual_full_W_collars_and_native_fields': True,
            'spatial_constant_shift_rate_proved': True,
            'partition_preserves_rate_zero_time_and_both_end_tangency': True,
            'actual_compact_tsupport_not_noncompact_naive_suspension': True,
            'actual_comparison_F_and_parameter_slope_g_minus_r_minus_epsilon': True,
            'joint_rate_spatial_plus_time_chain_rule_proved': True,
            'actual_chi_rho_and_smoothTransition_temporal_cutoffs_constructed': True,
            'exact_compact_active_projection_of_chi_tsupport': True,
            'zero_joint_rate_on_entire_exact_comparison_strip': True,
            'time_bounds_global_and_unit_only_on_compact_active_times_unit_interval': True,
            'spatial_zero_outside_active_all_parameters': True,
            'spatial_zero_on_original_Deep_only_stated_minus_one_to_two_window': True,
            'literal_original_supplier_signature_retained_after_new_conjunct_projection': True,
            'single_original_supplier_call_reuses_every_original_witness_and_control': True,
            'genuine_compatible_puncture_smoothing_c_hc_and_Type0_retained': True,
            'actual_rounded_nonempty_witness_and_simultaneous_disjoint_supports_retained': True,
            'isolated_band_and_original_end_regularities_conditional_inside_output': True,
            'no_wanted_flow_or_endpoint_value_hidden_in_input_fields': True,
        },
        prerequisite_authorship_disclosure='This reviewer authored no target and identified no authored proof in the selected proper-handle prerequisite closure. Earlier E-K proof work is not imported; own prior gate code is mechanical reuse only.',
        terminal_producer='Poincare4D.NativeComparisonTransport.exists_native_comparison_suspension',
        actual_original_supplier='Poincare4D.NativeComparisonTransport.exists_actual_joint_handles_and_native_comparison_suspensions',
        next_missing_consumer='Full-neighborhood native product-model local integral curves for this Z, with separate-end invariance and joint dependence; then continuation/completeness, time tracking, endpoint inverse maps and rounded-to-original-upper comparison.',
        shared_critical_values_eliminated=False, product_native_flow_proved=False,
        original_upper_sublevel_comparison_proved=False, critical_crossing_proved=False,
        original_poincare_complete=False, root_acceptance_claimed=False,
        author_fixed_file_count=preserved['author'], previous_fixed_artifact_count=preserved['previous'],
        final_preservation_recheck_pass=True, author_final_freeze_rechecked_at_handoff=True,
        report='REPORT.md', handoff='HANDOFF.md', source_manifest='source-sha256.json',
        artifact_manifest='artifact-sha256.json', final_freeze='FINAL_REVIEW_FREEZE.json', recorded_utc=now)
    save('verification.json', v)
    progress = load(HERE / 'progress.json')
    progress.update(status='INDEPENDENT_REVIEW_PASS_PENDING_ROOT_ACCEPTANCE', complete=True,
        milestone='Independent whole12-source mathematical review and official435 native all97/std3/strict-safety gate complete, both compiled auditors own0. Exact7206 math/7208 full loader split explained;7196 accepted pairs and49 path replacements verified. All73747 fixed inputs plus66 author/525 earlier files preserved; final report and source/artifact freeze delivered. Product flow, endpoint comparison, shared-critical crossing and Poincare remain absent. Root acceptance separate.',
        compiled_declarations=97, auditor_declarations=0, full_loader_count=7208,
        mathematical_loader_count=7206, report='REPORT.md', verification='verification.json',
        final_freeze='FINAL_REVIEW_FREEZE.json', root_acceptance_claimed=False, updated=now)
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
        sources=sources, artifacts=artifacts, fresh_sources=12, mathematical_sources=10,
        mathematical_declarations=97, auditor_declarations=0, reviewer_compiled_helpers=0,
        mathematical_loader_count=7206, full_loader_and_header_count=7208,
        accepted_prerequisite_pairs=7196, changed_to_accepted_peer_paths=49,
        fixed_gate_hashes=len(before), author_fixed_files=preserved['author'],
        previous_fixed_artifacts=preserved['previous'], all_twelve_fresh_objects_equal_author_certified=True,
        earlier_proofs_rebuilt=False, entire_old_declaration_recensus=False,
        excluded_mutable_or_self_manifest_names=sorted(excluded),
        exclusions_explanation='Live orchestration/process/events/stderr/final-response files are not immutable proof evidence. Artifact manifest cannot hash itself and is bound here; the final manifest cannot hash itself. All static review code, reader inputs, logs, fresh objects, exact loader/census/provenance/preservation and result metadata are included.',
        product_native_flow_proved=False, original_upper_sublevel_comparison_proved=False,
        shared_critical_values_eliminated=False, critical_crossing_proved=False,
        original_poincare_complete=False, root_acceptance_claimed=False))
    result = load(HERE / 'FINAL_REVIEW_FREEZE.json')
    assert all(sha(ROOT / name) == expected for name, expected in result['sources'].items())
    assert all(sha(ROOT / name) == expected for name, expected in result['artifacts'].items())
    print('FINAL INDEPENDENT REVIEW PASS', len(artifacts), 'frozen static artifacts;',
          len(sources), 'review source identities;', len(before), 'fixed inputs unchanged')


if __name__ == '__main__': main()
