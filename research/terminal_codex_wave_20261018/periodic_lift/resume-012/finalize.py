"""Bind independent semantic findings to the completed fresh15/native gate.
No proof build is repeated, and every write is confined to this resume directory.
"""
from pathlib import Path
from datetime import datetime, timezone
import hashlib
import json

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[3]
AUTHOR = ROOT / 'research/parallel_codex/edwards_kirby_uniform_handle_step'


def sha(p):
    return hashlib.sha256(Path(p).read_bytes()).hexdigest()


def load(p):
    return json.loads(Path(p).read_text())


def rel(p):
    return str(Path(p).relative_to(ROOT))


def save(name, value):
    (HERE / name).write_text(json.dumps(value, indent=2, ensure_ascii=False) + '\n')


def main():
    v = load(HERE / 'verification.json')
    assert v['pass'] and v['all_stages_exit_zero']
    assert v['fresh_sources'] == 15 and v['compiled_declarations'] == 328
    assert v['internal_count'] == 191 and v['private_count'] == 78
    assert v['actual_loader_count'] == 5620 and v['prerequisite_count'] == 5605
    assert v['all_fresh_objects_equal_author_certified']
    assert v['reviewer_compiled_helper_declarations'] == 0
    before = load(HERE / 'hashes-before.json')
    assert before == load(HERE / 'hashes-after.json')
    for name, expected in before.items():
        assert sha(ROOT / name) == expected, ('Fixed input changed', name)
    preserved = {}
    for label in ['author', 'previous']:
        fixed = load(HERE / (label + '-before.json'))
        assert fixed == load(HERE / (label + '-after.json'))
        for name, expected in fixed.items():
            assert sha(ROOT / name) == expected, ('Prior fixed evidence changed', name)
        preserved[label] = len(fixed)
    af = load(AUTHOR / 'FINAL_FREEZE.json')
    assert af['status'] == 'AUTHOR_FINAL_FREEZE'
    assert sha(AUTHOR / 'FINAL_FREEZE.json') == v['author_final_manifest_sha256']
    for name, expected in af['hashes'].items():
        assert sha(ROOT / name) == expected
    fresh = load(HERE / 'fresh-object-identities.json')
    assert len(fresh) == 15
    for record in fresh.values():
        assert sha(ROOT / record['source']) == record['source_sha256']
        assert sha(ROOT / record['object']) == record['sha256'] == record['author_certified_sha256']
    rows = load(HERE / 'compiled-declarations.json')
    assert len(rows) == 328 and len({r['name'] for r in rows}) == 328
    assert sum(r['private'] and r['internal'] for r in rows) == 78
    assert all(not any(r[n] for n in ['own_axiom', 'unsafe', 'partial', 'implemented_by']) for r in rows)
    assert {a for r in rows for a in r['axioms']} == {'propext', 'Classical.choice', 'Quot.sound'}
    for m in v['source_order']:
        assert (HERE / (m + '.log')).read_bytes() == b''
    assert (HERE / 'AuditHelperOwnership.log').read_text() == 'HELPER_TOTAL\t0\n'
    author_hashes = load(AUTHOR / 'evidence/hashes-before.json')
    extra = set(before) - set(author_hashes)
    missing = set(author_hashes) - set(before)
    assert len(extra) == 505 and missing == {'research/build435stable/verify-current.py'}
    save('gate-preservation-scope.json', dict(
        independent_fixed_count=len(before), author_fixed_count=len(author_hashes),
        additional_fixed_inputs=sorted(extra), author_inputs_not_executed=sorted(missing),
        explanation='Added accepted identity metadata, current review helpers and old fixed review evidence. The author external parser is not executed; its parser logic is copied in the frozen review gate. No mutable orchestration/event/global status input is added.'))
    steering = HERE.parent / 'STEERING.md'
    steering_text = steering.read_text()
    assert 'resume-012' in steering_text
    now = datetime.now(timezone.utc).isoformat()
    save('steering-observation.json', dict(source=rel(steering), sha256=sha(steering),
        text=steering_text, reread_utc=now,
        interpretation='Current steering explicitly assigns this resume-012 independent review; all earlier task outputs read-only.'))
    v.update(
        status='INDEPENDENT_REVIEW_PASS_PENDING_ROOT_ACCEPTANCE',
        review_assignment_complete=True,
        independent_mathematical_review=True,
        independent_mathematical_review_complete=True,
        complete_target_sources_read=v['source_order'],
        mathematical_review_pass=True,
        source_defects=[],
        mathematical_findings={
            'all_fin5_indices_including_empty_side_and_empty_free': True,
            'literal_fin4_sup_norm_and_whole_coordinate_boundary': True,
            'genuine_compact_open_embedding_coordinate_homeomorphism': True,
            'actual_local_deformations_produced_from_five_native_theorems': True,
            'explicit_inclusion_and_nonempty_neighborhood_witnesses': True,
            'raw_range_and_error_neighborhoods_constructed_in_original_topology': True,
            'whole_source_error_lt_one_quarter_derived': True,
            'wall_exclusion_uses_same_original_map_and_its_injectivity': True,
            'proper_attaching_boundary_derived_by_connectedness': True,
            'no_coordinatewise_or_fiberwise_interior_assumption': True,
            'frontier_condition_derived_from_actual_ambient_open_chart': True,
            'source_homeomorphisms_and_both_joint_continuities_produced': True,
            'exact_accepted_closed_identity_extension_consumed': True,
            'global_injectivity_from_same_h_homeomorphism_precomposition': True,
            'whole_source_boundary_relative_to_original_map': True,
            'protected_D_and_outside_support_original_values_all_time': True,
            'inclusion_parameter_stationary_all_time': True,
            'arbitrary_original_Q_control_by_actual_compact_time_shrink': True,
            'closed_free_annulus_ge_one_and_strict_core_margin': True,
            'actual_open_Vplus_contains_D_union_A': True,
            'continuous_endpoint_into_actual_new_fixed_space': True,
            'literal_time_one_endpoint_and_exact_next_inclusion': True,
            'global_model_continuous_injective_distinguished_from_IsEmbedding': True,
            'old_V_subset_Vplus_not_claimed': True,
            'no_final_output_certificate_premise': True,
        },
        exact_terminal='EdwardsKirbyUniformHandle.exists_protected_uniform_handle_step',
        next_consumer='EdwardsKirbyFiniteComposition.LocalDeformation / exists_finite_controlled_composition',
        next_consumer_scope='Source-level compatibility with accepted finite assembly after time/parameter swap; no formal packager or finite geometry sequence is claimed in these targets.',
        remaining_geometric_inputs=[
            'Expanded actual ambient open chart containing the full radius5 cube, with its image inside original U',
            'Whole fixed attaching collar with freeSize<=5 in open V',
            'Actual protected trace on full source boundary',
            'D subset V and separation from the closed free annulus',
            'Literal placement of A in freeSize<1'],
        no_global_EK_Lees_S2_Poincare_claim=True,
        author_fixed_file_count=preserved['author'],
        previous_fixed_artifact_count=preserved['previous'],
        final_preservation_recheck_pass=True,
        private_internal_intersection=78,
        noninternal_count=137,
        author_final_freeze_rechecked_at_handoff=True,
        source_line_count=1944,
        report='REPORT.md', handoff='HANDOFF.md',
        source_manifest='source-sha256.json', artifact_manifest='artifact-sha256.json',
        final_freeze='FINAL_REVIEW_FREEZE.json',
        root_acceptance_claimed=False, recorded_utc=now)
    save('verification.json', v)
    progress = load(HERE / 'progress.json')
    progress.update(status='INDEPENDENT_REVIEW_PASS_PENDING_ROOT_ACCEPTANCE', complete=True,
        milestone='Independent full15-source mathematical review and fresh official435/all328/std3/safety gate complete. Actual5620 loader selects all15 new objects plus5605 exact accepted prerequisites; source/object/artifact/config and earlier evidence preservation rechecked. Final report/verification/source/artifact freeze delivered. Explicit geometric inputs remain; root acceptance separate.',
        compiled_declarations=328, internal_count=191, private_count=78,
        actual_loader_count=5620, report='REPORT.md', verification='verification.json',
        final_freeze='FINAL_REVIEW_FREEZE.json', root_acceptance_claimed=False, updated=now)
    save('progress.json', progress)
    assert sum(len((ROOT / record['source']).read_text().splitlines())
               for record in v['sources'].values()) == 1944
    sources = {record['source']: record['sha256'] for record in v['sources'].values()}
    for p in sorted(HERE.rglob('*')):
        if p.is_file() and p.suffix in ['.lean', '.py']:
            sources[rel(p)] = sha(p)
    save('source-sha256.json', sources)
    excluded = {'events.jsonl', 'process.json', 'previous-process.json', 'stderr.log',
                'FINAL.txt', 'exit.json', 'artifact-sha256.json', 'FINAL_REVIEW_FREEZE.json'}
    artifacts = {rel(p): sha(p) for p in sorted(HERE.rglob('*'))
                 if p.is_file() and p.name not in excluded}
    save('artifact-sha256.json', artifacts)
    artifacts[rel(HERE / 'artifact-sha256.json')] = sha(HERE / 'artifact-sha256.json')
    save('FINAL_REVIEW_FREEZE.json', dict(
        status='INDEPENDENT_REVIEW_PASS_PENDING_ROOT_ACCEPTANCE', recorded_utc=now,
        model='gpt-6.1-sol', model_reasoning_effort='max', nonauthor_review=True,
        reviewer_authored_targets=[], authoring_roles=v['authoring_roles'],
        author_final_manifest=rel(AUTHOR / 'FINAL_FREEZE.json'),
        author_final_manifest_sha256=sha(AUTHOR / 'FINAL_FREEZE.json'),
        verification_sha256=sha(HERE / 'verification.json'), report_sha256=sha(HERE / 'REPORT.md'),
        sources=sources, artifacts=artifacts,
        fresh_targets=15, owned_declarations=328, internal_count=191, private_count=78,
        compiled_reviewer_helper_declarations=0,
        actual_loader_count=5620, accepted_prerequisite_count=5605,
        prerequisite_classification=v['prerequisite_classification'],
        fixed_gate_hashes=len(before), author_fixed_files=preserved['author'],
        previous_fixed_artifacts=preserved['previous'],
        dependencies_rebuilt=False, entire_old_canonical_axiom_recensus=False,
        all_fifteen_objects_equal_author_certified=True,
        excluded_mutable_or_self_manifest_names=sorted(excluded),
        exclusions_explanation='Live orchestration/event/process/stderr/final-response files are not immutable proof evidence. Artifact manifest cannot hash itself and is bound here; the final manifest cannot hash itself. All static review sources, scripts, logs, objects, loader/census/provenance/preservation/result metadata are included.',
        root_acceptance_claimed=False, geometric_inputs_fully_produced=False,
        full_original_theorem_proved=False, original_poincare_complete=False))
    freeze = load(HERE / 'FINAL_REVIEW_FREEZE.json')
    assert all(sha(ROOT / name) == expected for name, expected in freeze['sources'].items())
    assert all(sha(ROOT / name) == expected for name, expected in freeze['artifacts'].items())
    print('FINAL INDEPENDENT REVIEW PASS', len(artifacts), 'frozen static artifacts;',
          len(sources), 'review source identities;', len(before), 'fixed inputs unchanged')


if __name__ == '__main__':
    main()
