"""Freeze the completed independent review; write only this resume directory.

The initially-empty-prefix build is deliberately not rerun. Verify its static
inputs and preserved files again, then bind the semantic report to the evidence.
"""
from pathlib import Path
from datetime import datetime, timezone
import hashlib
import json

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[3]
AUTHOR = ROOT / 'research/parallel_codex/edwards_kirby_finite_composition'


def sha(p):
    return hashlib.sha256(Path(p).read_bytes()).hexdigest()


def load(p):
    return json.loads(Path(p).read_text())


def rel(p):
    return str(Path(p).relative_to(ROOT))


def save(name, value):
    (HERE / name).write_text(json.dumps(value, indent=2, ensure_ascii=False) + '\n')


def main():
    before = load(HERE / 'hashes-before.json')
    assert before == load(HERE / 'hashes-after.json')
    for name, expected in before.items():
        assert sha(ROOT / name) == expected, ('Fixed gate input changed', name)
    preservation = {}
    for label in ['author', 'previous']:
        fixed = load(HERE / (label + '-before.json'))
        assert fixed == load(HERE / (label + '-after.json'))
        for name, expected in fixed.items():
            assert sha(ROOT / name) == expected, ('Preserved artifact changed', name)
        preservation[label] = len(fixed)
    author_freeze = load(AUTHOR / 'FINAL_FREEZE.json')
    for name, expected in author_freeze['files'].items():
        assert sha(AUTHOR / name) == expected
    source = AUTHOR / 'LocalDeformationComposition.lean'
    assert sha(source) == author_freeze['source_sha256']
    v = load(HERE / 'verification.json')
    rows = load(HERE / 'compiled-declarations.json')
    assert v['pass'] and v['all_stages_exit_zero']
    assert len(rows) == v['compiled_declaration_count'] == 65
    assert sum(r['internal'] for r in rows) == 28
    assert sum(r['private'] for r in rows) == 0
    assert len(load(HERE / 'actual-loader.json')) == 3037
    assert len(load(HERE / 'cache-reuse.json')) == 3036
    assert (HERE / 'LocalDeformationComposition.log').read_bytes() == b''
    assert (HERE / 'AuditHelperOwnership.log').read_text() == 'HELPER_TOTAL\t0\n'
    assert sha(HERE / 'objects/LocalDeformationComposition.olean') == v['fresh_object_sha256']
    now = datetime.now(timezone.utc).isoformat()
    steering = HERE.parent / 'STEERING.md'
    steering_text = steering.read_text()
    assert 'resume-007' in steering_text
    steering_observation = dict(
        source=rel(steering), sha256=sha(steering), text=steering_text,
        reread_utc=now,
        interpretation='Stale resume-007 assignment; later explicit resume-011 user task governs. No earlier task resumed; all new review writes confined to resume-011.')
    save('steering-observation.json', steering_observation)
    consumer = load(HERE / 'consumer-observation.json')
    consumer_current = {
        name: sha(ROOT / consumer[name])
        for name in ['consumer', 'definitions_source']
    }
    consumer['handoff_source_hashes'] = consumer_current
    consumer['observed_sources_unchanged_at_handoff'] = (
        consumer_current['consumer'] == consumer['source_sha256'] and
        consumer_current['definitions_source'] == consumer['definitions_source_sha256'])
    save('consumer-observation.json', consumer)
    v.update(
        status='INDEPENDENT_REVIEW_PASS_PENDING_ROOT_ACCEPTANCE',
        review_assignment_complete=True,
        root_acceptance_claimed=False,
        mathematical_review_pass=True,
        mathematical_findings={
            'actual_original_open_domain_constructed': True,
            'basepoint_in_constructed_domain': True,
            'unchanged_first_parameter_and_actual_intermediate_endpoint': True,
            'exact_matching_homotopy_endpoints': True,
            'endpoint_base_normalized_in_actual_target_type': True,
            'stationarity_ambient_compatibility_derived_from_first_step': True,
            'trans_value_samples_actual_supplied_families': True,
            'arbitrary_common_predicate_preserved': True,
            'transitive_relation_to_original_value_preserved': True,
            'finite_n_plus_one_steps_requires_only_k_le_n_operators': True,
            'globally_indexed_carrier_basepoint_data_is_bookkeeping': True,
            'nonempty_chain_not_zero_step_theorem': True,
            'genuine_nonconstant_example_original_one_endpoint_four': True,
            'conditional_local_operator_inputs_not_final_homotopy_assumption': True,
            'named_consumer_source_interface_compatible': True,
        },
        named_consumer=consumer['observed_theorem'],
        consumer_review_scope=consumer['scope'],
        consumer_imported_or_fresh_geometry_audited=False,
        common_controls_and_actual_geometric_steps_remain_caller_obligations=True,
        author_fixed_file_count=preservation['author'],
        previous_fixed_artifact_count=preservation['previous'],
        final_preservation_recheck_pass=True,
        report='REPORT.md',
        handoff='HANDOFF.md',
        complete_owned_declaration_census='compiled-declarations.json',
        source_manifest='source-sha256.json',
        artifact_manifest='artifact-sha256.json',
        final_freeze='FINAL_REVIEW_FREEZE.json',
        steering_observation='steering-observation.json',
        recorded_utc=now)
    save('verification.json', v)
    progress = load(HERE / 'progress.json')
    progress.update(
        status='INDEPENDENT_REVIEW_PASS_PENDING_ROOT_ACCEPTANCE', complete=True,
        milestone='Independent full semantic review and official435 fresh whole-source gate complete. All65 owned declarations/std3/safety passed; actual3037 loader matches native closure; exact fixed-input and earlier-output preservation rechecked. Report, verification and final source/artifact freeze delivered. Conditional finite assembly only; root acceptance separate.',
        compiled_declarations=65, internal_declarations=28, private_declarations=0,
        actual_loader_count=3037, report='REPORT.md', verification='verification.json',
        final_freeze='FINAL_REVIEW_FREEZE.json', root_acceptance_claimed=False,
        updated=now)
    save('progress.json', progress)
    sources = {rel(source): sha(source)}
    for p in sorted(HERE.rglob('*')):
        if p.is_file() and p.suffix in ['.lean', '.py']:
            sources[rel(p)] = sha(p)
    author_audit = AUTHOR / 'evidence/AllDeclarations.lean'
    sources[rel(author_audit)] = sha(author_audit)
    save('source-sha256.json', sources)
    excluded_names = {
        'events.jsonl', 'process.json', 'previous-process.json', 'stderr.log',
        'FINAL.txt', 'exit.json', 'artifact-sha256.json', 'FINAL_REVIEW_FREEZE.json',
    }
    artifacts = {
        rel(p): sha(p) for p in sorted(HERE.rglob('*'))
        if p.is_file() and p.name not in excluded_names
    }
    save('artifact-sha256.json', artifacts)
    artifacts[rel(HERE / 'artifact-sha256.json')] = sha(HERE / 'artifact-sha256.json')
    save('FINAL_REVIEW_FREEZE.json', dict(
        status='INDEPENDENT_REVIEW_PASS_PENDING_ROOT_ACCEPTANCE',
        recorded_utc=now, model='gpt-6.1-sol', model_reasoning_effort='max',
        nonauthor_review=True, author_is_root=True, reviewer_authored_targets=[],
        reviewed_source=rel(source), source_sha256=sha(source),
        verification_sha256=sha(HERE / 'verification.json'),
        report_sha256=sha(HERE / 'REPORT.md'),
        fresh_target_object_sha256=v['fresh_object_sha256'],
        artifacts=artifacts, sources=sources,
        compiled_declarations=65, internal_declarations=28, private_declarations=0,
        compiled_reviewer_helper_declarations=0,
        actual_loader_count=3037, native_prerequisites=3036,
        fixed_gate_hashes=len(before), author_fixed_files=preservation['author'],
        previous_fixed_artifacts=preservation['previous'],
        excluded_mutable_or_self_manifest_names=sorted(excluded_names),
        exclusions_explanation='Live orchestration/process/event/stderr/final-response files are mutable and are not proof evidence. Artifact manifest cannot contain its own hash; it is bound here. This final manifest cannot contain its own hash. All static review sources, logs, objects, metadata and preservation snapshots are included.',
        root_acceptance_claimed=False, geometric_EK_proved=False,
        original_poincare_complete=False))
    freeze = load(HERE / 'FINAL_REVIEW_FREEZE.json')
    assert all(sha(ROOT / name) == expected for name, expected in freeze['artifacts'].items())
    assert all(sha(ROOT / name) == expected for name, expected in freeze['sources'].items())
    print('FINAL INDEPENDENT REVIEW PASS', len(artifacts), 'frozen static artifacts;',
          len(sources), 'source identities;', len(before), 'fixed inputs unchanged')


if __name__ == '__main__':
    main()
