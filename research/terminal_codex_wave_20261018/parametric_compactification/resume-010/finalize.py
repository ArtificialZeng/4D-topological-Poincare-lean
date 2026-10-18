"""Seal only the completed resume-010 independent original-map raw-entry review."""
from pathlib import Path
from datetime import datetime, timezone
import hashlib
import json

R = Path(__file__).resolve().parent
load = lambda p: json.loads(Path(p).read_text())
sha = lambda p: hashlib.sha256(Path(p).read_bytes()).hexdigest()
now = lambda: datetime.now(timezone.utc).isoformat()

def save(path, value):
    assert path.is_relative_to(R)
    path.write_text(json.dumps(value, indent=2, ensure_ascii=False) + '\n')

assert not (R / 'FINAL_FREEZE.json').exists()
native = load(R / 'evidence/native-verification.json')
comparison = load(R / 'evidence/provenance-and-census-comparison.json')
source_freeze = load(R / 'SOURCE_FREEZE.json')
assert native['pass'] and comparison['pass']
assert comparison['exact_author_all_owned_census_match']
assert comparison['previous_four_owner_census_exact_match']
assert comparison['old_dependency_source_object_provenance_exactly_equals_previous_accepted_review']
assert native['source_sha256'] == {n: d['sha256'] for n, d in source_freeze['sources'].items()}
for n, d in source_freeze['sources'].items():
    assert sha(d['source']) == d['sha256'], n

before = load(R / 'evidence/hashes-before.json')
assert before == load(R / 'evidence/hashes-after.json')
final_readonly = {p: sha(p) for p in before}
changed = [p for p in before if before[p] != final_readonly[p]]
assert not changed, changed
save(R / 'evidence/hashes-final-readonly.json', final_readonly)
steering = R.parent / 'STEERING.md'
steering_text = steering.read_text()
save(R / 'evidence/steering-at-handoff.json', {
    'path': str(steering), 'sha256': sha(steering), 'text': steering_text,
    'read_at_handoff_utc': now(),
    'interpretation': 'Prior resume-007/resume-008 assignments remain; the explicit user resume-010 assignment governs this bounded independent review.',
})
save(R / 'source-sha256.json', native['source_sha256'])

semantic = {
    'result': 'PASS_BOUNDED_STATED_THEOREMS',
    'mathematical_blockers': [],
    'new_source_read_in_full': str(source_freeze['sources']['HandleRawEntry']['source']),
    'new_source_lines': len(Path(source_freeze['sources']['HandleRawEntry']['source']).read_text().splitlines()),
    'previous_four_source_semantic_review': {
        'authority': str(R.parent / 'resume-009/root-acceptance.json'),
        'root_acceptance_sha256': source_freeze['previous_root_acceptance_sha256'],
        'four_sources_byte_identical': True,
        'controlled_artifacts_rechecked': source_freeze['previous_controlled_artifacts_rechecked'],
        'source_level_review_explicitly_reused': True,
        'all_four_actual_target_objects_recompiled': True,
        'fresh_objects_match_previous_accepted_objects': True,
        'all_four_owner_declaration_censuses_match_previous_accepted_census': True,
    },
    'original_parameter_is_actual_compact_open_C_U_X_injective_fixed_V_subtype': True,
    'actual_inclusion_nonempty_parameter_witness': True,
    'chart_range_neighborhood_open_contains_original_inclusion': True,
    'coordinate_small_neighborhood_open_contains_original_inclusion': True,
    'all_four_native_sup_norm_coordinates_error_lt_one_quarter': True,
    'whole_source_free_tail_bound_lt_five_derived': True,
    'wall_avoidance_from_same_original_map_injectivity_and_fixed_collar': True,
    'comparison_wall_point_in_original_domain_U_proved_from_expanded_chart': True,
    'actual_center_and_whole_preconnected_source_component_argument': True,
    'whole_source_side_bounds_and_proper_boundary_iff_derived': True,
    'raw_Emb2_injectivity_and_fixed_side_values_derived': True,
    'actual_continuous_raw_entry_into_any_actual_open_Emb2_neighborhood_constructed': True,
    'literal_original_chart_compatibility_and_inclusion_entry_proved': True,
    'actual_closed_embedding_and_ambient_U_frontier_conditions_derived': True,
    'accepted_actual_index_two_neighborhood_and_deformation_consumed': True,
    'actual_source_homeomorphism_and_closed_extension_consumers_used': True,
    'global_correction_same_original_h_precomposed_with_actual_homeomorphism': True,
    'arbitrary_global_compact_open_Q_control_from_actual_compact_time': True,
    'no_h_U_subset_U_premise': True,
    'no_caller_raw_entry_output_range_frontier_source_homeomorphism_or_wanted_deformation_certificate': True,
    'seven_terminal_conclusions': [
        'Zero time equals the same original parameter map.',
        'Every time slice is injective.',
        'Every point outside the interior of the actual compact handle in U retains its original value.',
        'Every point of the whole protected set D retains its original value.',
        'At time one the entire side block times the free-radius-one core has its literal original chart value.',
        'The original inclusion parameter remains inclusion throughout time.',
        'Every retained parameter and every actual unit-interval time lies in the prescribed global open Q.',
    ],
    'genuine_remaining_inputs': [
        'Hausdorff locally compact ambient X and original open domain U.',
        'Actual open partial homeomorphism from native Fin4 real sup-norm space into X, containing the entire closedBall5 in its source.',
        'The whole chart image of closedBall5 lies in the original U.',
        'The entire attaching-side boundary times the closed free-radius-five ball has chart image in the original fixed set V.',
        'Original parameter maps are actual continuous injective C(U,X) maps fixed on V.',
        'The chosen protected D has preimage in the original Source2 boundary, as explicitly stated by hD.',
        'The prescribed global compact-open Q contains the original inclusion.',
    ],
    'scope_clarifications': [
        'Generic output is joint continuity and injectivity; no IsEmbedding upgrade is inferred in arbitrary X. Actual embedding inputs retain that property under the constructed source homeomorphisms.',
        'The output does not assert blanket fixation of V beyond the stated D and exterior controls; the original input parameters fix V.',
        'Expanded chart/collar geometry is not produced from a closed pair by this batch.',
        'No uniform-handle source or subsequent producer is imported or reviewed.',
        'No full finite geometry/gluing, Edwards-Kirby, S2 or Poincare theorem is proved by this bounded node.',
    ],
}
verification = dict(native)
verification.update({
    'status': 'INDEPENDENT_REVIEW_PASS', 'pass': True,
    'role': 'Independent nonauthor full new-source semantic review and fresh five-source/native audit of the frozen original-map raw-entry producer.',
    'reviewer_authored_targets': [],
    'semantic_review': semantic,
    'author_manifest_sha256': source_freeze['author_manifest_sha256'],
    'author_final_freeze_sha256': source_freeze['author_final_freeze_sha256'],
    'author_verification_sha256': source_freeze['author_verification_sha256'],
    'independent_source_freeze_sha256': sha(R / 'SOURCE_FREEZE.json'),
    'native_verification_sha256': sha(R / 'evidence/native-verification.json'),
    'provenance_and_census_comparison_sha256': sha(R / 'evidence/provenance-and-census-comparison.json'),
    'report_sha256': sha(R / 'REPORT.md'), 'handoff_sha256': sha(R / 'HANDOFF.md'),
    'exact_author_native_declaration_census_match': True,
    'previous_four_fresh_objects_and_owner_census_match_root_accepted_review': True,
    'all_five_fresh_object_hashes_match_author': True,
    'old_cache_provenance_exactly_matches_prior_root_accepted_review': True,
    'native_compiled_public_noninternal_counts': comparison['compiled_public_noninternal_counts'],
    'author_lock_comparison': {
        k: comparison[k] for k in [
            'independent_tracked_hash_count', 'author_tracked_hash_count',
            'common_hash_count', 'common_hash_difference',
        ]
    },
    'final_readonly_recheck_hash_count': len(final_readonly),
    'final_readonly_recheck_unchanged': True,
    'fresh_source_objects': load(R / 'evidence/fresh-object-artifacts.json'),
    'no_fresh_reference_module_needed': True,
    'failed_Lean_invocations': [],
    'failed_read_only_shell_attempts': ['failed-read-attempt.json'],
    'all_prior_sources_and_evidence_readonly': True,
    'subsequent_uniform_handle_sources_imported': [],
    'steering_read_at_handoff': True,
    'root_acceptance_performed': False, 'root_acceptance_pending': True,
    'canonical_integration_performed': False,
    'write_scope': str(R), 'model': 'gpt-6.1-sol', 'model_reasoning_effort': 'max',
    'original_poincare_theorem_complete': False,
    'frozen_artifact_manifest': 'FINAL_FREEZE.json', 'recorded_utc': now(),
})
save(R / 'verification.json', verification)
save(R / 'progress.json', {
    'status': 'complete', 'milestone': 'independent_original_map_raw_entry_semantic_and_fresh_five_source_native_review_pass_frozen',
    'model': 'gpt-6.1-sol', 'reasoning_effort': 'max', 'reviewer_authored_targets': [],
    'write_scope': 'resume-010 only', 'semantic_blockers': [],
    'prior_four_source_semantic_review_root_accepted_and_reused': True,
    'fresh_source_count': native['fresh_source_count'],
    'all_compiled_declaration_count': native['all_compiled_declaration_count'],
    'public_noninternal_count': native['public_noninternal_count'],
    'private_count': native['private_count'], 'internal_count': native['internal_count'],
    'actual_loader_count': native['actual_loader_count'],
    'tracked_hash_count': native['tracked_hash_count'], 'diagnostic_count': 0,
    'target_fallbacks': [], 'root_acceptance_pending': True,
    'original_poincare_theorem_complete': False, 'updated_utc': now(),
})

excluded = {
    'events.jsonl', 'process.json', 'previous-process.json', 'stderr.log',
    'exit-code', 'exit-code.txt', 'exit_code', 'FINAL_FREEZE.json',
}
files = sorted(p for p in R.rglob('*') if p.is_file() and p.name not in excluded)
assert all(not p.is_symlink() for p in files)
artifacts = {str(p.relative_to(R)): {'sha256': sha(p), 'bytes': p.stat().st_size} for p in files}
final = {
    'status': 'FROZEN_INDEPENDENT_REVIEW_PASS', 'recorded_utc': now(),
    'role': verification['role'], 'model': 'gpt-6.1-sol', 'model_reasoning_effort': 'max',
    'write_scope': str(R), 'reviewer_authored_targets': [],
    'sources': source_freeze['sources'], 'fresh_objects': verification['fresh_source_objects'],
    'verification_sha256': sha(R / 'verification.json'),
    'source_freeze_sha256': sha(R / 'SOURCE_FREEZE.json'),
    'report_sha256': sha(R / 'REPORT.md'), 'handoff_sha256': sha(R / 'HANDOFF.md'),
    'previous_review_authority': str(R.parent / 'resume-009/root-acceptance.json'),
    'previous_review_root_acceptance_sha256': source_freeze['previous_root_acceptance_sha256'],
    'final_readonly_recheck': {
        'tracked_files': len(final_readonly), 'unchanged': True,
        'snapshot': 'evidence/hashes-final-readonly.json',
        'snapshot_sha256': sha(R / 'evidence/hashes-final-readonly.json'),
    },
    'controlled_artifact_count': len(artifacts), 'artifacts': artifacts,
    'excluded_orchestrator_runtime_names_and_self': sorted(excluded),
    'root_acceptance_performed': False, 'canonical_integration_performed': False,
    'original_poincare_theorem_complete': False,
}
save(R / 'FINAL_FREEZE.json', final)
assert all(sha(R / p) == d['sha256'] for p, d in artifacts.items())
print(json.dumps({
    'result': verification['status'], 'fresh_sources': native['fresh_source_count'],
    'all_declarations': native['all_compiled_declaration_count'],
    'public_noninternal': native['public_noninternal_count'],
    'native_loader': native['actual_loader_count'], 'unchanged_readonly_hashes': len(final_readonly),
    'controlled_artifacts_frozen': len(artifacts),
    'verification_sha256': sha(R / 'verification.json'),
    'final_freeze_sha256': sha(R / 'FINAL_FREEZE.json'),
}))
