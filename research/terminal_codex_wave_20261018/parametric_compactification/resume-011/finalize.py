"""Seal only resume-011's completed independent derived-cell pair review."""
from pathlib import Path
from datetime import datetime, timezone
import hashlib
import json

R = Path(__file__).resolve().parent
ROOT = R.parents[3]
load = lambda p: json.loads(Path(p).read_text())
sha = lambda p: hashlib.sha256(Path(p).read_bytes()).hexdigest()
now = lambda: datetime.now(timezone.utc).isoformat()

def save(path, value):
    assert path.is_relative_to(R)
    path.write_text(json.dumps(value, indent=2, ensure_ascii=False) + '\n')

assert not (R / 'FINAL_FREEZE.json').exists()
native = load(R / 'evidence/native-verification.json')
comparison = load(R / 'evidence/provenance-and-census-comparison.json')
sf = load(R / 'SOURCE_FREEZE.json')
extraction = load(R / 'coordinate-extraction-review.json')
reading = load(R / 'reference-and-source-review.json')
assert native['pass'] and comparison['pass'] and extraction['pass']
assert comparison['exact_all_owned_author_native_census_match']
assert comparison['all_twenty_fresh_objects_byte_identical_to_author']
assert comparison['recursive_headers_native_loader_exact_set_match']
assert comparison['failed_reference_module_absent_from_headers_and_loader']
assert reading['all_fourteen_task_sources_read_whole'] and reading['all_six_fresh_reference_sources_read_whole']
for n, d in sf['sources'].items():
    assert sha(d['source']) == d['sha256'], n

before = load(R / 'evidence/hashes-before.json')
assert before == load(R / 'evidence/hashes-after.json')
final_readonly = {p: sha(ROOT / p) for p in before}
assert before == final_readonly, [p for p in before if before[p] != final_readonly[p]]
save(R / 'evidence/hashes-final-readonly.json', final_readonly)
overlay = load(R / 'evidence/native-cache-overlay.json')
actual_overlay = {
    str(p.relative_to(R)): {
        'link_target': str(p.readlink()), 'physical_path': str(p.resolve()), 'sha256': sha(p),
    }
    for p in (R / 'objects').rglob('*') if p.is_symlink()
}
assert actual_overlay == overlay
fresh_objects = load(R / 'evidence/fresh-object-artifacts.json')
for n, files in fresh_objects.items():
    for p, h in files.items():
        assert Path(p).is_relative_to(R / 'objects') and not Path(p).is_symlink()
        assert sha(p) == h, n

old = R.parent / 'resume-010'
oa = load(old / 'root-acceptance.json')
assert sha(old / 'verification.json') == oa['verification_sha256']
assert sha(old / 'FINAL_FREEZE.json') == oa['freeze_sha256']
old_freeze = load(old / 'FINAL_FREEZE.json')
for p, d in old_freeze['artifacts'].items():
    assert sha(old / p) == d['sha256'], p
save(R / 'evidence/prior-review-preservation.json', {
    'previous_review': str(old), 'root_acceptance_sha256': sha(old / 'root-acceptance.json'),
    'controlled_artifacts_rechecked': len(old_freeze['artifacts']), 'unchanged': True,
    'recorded_utc': now(),
})
steering = R.parent / 'STEERING.md'
save(R / 'evidence/steering-at-handoff.json', {
    'path': str(steering), 'sha256': sha(steering), 'text': steering.read_text(),
    'read_at_handoff_utc': now(),
    'interpretation': 'Only prior resume-007/resume-008 assignments remain in this file; the explicit user resume-011 assignment governs the bounded independent review.',
})
save(R / 'source-sha256.json', {n: d['sha256'] for n, d in sf['sources'].items()})

semantic = {
    'result': 'PASS_BOUNDED_ACTUAL_INDEX_TWO_TOPOLOGICAL_PAIR',
    'mathematical_blockers': [],
    'reviewer_authored_task_sources': [],
    'whole_task_source_count_read': len(sf['task_modules']),
    'whole_fresh_reference_source_count_read': len(sf['reference_modules']),
    'whole_task_lines_read': reading['task_lines'],
    'whole_fresh_reference_lines_read': reading['fresh_reference_lines'],
    'actual_original_derived_cell_and_lower_face_trace_preserved': True,
    'lowerTrace_equals_preceding_cardinality_filtration_proved': True,
    'actual_lower_upper_centroid_flag_link_join_proved': True,
    'actual_cone_face_filters_cover_support_and_single_center_overlap_proved': True,
    'global_barycentric_maximum_and_entire_base_tie_characterizations_proved': True,
    'actual_lowerTrace_exactly_proper_lower_face_coordinate_tie': True,
    'actual_positive_mass_normalized_projections_constructed': True,
    'actual_rational_recombination_with_positive_denominator': True,
    'literal_recombine_projections_and_projections_recombine_inverse_identities': True,
    'generic_actualProductEquiv_and_Homeomorph_constructed': True,
    'forward_continuity_and_actual_compactness_derive_inverse_continuity': True,
    'entire_lower_factor_base_times_entire_upper_factor_trace_iff': True,
    'actual_triangle_boundary_lower_link_PL_one_sphere_recognized': True,
    'actual_interior_triangle_upper_link_PL_one_sphere_recognized': True,
    'both_actual_factors_PL_two_balls_derived': True,
    'entire_lower_factor_boundary_identified_and_transported': True,
    'actual_round_Euclidean_D2_times_D2_homeomorphism_constructed': True,
    'entire_S1_times_D2_pointwise_iff_and_image_equality_with_original_lowerTrace': True,
    'nonvacuous_original_R4_example_from_actual_four_simplex_subdivision_and_interior_triangle_flag': True,
    'no_pair_map_collar_unknotting_Schoenflies_inverse_continuity_or_wanted_certificate_input': True,
    'no_boundaryless_finite_nonempty_four_manifold_hypothesis_added': True,
    'coordinate_prefix_extraction': extraction,
    'failed_reference_module_not_imported_or_loaded': True,
    'failed_tail_recompiled_by_reviewer': False,
    'genuine_terminal_inputs': [
        'Actual finite geometric simplicial complex K in a finite-dimensional real normed space, including original FourSpace.',
        'IsCombinatorialManifoldWithBoundary 4 K.',
        'Actual face s in K.faces with s.card=3 and s not in the actual boundaryComplex 4 K.',
    ],
    'exact_scope': [
        'Generic actual cone-dual-factor rational product homeomorphism and complete attaching trace are constructed.',
        'Standard and round disk pair recognition is supplied for the dimension-four interior-triangle index-two case.',
        'ActualFourDimensionalHandlePair is a recorded all-index PL target only; its definition proves no instance and is not assumed.',
        'The rational product is proved topological, not declared PL.',
        'No expanded open chart, property4 thickened ambient embedding, or other-index standard pair producer is supplied.',
        'The accepted actual raw-entry handle-step consumer still requires its genuine expanded chart and fixed collar; this closed pair alone does not supply them.',
        'No subsequent all-index/open-chart extension source is imported or reviewed.',
        'No full finite fragmentation, Edwards-Kirby, Lees/S2, smoothing existence or original Poincare theorem is complete.',
    ],
}
v = dict(native)
v.update({
    'status': 'INDEPENDENT_REVIEW_PASS', 'pass': True,
    'role': 'Nonauthor full mathematical review of fourteen frozen task sources, full six-reference fresh build and all-owned native audit.',
    'author_verification': False, 'independent_verification': True,
    'reviewer_authored_targets': [], 'semantic_review': semantic,
    'source_sha256': {n: d['sha256'] for n, d in sf['sources'].items()},
    'author_final_freeze_sha256': sf['author_final_freeze_sha256'],
    'author_verification_sha256': sf['author_verification_sha256'],
    'author_source_freeze_sha256': sf['author_source_freeze_sha256'],
    'independent_source_freeze_sha256': sha(R / 'SOURCE_FREEZE.json'),
    'native_verification_sha256': sha(R / 'evidence/native-verification.json'),
    'provenance_and_census_comparison_sha256': sha(R / 'evidence/provenance-and-census-comparison.json'),
    'reference_and_source_review_sha256': sha(R / 'reference-and-source-review.json'),
    'coordinate_extraction_review_sha256': sha(R / 'coordinate-extraction-review.json'),
    'report_sha256': sha(R / 'REPORT.md'), 'handoff_sha256': sha(R / 'HANDOFF.md'),
    'all_owned_private_generated_command_helper_public_checked': True,
    'private_count': comparison['private_count'], 'internal_count': comparison['internal_count'],
    'public_noninternal_count': comparison['public_noninternal_count'],
    'exact_author_all_owner_census_match': True,
    'all_fresh_objects_match_author_byte_for_byte': True,
    'fresh_source_objects': fresh_objects,
    'actual_loader_count': native['actual_header_count'],
    'recursive_headers_actual_loader_exact_set_match': True,
    'native_cache_overlay_symlink_count': len(overlay),
    'native_overlay_physical_paths_and_hashes_unchanged': True,
    'reused_native_pairs_matching_root_accepted_source_object_receipt': comparison['reused_native_count'],
    'author_lock_comparison': {k: comparison[k] for k in [
        'independent_tracked_hash_count', 'author_tracked_hash_count',
        'common_hash_count', 'common_hash_differences',
    ]},
    'final_readonly_recheck_hash_count': len(final_readonly),
    'final_readonly_recheck_unchanged': True,
    'prior_review_controlled_artifacts_rechecked': len(old_freeze['artifacts']),
    'earlier_development_reference_objects_reused': False,
    'whole_native_library_rebuilt': False, 'default_Lake_build_performed': False,
    'failed_independent_Lean_invocations': [],
    'known_author_unused_reference_failure': {
        'module': 'DifferentialGeometry.Topology.PiecewiseLinear.DerivedNeighborhoodRetraction',
        'line': 677, 'imported': False, 'object_loaded': False,
        'recorded_diagnostic': 'evidence/recorded-author-unused-reference-tail-failure.log',
        'independently_recompiled_failed_tail': False,
    },
    'root_acceptance_performed': False, 'root_acceptance_pending': True,
    'canonical_integration_performed': False, 'steering_read_at_handoff': True,
    'write_scope': str(R), 'model': 'gpt-6.1-sol', 'model_reasoning_effort': 'max',
    'original_poincare_theorem_complete': False,
    'frozen_artifact_manifest': 'FINAL_FREEZE.json', 'recorded_utc': now(),
})
save(R / 'verification.json', v)
save(R / 'progress.json', {
    'status': 'complete', 'milestone': 'independent_actual_index_two_derived_pair_semantic_and_fresh20_all_owned_native_PASS_frozen',
    'model': 'gpt-6.1-sol', 'reasoning_effort': 'max', 'reviewer_authored_targets': [],
    'write_scope': 'resume-011 only', 'semantic_blockers': [],
    'whole_task_sources_read': len(sf['task_modules']),
    'whole_fresh_reference_sources_read': len(sf['reference_modules']),
    'fresh_source_count': native['fresh_source_count'],
    'all_compiled_declaration_count': native['all_compiled_declaration_count'],
    'task_all_compiled_count': native['task_all_compiled_count'],
    'reference_all_compiled_count': native['reference_all_compiled_count'],
    'public_count': native['public_count'], 'private_count': comparison['private_count'],
    'internal_count': comparison['internal_count'], 'actual_loader_count': native['actual_header_count'],
    'tracked_hash_count': len(final_readonly), 'diagnostic_count': 0,
    'failed_module_loaded': False, 'target_author_development_fallbacks': [],
    'root_acceptance_pending': True, 'original_poincare_theorem_complete': False,
    'updated_utc': now(),
})

# Runtime bookkeeping can change after exit. Mathematical sources, objects,
# audit evidence and reports are frozen; native-cache symlinks are bound apart.
excluded = {
    'events.jsonl', 'process.json', 'previous-process.json', 'stderr.log',
    'exit-code', 'exit-code.txt', 'exit_code', 'FINAL_FREEZE.json',
}
regular = sorted(p for p in R.rglob('*') if p.is_file() and not p.is_symlink() and p.name not in excluded)
artifacts = {str(p.relative_to(R)): {'sha256': sha(p), 'bytes': p.stat().st_size} for p in regular}
all_links = {str(p.relative_to(R)) for p in R.rglob('*') if p.is_symlink()}
assert all_links == set(overlay)
final = {
    'status': 'FROZEN_INDEPENDENT_REVIEW_PASS', 'recorded_utc': now(),
    'role': v['role'], 'model': 'gpt-6.1-sol', 'model_reasoning_effort': 'max',
    'write_scope': str(R), 'reviewer_authored_targets': [],
    'sources': sf['sources'], 'fresh_objects': fresh_objects,
    'author_final_freeze_sha256': sf['author_final_freeze_sha256'],
    'author_verification_sha256': sf['author_verification_sha256'],
    'verification_sha256': sha(R / 'verification.json'),
    'source_freeze_sha256': sha(R / 'SOURCE_FREEZE.json'),
    'report_sha256': sha(R / 'REPORT.md'), 'handoff_sha256': sha(R / 'HANDOFF.md'),
    'final_readonly_recheck': {
        'tracked_files': len(final_readonly), 'unchanged': True,
        'snapshot': 'evidence/hashes-final-readonly.json',
        'snapshot_sha256': sha(R / 'evidence/hashes-final-readonly.json'),
    },
    'controlled_regular_artifact_count': len(artifacts), 'artifacts': artifacts,
    'native_cache_symlink_count': len(overlay), 'native_cache_symlinks': overlay,
    'excluded_orchestrator_runtime_names_and_self': sorted(excluded),
    'root_acceptance_performed': False, 'canonical_integration_performed': False,
    'original_poincare_theorem_complete': False,
}
save(R / 'FINAL_FREEZE.json', final)
assert all(sha(R / p) == d['sha256'] for p, d in artifacts.items())
print(json.dumps({
    'result': v['status'], 'fresh_sources': native['fresh_source_count'],
    'all_declarations': native['all_compiled_declaration_count'],
    'native_loader': native['actual_header_count'], 'unchanged_hashes': len(final_readonly),
    'controlled_regular_artifacts': len(artifacts), 'bound_native_cache_symlinks': len(overlay),
    'verification_sha256': sha(R / 'verification.json'),
    'final_freeze_sha256': sha(R / 'FINAL_FREEZE.json'),
}))
