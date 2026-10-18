"""Seal the completed independent four-source review; never writes outside resume-009."""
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
comparison = load(R / 'evidence/author-census-and-lock-comparison.json')
source_freeze = load(R / 'SOURCE_FREEZE.json')
assert native['pass'] and comparison['pass']
assert comparison['exact_declaration_owner_name_internal_private_axioms_set_match']
assert native['source_sha256'] == {
    n: d['sha256'] for n, d in source_freeze['sources'].items()
}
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
    'interpretation': 'Contains prior resume-007/resume-008 assignments only; current explicit user resume-009 assignment governs.',
})
save(R / 'source-sha256.json', native['source_sha256'])

semantic = {
    'result': 'PASS_BOUNDED_STATED_THEOREMS',
    'mathematical_blockers': [],
    'literal_whole_source_lines_read': {
        'HandleImageConstancy': 129, 'HandleSourceReparametrization': 132,
        'IndexTwoSourceReparametrization': 202, 'IndexTwoHandleAddition': 124,
    },
    'closed_disk_complete_image_constancy_derived': True,
    'parametric_invariance_of_domain_only_on_actual_open_interior': True,
    'compact_image_time_membership_closedness_derived': True,
    'connected_actual_unit_interval_used': True,
    'actual_compact_family_inverses_construct_source_homeomorphisms': True,
    'joint_forward_and_inverse_continuity': True,
    'no_assumed_image_equality_surjectivity_or_source_homeomorphism': True,
    'actual_weighted_Fin4_sup_norm_homeomorphism': True,
    'entire_Source2_boundary_iff_unit_sphere': True,
    'both_side_coordinates_and_radius_four_free_face_included': True,
    'actual_accepted_index_two_deformation_consumed': True,
    'literal_e_comp_r_equals_Psi_formula': True,
    'accepted_closed_extension_source_and_object_receipt_match': True,
    'actual_ambient_homeomorphism_family_constructed': True,
    'global_map_is_original_h_precomposed_with_actual_R': True,
    'joint_global_continuity_and_fibrewise_injectivity_exported': True,
    'whole_protected_D_and_outside_carrier_interior_original_values': True,
    'literal_central_mu_inclusion2_formula': True,
    'zero_time_and_inclusion_normalization': True,
    'remaining_inputs': [
        'Original global jointly continuous family h with injective slices.',
        'Actual closed embedding j of Source2 and its explicit frontier-to-entire-source-boundary condition.',
        'Original raw e : C(P, originalIndexTwoNeighborhood), including actual open-neighborhood membership.',
        'Literal local compatibility h(p,j x) = mu(e(p)(x)).',
        'Whole protected set D with j x in D implying x in the entire source boundary.',
    ],
    'scope_clarifications': [
        'No automatically produced raw local restriction or its neighborhood membership is supplied by this batch.',
        'The generic theorem exports continuous injective slices, not IsEmbedding from continuity and injectivity alone in arbitrary X,Y. Actual embedding slices of h retain that property under the constructed source homeomorphisms.',
        'The central result is mu(inclusion2 x); its ambient inclusion interpretation requires the caller chart identification.',
        'No new raw-entry source is imported or reviewed; no finite fragmentation/full Edwards-Kirby/S2/Poincare completion is claimed.',
    ],
}
verification = dict(native)
verification.update({
    'status': 'INDEPENDENT_REVIEW_PASS', 'pass': True,
    'role': 'Independent nonauthor semantic and whole-source/native reviewer of exactly four frozen mathematical targets.',
    'reviewer_authored_targets': [], 'root_acceptance_performed': False,
    'canonical_integration_performed': False, 'semantic_review': semantic,
    'author_manifest_sha256': source_freeze['author_manifest_sha256'],
    'author_verification_sha256': source_freeze['author_verification_sha256'],
    'independent_source_freeze_sha256': sha(R / 'SOURCE_FREEZE.json'),
    'native_verification_sha256': sha(R / 'evidence/native-verification.json'),
    'report_sha256': sha(R / 'REPORT.md'), 'handoff_sha256': sha(R / 'HANDOFF.md'),
    'exact_author_native_declaration_census_match': True,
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
    'all_prior_sources_and_evidence_readonly': True,
    'steering_read_at_handoff': True,
    'write_scope': str(R), 'model': 'gpt-6.1-sol', 'model_reasoning_effort': 'max',
    'original_poincare_theorem_complete': False,
    'frozen_artifact_manifest': 'FINAL_FREEZE.json', 'recorded_utc': now(),
})
save(R / 'verification.json', verification)
save(R / 'progress.json', {
    'status': 'complete', 'milestone': 'independent_four_source_semantic_and_native_review_pass_frozen',
    'model': 'gpt-6.1-sol', 'reasoning_effort': 'max',
    'reviewer_authored_targets': [], 'write_scope': 'resume-009 only',
    'semantic_blockers': [], 'fresh_source_count': native['fresh_source_count'],
    'all_compiled_declaration_count': native['all_compiled_declaration_count'],
    'private_count': native['private_count'], 'internal_count': native['internal_count'],
    'actual_loader_count': native['actual_loader_count'],
    'tracked_hash_count': native['tracked_hash_count'], 'diagnostic_count': 0,
    'target_fallbacks': [], 'root_acceptance_pending': True,
    'original_poincare_theorem_complete': False, 'updated_utc': now(),
})

# Orchestrator-owned runtime files may grow after this worker ends. They are
# not source/native/audit artifacts and are explicitly excluded from this seal.
excluded_names = {
    'events.jsonl', 'process.json', 'previous-process.json', 'stderr.log',
    'exit-code', 'exit-code.txt', 'exit_code', 'FINAL_FREEZE.json',
}
files = sorted(p for p in R.rglob('*') if p.is_file() and p.name not in excluded_names)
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
    'final_readonly_recheck': {
        'tracked_files': len(final_readonly), 'unchanged': True,
        'snapshot': 'evidence/hashes-final-readonly.json',
        'snapshot_sha256': sha(R / 'evidence/hashes-final-readonly.json'),
    },
    'controlled_artifact_count': len(artifacts), 'artifacts': artifacts,
    'excluded_orchestrator_runtime_names_and_self': sorted(excluded_names),
    'root_acceptance_performed': False, 'canonical_integration_performed': False,
    'original_poincare_theorem_complete': False,
}
save(R / 'FINAL_FREEZE.json', final)
assert all(sha(R / p) == d['sha256'] for p, d in artifacts.items())
print(json.dumps({
    'result': verification['status'], 'fresh_sources': native['fresh_source_count'],
    'all_declarations': native['all_compiled_declaration_count'],
    'native_loader': native['actual_loader_count'], 'unchanged_readonly_hashes': len(final_readonly),
    'controlled_artifacts_frozen': len(artifacts),
    'verification_sha256': sha(R / 'verification.json'),
    'final_freeze_sha256': sha(R / 'FINAL_FREEZE.json'),
}))
