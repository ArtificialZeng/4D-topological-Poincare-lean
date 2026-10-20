from pathlib import Path
from datetime import datetime, timezone
import hashlib
import json
import re

scope = Path(__file__).resolve().parent
modules = ['CanonicalLiteralOpens', 'CanonicalLiteralDiffeomorph',
           'OriginalSelectedLiteralDiffeomorph', 'Audit']


def digest(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


environment_hash = digest(scope / 'environment.json')
receipts = []
for name in modules:
    source = scope / (name + '.lean')
    path = sorted((scope / 'build').glob(name + '-*.json'))[-1]
    receipt = json.loads(path.read_text())
    assert receipt['exit_code'] == 0 and receipt['source_stable'], path
    assert receipt['source_sha256'] == receipt['source_sha256_after'] == digest(source), path
    assert receipt['environment_sha256'] == environment_hash, path
    log = Path(receipt['log_path'])
    assert digest(log) == receipt['log_sha256'], path
    if name != 'Audit':
        assert log.read_bytes() == b'', path
        assert not re.search(r'\b(sorry|admit|axiom|unsafe|partial|implementedBy)\b', source.read_text())
    receipts.append({'path': str(path), 'sha256': digest(path), 'receipt': receipt,
                     'object_path': str(scope / 'objects' / (name + '.olean')),
                     'object_sha256': digest(scope / 'objects' / (name + '.olean'))})

audit_log = Path(receipts[-1]['receipt']['log_path']).read_text()
counts = {name: int(count) for name, count in
          re.findall(r'^MODULE\t([^\t\n]+)\t(\d+)$', audit_log, re.M)}
assert set(counts) == set(modules[:-1]), counts
total = int(re.search(r'^COUNT\t(\d+)$', audit_log, re.M).group(1))
assert counts == {'CanonicalLiteralOpens': 35, 'CanonicalLiteralDiffeomorph': 23,
                  'OriginalSelectedLiteralDiffeomorph': 1}, counts
assert total == sum(counts.values()) == 59

literal = scope.parent / 'actual_literal_critical_tube_complements'
union = scope.parent / 'actual_global_critical_surgery_complement'
local = scope.parent.parent / 'parallel_codex' / 'actual_critical_surgery_complement_20261020'
selected = scope.parent / 'original_selected_critical_complement_diffeomorph'
dependency_files = [
    literal / 'ClosedTubeImages.lean', literal / 'LiteralTubeComplementHomeomorph.lean',
    literal / 'OriginalSelectedLiteralComplement.lean', literal / 'READY_FOR_COMMIT.json',
    union / 'SurgeryOpenRegions.lean', union / 'SurgeryUnionHomeomorph.lean',
    union / 'JointSurgeryUnionHomeomorph.lean', union / 'OriginalSelectedSurgeryUnion.lean',
    union / 'READY_FOR_COMMIT.json',
    local / 'SplitCriticalComplement.lean', local / 'SplitCriticalComplementSmooth.lean',
    local / 'SameChartSmoothConjugation.lean', local / 'ActualComplementDiffeomorph.lean',
    local / 'ActualComplementOpenRegions.lean',
    scope.parent / 'actual_regular_middle_level_smooth_factor' / 'ActualFullLevelSmoothFactor.lean',
    scope.parent / 'actual_critical_smooth_complement_transport' / 'CanonicalComplementDiffeomorph.lean',
    selected / 'SelectedEndpointDiffeomorph.lean',
    selected / 'OriginalSelectedComplementDiffeomorph.lean',
]
files = [name + '.lean' for name in modules] + [
    'environment.json', 'compile.py', 'freeze.py', 'REPORT.md', 'TASK.md', '.gitignore',
    'build/toolchain-version.json', 'build/final-check-console.log']
environment = json.loads((scope / 'environment.json').read_text())
version = json.loads((scope / 'build' / 'toolchain-version.json').read_text())
assert version['exit_code'] == 0 and '4.35.0' in version['output']
assert 'eb6cafb7290e8bd5f2937522d8d804f58f02bafc' in version['output']
assert version['environment_sha256'] == environment_hash
assert environment['fixed_dependencies']['literal_complements_proof'] == \
    '9ad1cf5a550361e03bece10089a7fadcda77678b'
assert environment['fixed_dependencies']['actual_global_union_checkpoint'] == \
    'b7e5a32c04210771389c28df54bc03d3ee86a1f9'

manifest = {
    'task': 'CX-ACTUAL-SMOOTH-LITERAL-CRITICAL-COMPLEMENT',
    'status': 'AUTHOR_COMPILED_ALL_OWNED_AUDITED',
    'ready_for_root_commit': True,
    'frozen_at': datetime.now(timezone.utc).isoformat(),
    'scope': str(scope),
    'namespace': 'Poincare4D.ActualSmoothLiteralCriticalComplement',
    'mathematical_modules': modules[:-1],
    'headline_declarations': [
        'canonicalActualLocalHomeomorph_smooth', 'canonicalActualLocalHomeomorph_symm_smooth',
        'canonicalIncomingLiteralOpen_isManifold', 'canonicalOutgoingLiteralOpen_isManifold',
        'canonicalLiteralHomeomorph_smooth', 'canonicalLiteralHomeomorph_symm_smooth',
        'canonicalLiteralDiffeomorph', 'canonicalLiteralDiffeomorph_toEquiv',
        'exists_original_selected_literal_tube_complement_diffeomorph'],
    'canonical_smooth_geometry': {
        'same_original_chart': True,
        'lower_height': 'c-handleHeight Dq',
        'upper_height': 'c+handleHeight Dq/2',
        'source_normal_radius': 'rho/2',
        'target_normal_radius': 'sqrt((rho/2)^2+handleHeight Dq/2)',
        'canonical_atlas': 'actualFullLevelSmoothChartedSpace at each actual endpoint',
        'inherited_open_subtype': True,
        'same_actual_literal_equivalence_and_inverse': True,
        'desired_smoothness_or_new_atlas_input': False,
        'regular_band_through_critical_point_input': False,
        'original_M_h_p_endpoint_regularities_are_outputs': True,
        'both_actual_exterior_local_branch_and_physical_end_laws': True},
    'all_owned_audit': {
        'counts': counts, 'total': total,
        'allowed_transitive_axioms': ['propext', 'Classical.choice', 'Quot.sound'],
        'includes_generated_private_internal': True,
        'rejects': ['owned axioms', 'unsafe', 'partial', 'implementedBy']},
    'toolchain': version,
    'sources_and_tools': {name: digest(scope / name) for name in files},
    'final_receipts': receipts,
    'dependency_commits': environment['fixed_dependencies'],
    'selected_dependency_source_hashes': {str(path): digest(path) for path in dependency_files},
    'remaining_mathematics': [
        'Extension over tube boundary products and full handle attachment.',
        'Corner rounding, cancellation, Whitney/Casson/DET, proper product and final topological Poincare.'],
    'original_theorem_complete': False,
    'scope_controls': {
        'git_or_index_operations': False,
        'prior_frozen_or_synced_source_edits': False,
        'unchanged_library_rebuilds': False,
        'global_state_or_environment_edits': False,
        'root_normal_frame_or_other_worker_edits': False,
        'other_worker_or_ui_operations': False},
    'acceptance_note': 'Author kernel and all-owned evidence; independent semantic acceptance and Git integration remain root tasks.',
}
target = scope / 'READY_FOR_COMMIT.json'
target.write_text(json.dumps(manifest, indent=2) + '\n')
print(f'FROZEN {target} SHA256 {digest(target)}')
print(f'AUDITED {total} COUNTS {counts}')
for name in modules[:-1]:
    print(f'SOURCE {name}.lean SHA256 {digest(scope / (name + ".lean"))}')
