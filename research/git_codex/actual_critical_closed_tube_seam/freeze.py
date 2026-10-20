from pathlib import Path
from datetime import datetime, timezone
import hashlib
import json
import re

scope = Path(__file__).resolve().parent
modules = ['SeamTubeGeometry', 'CriticalClosedSeam', 'OriginalSelectedClosedSeam', 'Audit']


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
assert counts == {'SeamTubeGeometry': 42, 'CriticalClosedSeam': 42,
                  'OriginalSelectedClosedSeam': 1}, counts
assert total == sum(counts.values()) == 85

smooth = scope.parent / 'actual_smooth_literal_critical_complement'
literal = scope.parent / 'actual_literal_critical_tube_complements'
union = scope.parent / 'actual_global_critical_surgery_complement'
local = scope.parent.parent / 'parallel_codex' / 'actual_critical_surgery_complement_20261020'
selected = scope.parent / 'original_selected_critical_complement_diffeomorph'
tubes = scope.parent / 'actual_morse_level_spheres'
dependency_files = [
    smooth / 'CanonicalLiteralOpens.lean', smooth / 'CanonicalLiteralDiffeomorph.lean',
    smooth / 'OriginalSelectedLiteralDiffeomorph.lean', smooth / 'READY_FOR_COMMIT.json',
    literal / 'ClosedTubeImages.lean', literal / 'LiteralTubeComplementHomeomorph.lean',
    literal / 'READY_FOR_COMMIT.json', union / 'SurgeryOpenRegions.lean',
    union / 'JointSurgeryUnionHomeomorph.lean', union / 'READY_FOR_COMMIT.json',
    local / 'SplitCriticalComplement.lean', local / 'ActualMorseComplementChart.lean',
    local / 'ActualComplementOpenRegions.lean',
    tubes / 'ActualAttachingProductNeighborhood.lean', tubes / 'ActualBeltProductNeighborhood.lean',
    tubes / 'AttachingNormalCoordinates.lean', tubes / 'BeltNormalCoordinates.lean',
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
assert environment['fixed_dependencies']['smooth_literal_complement'] == \
    '56fe61392bfc3b0c7eca6fae24fd6637dec8f3a8'

manifest = {
    'task': 'CX-ACTUAL-CRITICAL-CLOSED-TUBE-SEAM',
    'status': 'AUTHOR_COMPILED_ALL_OWNED_AUDITED',
    'ready_for_root_commit': True,
    'frozen_at': datetime.now(timezone.utc).isoformat(),
    'scope': str(scope),
    'namespace': 'Poincare4D.ActualCriticalClosedTubeSeam',
    'mathematical_modules': modules[:-1],
    'headline_declarations': [
        'seamRadius_order', 'seamBeltRadius_lt_handleRadius',
        'closedSeamAttaching_subset_barrier', 'closedSeamBelt_subset_barrier',
        'attaching_boundary_mem_closedComplement', 'belt_boundary_mem_closedComplement',
        'canonicalLiteral_openTube_iff', 'closedSeamHomeomorph',
        'canonicalLiteral_seam', 'closedSeamHomeomorph_seam',
        'closedSeamHomeomorph_symm_seam',
        'closedSeamHomeomorph_eq_canonicalDiffeomorph',
        'closedSeamHomeomorph_symm_eq_canonicalDiffeomorph',
        'exists_original_selected_closed_tube_seam'],
    'actual_closed_seam_geometry': {
        'same_original_chart_spheres_rho_field_and_flow': True,
        'old_source_cutoff': 'rho/2',
        'old_target_cutoff': 'sqrt((rho/2)^2+handleHeight Dq/2)',
        'derived_source_boundary_radius': 'tau=2*rho/3',
        'derived_target_boundary_radius': 'gamma=sqrt(tau^2+handleHeight Dq/2)',
        'whole_larger_closed_tube_images_inside_same_closed_rb': True,
        'entire_actual_lower_level_minus_open_tube': True,
        'entire_actual_upper_level_minus_open_tube': True,
        'both_complements_closed_with_inherited_topology': True,
        'whole_norm_equal_boundaries_retained': True,
        'actual_forward_parameter_law': '(tau*u,v) maps to (gamma*v,u)',
        'actual_inverse_parameter_law': '(gamma*v,u) maps to (tau*u,v)',
        'both_closed_restriction_directions_equal_same_canonical59_map': True,
        'desired_seam_gauge_matching_or_image_input': False,
        'original_M_h_p_endpoint_regularities_are_outputs': True,
        'both_physical_end_SET_iff_laws': True},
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
        'Actual whole upper four-level adjunction from closed complement and original closed D2 times S2 product.',
        'Full five-dimensional critical attachment/cobordism, corners and relative cancellation.',
        'Whitney/Casson/DET, proper product and final topological Poincare.'],
    'full_upper_adjunction_claimed': False,
    'full_five_dimensional_attachment_claimed': False,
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
