from pathlib import Path
from datetime import datetime, timezone
import hashlib
import json
import re

scope = Path(__file__).resolve().parent
modules = ['ClosedBeltBlock', 'UpperSurgeryAdjunction', 'UpperSurgeryTraces', 'Audit']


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
assert counts == {'ClosedBeltBlock': 31, 'UpperSurgeryAdjunction': 27, 'UpperSurgeryTraces': 5}, counts
total = int(re.search(r'^COUNT\t(\d+)$', audit_log, re.M).group(1))
assert total == sum(counts.values()) == 63

seam = scope.parent / 'actual_critical_closed_tube_seam'
literal = scope.parent / 'actual_literal_critical_tube_complements'
tubes = scope.parent / 'actual_morse_level_spheres'
barrier = scope.parent.parent / 'parallel_codex' / 'actual_critical_belt_barrier_20261020'
reference = Path('/Users/zeng/.codex/.chatgpt-projects/g-p-6ad1415d97d4819196422fe58fd19182/stable435/differential-geometry')
attachment = reference / 'DifferentialGeometry' / 'Topology' / 'Attachment'
dependency_files = [
    seam / 'SeamTubeGeometry.lean', seam / 'CriticalClosedSeam.lean',
    seam / 'OriginalSelectedClosedSeam.lean', seam / 'READY_FOR_COMMIT.json',
    literal / 'ClosedTubeImages.lean',
    tubes / 'ActualBeltProductNeighborhood.lean', tubes / 'BeltNormalCoordinates.lean',
    barrier / 'JointChartBallInterior.lean',
    attachment / 'Defs.lean', attachment / 'Basic.lean', attachment / 'Union.lean',
]
precedents = [
    Path('/Users/zeng/Lean4D-worktrees/deepseek-4/research/git_deepseek/DS-080-original-all-cell-adjunction/OriginalAllCellAdjunction.lean'),
    Path('/Users/zeng/Lean4D-worktrees/deepseek-4/research/git_deepseek/DS-081-original-adjunction-end-restrictions/OriginalAdjunctionEndRestrictions.lean'),
    Path('/Users/zeng/Lean4D-worktrees/deepseek-4/research/git_deepseek/DS-082-original-boundary-adjunction/OriginalBoundaryAdjunction.lean'),
]
files = [name + '.lean' for name in modules] + [
    'environment.json', 'compile.py', 'freeze.py', 'REPORT.md', 'TASK.md', '.gitignore',
    'build/toolchain-version.json', 'build/final-check-console.log']
environment = json.loads((scope / 'environment.json').read_text())
version = json.loads((scope / 'build' / 'toolchain-version.json').read_text())
assert version['exit_code'] == 0 and '4.35.0' in version['output']
assert 'eb6cafb7290e8bd5f2937522d8d804f58f02bafc' in version['output']
assert version['environment_sha256'] == environment_hash
assert environment['fixed_dependencies']['actual_closed_seam'] == 'b3f612eeffb1fc2ca98acc542ca3ed5306851378'
assert digest(seam / 'READY_FOR_COMMIT.json') == environment['fixed_dependencies']['actual_closed_seam_manifest']

manifest = {
    'task': 'CX-ACTUAL-UPPER-SURGERY-ADJUNCTION',
    'status': 'AUTHOR_COMPILED_ALL_OWNED_AUDITED',
    'ready_for_root_commit': True,
    'frozen_at': datetime.now(timezone.utc).isoformat(),
    'scope': str(scope),
    'namespace': 'Poincare4D.ActualUpperSurgeryAdjunction',
    'mathematical_modules': modules[:-1],
    'headline_declarations': [
        'closedBeltBlockMap_range', 'wholeUpper_cover', 'wholeUpper_intersection',
        'closedBeltBlockMap_boundary_iff', 'surgeryAdjunction_isQuotientMap',
        'upperSurgeryHomeomorph', 'upperSurgeryHomeomorph_incoming', 'upperSurgeryHomeomorph_block',
        'actual_wholeUpper_range_pair', 'actual_cross_fiber_iff', 'surgeryAdjunction_t2Space',
        'closedBeltBlockMap_nativeInterior', 'upperSurgeryHomeomorph_ends',
        'upperSurgeryHomeomorph_symm_ends'],
    'actual_upper_surgery_geometry': {
        'same_original_chart_spheres_rho_field_and_flow': True,
        'seam': 'CellBoundary 3 times CellBoundary 2',
        'block': 'closed radius-gamma disk in EuclideanSpace R (Fin 2) times CellBoundary 3',
        'source': 'AdjunctionSpace beltBoundaryInclusion attachingBoundaryMap over block plus incomingSeamComplement',
        'actual_source_attaching_map': '(u,v) maps to original (tau*u,v) attaching tube point',
        'actual_block_seam_inclusion': '(u,v) maps to (gamma*v,u)',
        'target': 'ENTIRE FullLevel U g (c+handleHeight Dq/2)',
        'derived_radii': 'tau=2*rho/3, gamma=sqrt(tau^2+handleHeight Dq/2)',
        'exact_original_closed_block_range': True,
        'whole_upper_range_pair_equals_univ': True,
        'exact_boundary_only_intersection_and_cross_fibers': True,
        'all_interior_and_boundary_points_retained': True,
        'quotient_map_in_inherited_quotient_topology': True,
        'actual_quotient_Hausdorff': True,
        'existing_Union_adjunction_API_reused': True,
        'whole_block_original_native_interior_and_no_physical_ends': True,
        'both_forward_inverse_physical_end_SET_iff_laws': True,
        'desired_coverage_map_seam_or_fiber_certificate_input': False,
        'strongest_original_M_h_p_adapter_owner': 'root, explicitly reserved separate scope'},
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
    'api_discovery_precedent_source_hashes': {str(path): digest(path) for path in precedents},
    'api_precedent_note': 'Inspected DS080/081/082 API usage; their different whole-sublevel conclusions are not imported or claimed here.',
    'remaining_mathematics': [
        'Root-reserved strongest original M/h/p adaptation of this original-J whole-upper result.',
        'Full five-dimensional critical attachment/cobordism, corners and relative cancellation.',
        'Whitney/Casson/DET, proper product and final topological Poincare.'],
    'full_upper_level_adjunction_proved': True,
    'full_five_dimensional_attachment_claimed': False,
    'original_theorem_complete': False,
    'scope_controls': {
        'git_index_or_global_state_operations': False,
        'prior_frozen_or_synced_source_edits': False,
        'unchanged_library_rebuilds': False,
        'global_environment_edits': False,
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
