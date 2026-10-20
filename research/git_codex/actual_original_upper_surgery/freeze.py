from pathlib import Path
from datetime import datetime, timezone
import hashlib
import json
import re

scope = Path(__file__).resolve().parent
modules = ['OriginalSelectedUpperSurgery', 'Audit']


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
assert counts == {'OriginalSelectedUpperSurgery': 1}, counts
total = int(re.search(r'^COUNT\t(\d+)$', audit_log, re.M).group(1))
assert total == sum(counts.values()) == 1

upper = scope.parent / 'actual_upper_surgery_adjunction'
seam = scope.parent / 'actual_critical_closed_tube_seam'
selected = scope.parent / 'original_selected_critical_complement_diffeomorph'
dependency_files = [
    upper / 'ClosedBeltBlock.lean', upper / 'UpperSurgeryAdjunction.lean',
    upper / 'UpperSurgeryTraces.lean', upper / 'READY_FOR_COMMIT.json',
    seam / 'OriginalSelectedClosedSeam.lean', seam / 'READY_FOR_COMMIT.json',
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
assert digest(upper / 'READY_FOR_COMMIT.json') == environment['fixed_dependencies']['actual_upper_surgery_manifest']

manifest = {
    'task': 'CX-ACTUAL-ORIGINAL-UPPER-SURGERY',
    'status': 'AUTHOR_COMPILED_ALL_OWNED_AUDITED',
    'ready_for_root_commit': True,
    'frozen_at': datetime.now(timezone.utc).isoformat(),
    'scope': str(scope),
    'namespace': 'Poincare4D.ActualOriginalUpperSurgery',
    'mathematical_modules': modules[:-1],
    'headline_declarations': ['exists_original_selected_upper_surgery'],
    'original_producer_geometry': {
        'input': 'Original M/h/p with the existing original countable supplier assumptions only',
        'actual_telescope': 'R0 then boundary-separated Rsep then SAME refinedOriginalRealization Rsep',
        'original_supplier_and_separation_each_consumed_once': True,
        'puncture_cs_hs_actual_U_Rsep_outputs': True,
        'stage_frames_collars_buffer_transports_retained': True,
        'true_lower_upper_regularities_outputs': True,
        'actual_same_rho_field_and_complete_flow_outputs': True,
        'source': 'unchanged surgeryAdjunction hρ hρr (original AdjunctionSpace i phi)',
        'target': 'ENTIRE FullLevel U R.function (R.function q.val+handleHeight Dq/2)',
        'actual_incoming_and_whole_block_copy_evaluations': True,
        'actual_E_copy_whole_upper_range_pair_equals_univ': True,
        'cross_fibers_exactly_original_seam_pairs': True,
        'quotient_Hausdorff_output': True,
        'both_forward_inverse_physical_end_SET_iff_laws': True,
        'desired_realization_chart_map_group_or_smoothing_premise': False,
        'new_or_changed_source_quotient': False},
    'all_owned_audit': {
        'counts': counts, 'total': total,
        'allowed_transitive_axioms': ['propext', 'Classical.choice', 'Quot.sound'],
        'includes_generated_private_internal': True,
        'rejects': ['owned axioms', 'unsafe', 'partial', 'implementedBy']},
    'toolchain': version,
    'sources_and_tools': {name: digest(scope / name) for name in files},
    'final_receipts': receipts,
    'dependency_commits_and_manifests': environment['fixed_dependencies'],
    'immediate_upper_dependency': {
        'scope': str(upper), 'manifest_path': str(upper / 'READY_FOR_COMMIT.json'),
        'manifest_sha256': digest(upper / 'READY_FOR_COMMIT.json'),
        'host_commit': None,
        'host_commit_note': 'Not yet relayed by root at freeze; exact frozen-manifest pin explicitly authorized until host relay.'},
    'selected_dependency_source_hashes': {str(path): digest(path) for path in dependency_files},
    'remaining_mathematics': [
        'Full five-dimensional critical attachment/cobordism, other-index and boundary-critical crossings.',
        'Corners, relative cancellation, Whitney/Casson/DET, proper infinite product and final topological Poincare.'],
    'original_selected_index_two_whole_upper_consumer_proved': True,
    'full_five_dimensional_attachment_claimed': False,
    'original_theorem_complete': False,
    'scope_controls': {
        'git_index_or_global_state_operations': False,
        'prior_frozen_or_synced_source_edits': False,
        'dependency_or_unchanged_library_rebuilds': False,
        'global_environment_edits': False,
        'root_attaching_circle_normal_frame_or_other_worker_edits': False,
        'other_worker_or_ui_operations': False},
    'acceptance_note': 'Author kernel and all-owned evidence; independent semantic acceptance and Git integration remain root tasks.',
}
target = scope / 'READY_FOR_COMMIT.json'
target.write_text(json.dumps(manifest, indent=2) + '\n')
print(f'FROZEN {target} SHA256 {digest(target)}')
print(f'AUDITED {total} COUNTS {counts}')
print(f'SOURCE OriginalSelectedUpperSurgery.lean SHA256 {digest(scope / "OriginalSelectedUpperSurgery.lean")}')
