from pathlib import Path
from datetime import datetime, timezone
import hashlib
import json
import re

scope = Path(__file__).resolve().parent
modules = ['ClosedTubeImages', 'LiteralTubeComplementHomeomorph',
           'OriginalSelectedLiteralComplement', 'Audit']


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
assert total == sum(counts.values()) == 42

prior = scope.parent / 'actual_global_critical_surgery_complement'
tubes = scope.parent / 'actual_morse_level_spheres'
selected = scope.parent / 'original_selected_critical_complement_diffeomorph'
dependency_files = [
    prior / 'SurgeryOpenRegions.lean', prior / 'SurgeryUnionHomeomorph.lean',
    prior / 'JointSurgeryUnionHomeomorph.lean', prior / 'OriginalSelectedSurgeryUnion.lean',
    prior / 'READY_FOR_COMMIT.json',
    tubes / 'ActualAttachingProductNeighborhood.lean', tubes / 'ActualBeltProductNeighborhood.lean',
    tubes / 'AttachingNormalCoordinates.lean', tubes / 'BeltNormalCoordinates.lean',
    selected / 'SelectedEndpointDiffeomorph.lean',
]
files = [name + '.lean' for name in modules] + [
    'environment.json', 'compile.py', 'freeze.py', 'REPORT.md', 'TASK.md', '.gitignore',
    'build/toolchain-version.json']
environment = json.loads((scope / 'environment.json').read_text())
version = json.loads((scope / 'build' / 'toolchain-version.json').read_text())
assert version['exit_code'] == 0 and '4.35.0' in version['output']
assert 'eb6cafb7290e8bd5f2937522d8d804f58f02bafc' in version['output']

manifest = {
    'task': 'CX-ACTUAL-LITERAL-CRITICAL-TUBE-COMPLEMENTS',
    'status': 'AUTHOR_COMPILED_ALL_OWNED_AUDITED',
    'ready_for_root_commit': True,
    'frozen_at': datetime.now(timezone.utc).isoformat(),
    'scope': str(scope),
    'namespace': 'Poincare4D.ActualLiteralCriticalTubeComplements',
    'mathematical_modules': modules[:-1],
    'headline_declarations': [
        'incomingUnion_eq_tubeComplement', 'outgoingUnion_eq_tubeComplement',
        'literalTubeComplementHomeomorph',
        'exists_original_selected_literal_tube_complement_homeomorph'],
    'literal_cutoffs': {
        'source_normal_radius': 'rho/2',
        'target_normal_radius': 'sqrt((rho/2)^2+handleHeight Dq/2)',
        'target_squared_radius': '(rho/2)^2+handleHeight Dq/2',
        'same_original_tube_maps': True,
        'desired_image_equality_input': False},
    'all_owned_audit': {
        'counts': counts, 'total': total,
        'allowed_transitive_axioms': ['propext', 'Classical.choice', 'Quot.sound'],
        'rejects': ['owned axioms', 'unsafe', 'partial', 'implementedBy']},
    'toolchain': version,
    'sources_and_tools': {name: digest(scope / name) for name in files},
    'final_receipts': receipts,
    'dependency_commits': environment['fixed_dependencies'],
    'selected_dependency_source_hashes': {str(path): digest(path) for path in dependency_files},
    'remaining_mathematics': [
        'Canonical smoothness of the entire literal critical tube complement homeomorphism.',
        'Extension over the tube boundary products and full handle attachment.',
        'Corner rounding, cancellation, Whitney/Casson/DET, proper product and the final Poincare theorem.'],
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
