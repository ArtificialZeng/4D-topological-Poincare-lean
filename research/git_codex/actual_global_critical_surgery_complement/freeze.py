from pathlib import Path
from datetime import datetime, timezone
import hashlib
import json
import re

scope = Path(__file__).resolve().parent
modules = ['SurgeryOpenRegions', 'SurgeryUnionHomeomorph',
           'JointSurgeryUnionHomeomorph', 'OriginalSelectedSurgeryUnion', 'Audit']


def digest(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


environment_hash = digest(scope / 'environment.json')
receipts = []
for name in modules:
    source = scope / (name + '.lean')
    candidates = sorted((scope / 'build').glob(name + '-*.json'))
    path = candidates[-1]
    receipt = json.loads(path.read_text())
    assert receipt['exit_code'] == 0, path
    assert receipt['source_stable'], path
    assert receipt['source_sha256'] == receipt['source_sha256_after'] == digest(source), path
    assert receipt['environment_sha256'] == environment_hash, path
    log = Path(receipt['log_path'])
    assert digest(log) == receipt['log_sha256'], path
    if name != 'Audit':
        assert log.read_bytes() == b'', path
        assert not re.search(r'\b(sorry|admit|axiom|unsafe|partial|implementedBy)\b', source.read_text())
    receipts.append({'path': str(path), 'sha256': digest(path),
                     'receipt': receipt,
                     'object_path': str(scope / 'objects' / (name + '.olean')),
                     'object_sha256': digest(scope / 'objects' / (name + '.olean'))})

audit_log = Path(receipts[-1]['receipt']['log_path']).read_text()
counts = {name: int(count) for name, count in
          re.findall(r'^MODULE\t([^\t\n]+)\t(\d+)$', audit_log, re.M)}
assert set(counts) == set(modules[:-1]), counts
total = int(re.search(r'^COUNT\t(\d+)$', audit_log, re.M).group(1))
assert total == sum(counts.values()) == 117

dependency_files = [
    scope.parent / 'actual_radial_outer_collar_agreement' / 'OriginalOuterCollarConsumer.lean',
    scope.parent / 'actual_radial_outer_collar_agreement' / 'OuterCollarGeometry.lean',
    scope.parent / 'actual_critical_smooth_complement_transport' / 'CanonicalOpenComplements.lean',
    scope.parent / 'original_selected_critical_complement_diffeomorph' / 'OriginalSelectedComplementDiffeomorph.lean',
    scope.parent / 'original_selected_critical_complement_diffeomorph' / 'SelectedEndpointDiffeomorph.lean',
    scope.parents[1] / 'parallel_codex' / 'actual_critical_surgery_complement_20261020' / 'ActualMorseComplementChart.lean',
    scope.parents[1] / 'parallel_codex' / 'actual_critical_surgery_complement_20261020' / 'ActualComplementOpenRegions.lean',
    scope.parents[1] / 'parallel_codex' / 'actual_critical_belt_barrier_20261020' / 'JointChartBallInterior.lean',
]
files = [name + '.lean' for name in modules] + [
    'environment.json', 'compile.py', 'freeze.py', 'REPORT.md', 'TASK.md', '.gitignore',
    'build/toolchain-version.json']
environment = json.loads((scope / 'environment.json').read_text())
version = json.loads((scope / 'build' / 'toolchain-version.json').read_text())
assert version['exit_code'] == 0 and '4.35.0' in version['output']
assert 'eb6cafb7290e8bd5f2937522d8d804f58f02bafc' in version['output']

manifest = {
    'task': 'CX-ACTUAL-GLOBAL-CRITICAL-SURGERY-COMPLEMENT',
    'status': 'AUTHOR_COMPILED_ALL_OWNED_AUDITED',
    'ready_for_root_commit': True,
    'frozen_at': datetime.now(timezone.utc).isoformat(),
    'scope': str(scope),
    'namespace': 'Poincare4D.ActualGlobalCriticalSurgeryComplement',
    'mathematical_modules': modules[:-1],
    'headline_declarations': [
        'jointSurgeryUnionHomeomorph',
        'exists_original_selected_surgery_union_homeomorph'],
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
        'Identify the whole source union with the literal level minus the original closed attaching tube image at rho/2.',
        'Identify the whole target union with the literal outgoing level minus the exact original closed belt tube image with squared cutoff (rho/2)^2+h/2.',
        'Canonical smoothness of the whole glued union.',
        'Full handle attachment, corner rounding, cancellation, Whitney/Casson/DET and the final Poincare theorem.'],
    'original_theorem_complete': False,
    'scope_controls': {
        'git_or_index_operations': False,
        'old_or_synced_source_edits': False,
        'unchanged_library_rebuilds': False,
        'other_worker_or_ui_operations': False},
    'acceptance_note': 'Author kernel and all-owned evidence; independent semantic acceptance and Git integration remain root tasks.',
}
target = scope / 'READY_FOR_COMMIT.json'
target.write_text(json.dumps(manifest, indent=2) + '\n')
print(f'FROZEN {target} SHA256 {digest(target)}')
print(f'AUDITED {total} COUNTS {counts}')
for name in modules[:-1]:
    print(f'SOURCE {name}.lean SHA256 {digest(scope / (name + ".lean"))}')
