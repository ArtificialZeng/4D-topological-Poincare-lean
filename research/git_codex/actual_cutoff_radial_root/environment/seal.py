#!/usr/bin/env python3
"""Validate accepted local builds and pin narrowly selected inherited suppliers."""
from pathlib import Path
import datetime
import hashlib
import json
import platform
import re
import subprocess

R = Path(__file__).resolve().parent.parent
I = Path('/Users/zeng/.codex/.chatgpt-projects/g-p-6ad1415d97d4819196422fe58fd19182')
C = Path('/Users/zeng/Lean4D-worktrees/codex')
M = I / 'stable435/formal/.lake/packages/mathlib'
DG = I / 'stable435/differential-geometry'
H = lambda p: hashlib.sha256(Path(p).read_bytes()).hexdigest()
now = datetime.datetime.now(datetime.timezone.utc).isoformat()
config = json.loads((R / 'environment/environment.json').read_text())
accepted = [
    'CutoffRadialTarget-001', 'CutoffRadialScalar-004', 'CutoffRadialModel-002',
    'CutoffRadialRoot-002', 'CutoffRadialConsumer-001', 'CutoffRadialSmoothTarget-001',
    'CutoffRadialDifferential-003', 'CutoffRadialSmooth-001',
    'CutoffRadialSmoothConsumer-001', 'AuditCutoffRadial-002',
]
records = []
for name in accepted:
    p = R / 'build' / f'{name}.json'
    d = json.loads(p.read_text())
    source = R / 'source' / f'{d["module"]}.lean'
    assert d['exit_code'] == 0 and d['raw_exit_code'] == 0
    assert not d['watchdog_reason'] and not d['timed_out'] and not d['error']
    assert H(source) == d['source_sha256'] == d['source_sha256_after']
    assert H(d['source_snapshot']) == d['source_snapshot_sha256'] == H(source)
    assert H(d['log_path']) == d['log_sha256']
    assert H(d['olean_path']) == d['olean_sha256']
    assert H(d['environment_snapshot']) == d['environment_sha256']
    assert d['environment_sha256_after'] == H(R / 'environment/environment.json')
    assert H(R / 'environment/build.py') == d['wrapper_sha256']
    log = Path(d['log_path']).read_text()
    assert 'warning:' not in log and 'error:' not in log
    records.append({
        'name': name, 'receipt': str(p), 'receipt_sha256': H(p),
        'source': str(source), 'source_sha256': H(source),
        'snapshot': d['source_snapshot'], 'snapshot_sha256': H(source),
        'log': d['log_path'], 'log_sha256': d['log_sha256'],
        'object': d['olean_path'], 'object_sha256': d['olean_sha256'],
        'environment_snapshot': d['environment_snapshot'],
        'environment_sha256': d['environment_sha256'], 'exit_code': 0,
    })
freezes = []
for name in ['TARGET_FREEZE.sha256', 'SMOOTH_TARGET_FREEZE.sha256']:
    digest, rel = (R / name).read_text().split()
    assert H(R / rel) == digest
    freezes.append({'freeze_file': name, 'source': rel, 'source_sha256': digest,
                    'current_source_matches_frozen_bytes': True})
gate = Path(records[-1]['log']).read_text()
count = int(re.search(r'^COUNT\t(\d+)$', gate, re.M).group(1))
counts = {n: int(c) for n, c in re.findall(r'^MODULE\t([^\t]+)\t(\d+)$', gate, re.M)}
assert count == 81 and len(counts) == 9 and sum(counts.values()) == count
assert 'STD3\t#[propext, Classical.choice, Quot.sound]' in gate
audit_lines = [x.split('\t') for x in gate.splitlines() if x.startswith('AUDIT\t')]
assert len(audit_lines) == 81
for p in (R / 'source').glob('*.lean'):
    if p.stem.startswith('Audit'):
        continue
    content = p.read_text()
    assert not re.search(r'\b(sorry|admit|native_decide|implemented_by)\b', content)
    assert not re.search(r'^\s*(axiom|unsafe|partial)\s', content, re.M)

def resolved_object(module):
    rel = Path(module.replace('.', '/')).with_suffix('.olean')
    for directory in config['LEAN_PATH'].split(':'):
        candidate = Path(directory) / rel
        if candidate.is_file():
            return candidate
    raise RuntimeError(f'No resolved object for {module}')

named_sources = {
    'ActualJointRoundingContract': C / 'research/git_codex/actual_joint_rounding_contract/ActualJointRoundingContract.lean',
    'NativeRoundingData': I / 'research/terminal_codex_wave_20261018/proper_joint_handles/resume-007/NativeRoundingData.lean',
    'UniformClusterRounding': I / 'research/terminal_codex_wave_20261018/proper_joint_handles/resume-010/UniformClusterRounding.lean',
    'DifferentialGeometry.Topology.Morse.Attachment.ModelHandle': DG / 'DifferentialGeometry/Topology/Morse/Attachment/ModelHandle.lean',
    'DifferentialGeometry.Topology.Morse.Attachment.ModelCell': DG / 'DifferentialGeometry/Topology/Morse/Attachment/ModelCell.lean',
    'Mathlib.Analysis.Calculus.ImplicitContDiff': M / 'Mathlib/Analysis/Calculus/ImplicitContDiff.lean',
    'Mathlib.Analysis.Calculus.ImplicitFunction.ProdDomain': M / 'Mathlib/Analysis/Calculus/ImplicitFunction/ProdDomain.lean',
}
suppliers = []
for module, source in named_sources.items():
    obj = resolved_object(module)
    suppliers.append({'module': module, 'source': str(source), 'source_sha256': H(source),
                      'object_first_resolved_in_accepted_environment': str(obj),
                      'object_resolved_path': str(obj.resolve()), 'object_sha256': H(obj),
                      'rebuilt_in_this_task': False,
                      'binding_status': 'Current named source and inherited resolved object pinned separately; no new supplier source-to-object rebuild certificate asserted.'})
prior_evidence = []
for rel in [
    'research/git_codex/actual_joint_rounding_contract/verification.json',
    'research/git_codex/actual_regular_morse_sphere_levels/verification.json',
    'research/git_codex/actual_original_countable_morse_decomposition/verification.json',
]:
    p = C / rel
    assert p.is_file()
    prior_evidence.append({'path': str(p), 'sha256': H(p)})
compiler = {'path': config['lean'], 'sha256': H(config['lean']),
            'version': subprocess.check_output([config['lean'], '--version'], text=True).strip()}
assert '4.35.0' in compiler['version']
contract = Path('/Users/zeng/Lean4D-worktrees/integration/coord/lead/tasks/CX-INTERNAL-ACTUAL-CUTOFF-RADIAL-ROOT/TASK.md')
contract_pin = {'path': str(contract), 'sha256': H(contract),
                'parent_supplied_commit': '1fa4b804032e078f36ef0efbf39cce65812b9e1e',
                'git_operations_by_this_worker': False}
spec = R.parent / 'actual_free_face_isotopy_next_spec'
spec_pins = [{'path': str(spec / n), 'sha256': H(spec / n)} for n in ['REPORT.md', 'SPEC.json']]
remaining = [
    'Native same-chart normalized radial field and patching to a global spatial field',
    'Actual suspension S and regular-level band B trajectories and ODE uniqueness comparisons',
    'Original unconditional fullTubeCorrectionTarget',
    'Prescribed Whitney framing compatibility, DET, and the full original Freedman theorem',
]
def write_json(name, value):
    (R / name).write_text(json.dumps(value, indent=2, ensure_ascii=False) + '\n')

write_json('SUPPLIER_PINS.json', {
    'at': now, 'policy': 'Only named used model/rounding/IFT sources and first-resolved inherited objects are pinned. No dependency rebuild, broad census, or new source-to-object claim for suppliers.',
    'suppliers': suppliers, 'prior_supplier_evidence': prior_evidence,
    'compiler': compiler, 'task_contract': contract_pin, 'starting_spec': spec_pins,
})
ver = {
    'status': 'AUTHOR_CP1_CP2_ACTUAL_FULL_CUTOFF_RADIAL_ROOT_PASS', 'at': now,
    'compiler': compiler, 'task_contract': contract_pin,
    'raw_targets_frozen_and_unchanged': freezes,
    'cp1': 'Actual full-cutoff model root existence, uniqueness in target interval, bounds, model radial/time derivatives, selected root and exact endpoints',
    'cp2': 'Actual parametric IFT gives positive smooth local extensions agreeing with selected root on the closed parameter domain; selected root is ContDiffOn on the whole domain',
    'raw_inputs': ['original index-two five-dimensional MorseChart RoundingData q', '0 < b', 'Ratios q b', 't in Icc 0 1', 'norm(u)^2 <= 3*b/4'],
    'no_successful_root_or_regularity_or_flow_input': True,
    'gate': 'AuditCutoffRadial-002', 'all_owned_count': count, 'module_counts': counts,
    'private_and_generated_included': True,
    'private_declaration_count': sum(x[3] == 'true' for x in audit_lines),
    'internal_generated_declaration_count': sum(x[4] == 'true' for x in audit_lines),
    'allowed_axioms': ['propext', 'Classical.choice', 'Quot.sound'],
    'std3_safety': 'PASS', 'owned_axiom_unsafe_partial_implementedBy_found': False,
    'warnings_in_accepted_receipts': 0, 'receipts': records,
    'no_dependency_rebuild': True, 'supplier_binding_limits': 'See SUPPLIER_PINS.json; local accepted builds are source-bound, inherited supplier sources and objects are separately pinned.',
    'independent_peer_review': 'NOT_PERFORMED_IN_THIS_AUTHOR_TASK',
    'human_full_freedman_semantics': 'NOT_REVIEWED',
    'fullTubeCorrectionTarget_proved_by_this_task': False,
    'full_original_freedman_complete': False, 'remaining_outside_scope': remaining,
}
write_json('VERIFICATION.json', ver)
history = []
for p in sorted((R / 'build').glob('*.json')):
    d = json.loads(p.read_text())
    history.append({'receipt': str(p), 'sha256': H(p), 'exit_code': d['exit_code'],
                    'watchdog_reason': d.get('watchdog_reason'),
                    'accepted_final': p.stem in accepted})
write_json('HOST_MANIFEST.json', {
    'at': now, 'host_platform': platform.platform(), 'compiler': compiler,
    'scope': str(R), 'source_root': str(R / 'source'), 'object_root': str(R / 'objects'),
    'accepted_source_object_bindings': records, 'environment': str(R / 'environment/environment.json'),
    'environment_sha256': H(R / 'environment/environment.json'),
    'wrapper': str(R / 'environment/build.py'), 'wrapper_sha256': H(R / 'environment/build.py'),
    'all_attempts_retained': history, 'failed_attempt_count': sum(x['exit_code'] != 0 for x in history),
    'supplier_pins': 'SUPPLIER_PINS.json', 'no_git_operations': True,
})
write_json('CHECKPOINT_FINAL.json', {
    'status': 'READY_FOR_PARENT_REVIEW_AND_COMMIT', 'at': now,
    'scope': str(R), 'namespace': 'Poincare4D.ActualCutoffRadialRoot',
    'CP1': 'PROVED_AND_COMPILED', 'CP2': 'PROVED_AND_COMPILED',
    'gate': 'AuditCutoffRadial-002', 'count': 81, 'logical_modules': 9,
    'warnings': 0, 'std3_safety': 'PASS', 'raw_freezes': freezes,
    'receipt': records[-1], 'verification': 'VERIFICATION.json',
    'handoff': 'HANDOFF.md', 'source_writes_complete': True,
    'remaining_outside_scope': remaining,
})
print(json.dumps({'status': ver['status'], 'count': count, 'modules': counts,
                  'gate_receipt_sha256': records[-1]['receipt_sha256'],
                  'gate_log_sha256': records[-1]['log_sha256'],
                  'failed_attempts_retained': sum(x['exit_code'] != 0 for x in history)}, indent=2))
