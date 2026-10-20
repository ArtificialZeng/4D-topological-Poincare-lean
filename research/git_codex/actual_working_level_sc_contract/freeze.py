from pathlib import Path
from datetime import datetime, timezone
import hashlib
import json
import re

p = Path(__file__).resolve().parent
def sha(q):
    return hashlib.sha256(q.read_bytes()).hexdigest()
eh = sha(p / 'environment.json')
final = []
for n, i in [('OriginalTailComponentEnds', 2), ('Audit', 1)]:
    q = p / 'build' / f'{n}-{i:03d}.json'
    r = json.loads(q.read_text())
    s = p / (n + '.lean')
    assert r['exit_code'] == 0 and r['source_stable']
    assert sha(s) == r['source_sha256'] == r['source_sha256_after']
    assert r['environment_sha256'] == eh and sha(Path(r['log_path'])) == r['log_sha256']
    if n != 'Audit':
        assert Path(r['log_path']).read_bytes() == b''
        assert not re.search(r'\b(sorry|admit|axiom|unsafe|partial|implementedBy)\b', s.read_text())
    final.append({'path': str(q), 'sha256': sha(q), 'receipt': r,
                  'object_path': str(p / 'objects' / (n + '.olean')),
                  'object_sha256': sha(p / 'objects' / (n + '.olean'))})
audit = Path(final[-1]['receipt']['log_path']).read_text()
assert re.search(r'^MODULE\tOriginalTailComponentEnds\t2$', audit, re.M)
assert re.search(r'^COUNT\t2$', audit, re.M)
version = json.loads((p / 'build/toolchain-version.json').read_text())
assert version['exit_code'] == 0 and '4.35.0' in version['output']
assert 'eb6cafb7290e8bd5f2937522d8d804f58f02bafc' in version['output']
assert version['environment_sha256'] == eh
b = p.parent
h = Path('/Users/zeng/.codex/.chatgpt-projects/g-p-6ad1415d97d4819196422fe58fd19182')
morse = h / 'stable435/differential-geometry/DifferentialGeometry/Topology/Morse'
facts = [b / 'actual_original_countable_morse_decomposition/OriginalCountableMorseDecomposition.lean',
         b / 'actual_countable_morse_supplier/ActualMorseInputs.lean',
         b / 'actual_relative_index_ordering/ActualCompactMorseSlab.lean',
         b / 'actual_relative_index_ordering/NativeRelativeRearrangement.lean',
         b.parent / 'parallel_codex/proper_end_exhaustion/ControlledExhaustion.lean',
         morse / 'Handle/Middle/Geometry/MiddleLevels.lean',
         morse / 'Handle/Middle/Configuration/MiddleSard.lean',
         morse / 'Handle/Middle/Cancellation.lean', morse / 'Handle/LowHandles.lean']
e = json.loads((p / 'environment.json').read_text())
objects = {}
for n in ['OriginalCountableMorseDecomposition', 'ControlledExhaustion']:
    for d in e['LEAN_PATH'].split(':'):
        q = Path(d) / (n + '.olean')
        if q.exists():
            objects[n] = {'path': str(q), 'sha256': sha(q)}
            break
files = ['OriginalTailComponentEnds.lean', 'Audit.lean', 'compile.py', 'freeze.py',
         'environment.json', 'REPORT.md', 'TRIAD_CONTRACT.md', 'TASK.md', '.gitignore',
         'build/toolchain-version.json']
ready = {
    'task': 'CX-ACTUAL-WORKING-LEVEL-END-COMPONENTS',
    'status': 'AUTHOR_COMPILED_ALL_OWNED_AUDITED_WITH_EXACT_REMAINING_CONTRACT',
    'ready_for_root_commit': True,
    'frozen_at': datetime.now(timezone.utc).isoformat(), 'scope': str(p),
    'namespace': 'Poincare4D.ActualWorkingLevelEndComponents',
    'mathematical_modules': ['OriginalTailComponentEnds'],
    'theorems': ['original_noncompact_tail_component_trajectories',
                 'original_noncompact_tail_component_meets_both_ends'],
    'actual_input': 'SAME OriginalRealization R, n, x and noncompact ambient closure of connectedComponentIn ((R.exhaustion n) complement) x',
    'actual_output': 'An escaping point beyond next actual compact stage; BOTH whole original deformation trajectories stay in same component; actual bottom p and top q in that component.',
    'group_component_isomorphism_or_level_SC_input': False,
    'component_injectivity_handle_exchange_or_closed_tail_correspondence_proved': False,
    'all_owned_audit': {'total': 2, 'counts': {'OriginalTailComponentEnds': 2},
        'includes_generated_private_internal': True,
        'allowed_transitive_axioms': ['propext', 'Classical.choice', 'Quot.sound'],
        'rejects': ['owned axioms', 'unsafe', 'partial', 'implementedBy']},
    'source_and_tool_sha256': {n: sha(p / n) for n in files},
    'final_receipts': final, 'toolchain': version,
    'selected_source_facts_sha256': {str(q): sha(q) for q in facts},
    'reference_handle_sources': 'Source-inspected only; no reference ordering/cancellation rebuild or instantiation claimed.',
    'selected_existing_dependency_objects': objects,
    'triad_contract': 'TRIAD_CONTRACT.md',
    'remaining': ['Root filled hull and DS113 frontier input; no duplicate authored here.',
        'Closed-tail/collar correspondence and actual end-component injectivity via finite 1-handle exchanges.',
        'Subsequent relative pi1/H2/frontier improvements and collared compact triads.',
        'SAME-W genuine relative 2/3-handle presentation and actual working-middle group/SC consumers.'],
    'no_SC_W_to_SC_level_inference': True,
    'initial_five_StepControl_conditions_reproved': False,
    'no_git_index_state_global_environment_or_old_source_edits': True,
    'dependency_rebuilds_or_other_writer_duplication': False,
    'independent_semantic_acceptance': 'Root task; not claimed by author audit.',
    'global_middleSC_handle_product_or_original_Poincare_claimed': False,
}
q = p / 'READY_FOR_COMMIT.json'
q.write_text(json.dumps(ready, indent=2) + '\n')
print('FROZEN', q, 'SHA256', sha(q))
print('SOURCE OriginalTailComponentEnds.lean', sha(p / 'OriginalTailComponentEnds.lean'))
print('MATH002 EXIT0 EMPTY; FIRST ALL-OWNED AUDIT001 PASS 2 STANDARD3')
