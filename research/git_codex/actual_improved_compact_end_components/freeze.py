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
for n, i in [('OriginalCompactEndControl', 2), ('ActualFilledEndComponents', 1), ('Audit', 1)]:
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
for n,c in [('OriginalCompactEndControl',7),('ActualFilledEndComponents',8)]:
    assert re.search(rf'^MODULE\t{n}\t{c}$', audit, re.M)
assert re.search(r'^COUNT\t15$', audit, re.M)
version = json.loads((p / 'build/toolchain-version.json').read_text())
assert version['exit_code'] == 0 and '4.35.0' in version['output']
assert 'eb6cafb7290e8bd5f2937522d8d804f58f02bafc' in version['output']
assert version['environment_sha256'] == eh
e = json.loads((p / 'environment.json').read_text())
objects = {}
for n in ['OriginalTailComponentEnds', 'OriginalCountableMorseDecomposition',
          'ControlledExhaustion', 'FilledHullDefs', 'FilledHullCompact',
          'CompactComponentFrontierCover', 'CompactHoleFrontier']:
    for d in e['LEAN_PATH'].split(':'):
        q = Path(d) / (n + '.olean')
        if q.exists():
            objects[n] = {'path': str(q), 'sha256': sha(q)}
            break
    assert n in objects, n
files = ['OriginalCompactEndControl.lean','ActualFilledEndComponents.lean','Audit.lean',
         'compile.py','freeze.py','environment.json','REPORT.md','.gitignore',
         'build/toolchain-version.json']
for q in sorted((p / 'build').glob('*.json')):
    if str(q.relative_to(p)) not in files:
        files.append(str(q.relative_to(p)))
for q in sorted((p / 'build').glob('*.log')):
    files.append(str(q.relative_to(p)))
b=p.parent
provenance = [b/'actual_working_level_sc_contract/OriginalTailComponentEnds.lean',
    b/'actual_working_level_sc_contract/probes/ProbeLocalTopology.lean',
    b/'actual_working_level_sc_contract/probes/ProbeLocalTopology-005.json',
    b/'filled_compact_hull/FilledHullDefs.lean',b/'filled_compact_hull/FilledHullCompact.lean',
    b/'actual_original_countable_morse_decomposition/OriginalCountableMorseDecomposition.lean']
provenance = [q for q in provenance if q.exists()]
ready = {
    'task':'CX-ACTUAL-IMPROVED-COMPACT-END-COMPONENTS',
    'status':'AUTHOR_COMPILED_ALL_OWNED_STD3_AUDITED',
    'ready_for_root_commit':True,'frozen_at':datetime.now(timezone.utc).isoformat(),
    'scope':str(p),'namespace':'Poincare4D.ActualImprovedCompactEndComponents',
    'source_files':['OriginalCompactEndControl.lean','ActualFilledEndComponents.lean','Audit.lean'],
    'mathematical_modules':['OriginalCompactEndControl','ActualFilledEndComponents'],
    'main_theorems':['original_compact_end_cleanup','original_filled_component_trajectories',
                     'original_filled_component_meets_both_ends','original_filledHull_control'],
    'actual_input':'SAME OriginalRealization R on its actual CappedCylinder U; arbitrary compact K.',
    'actual_output':'Compact filled hull containing K; nonempty surviving tail; exact old component identity and noncompact closure; both literal physical ends meet every surviving component. Stronger theorem constructs compact L with all FIVE original controls and escaping y with BOTH whole original trajectories staying in the same component.',
    'desired_new_control_trajectory_or_noncompact_component_input_in_final_producer':False,
    'original_realization_exhaustion_eq_and_maps_unchanged':True,
    'DS114_dependency':False,
    'all_owned_audit':{'total':15,'counts':{'OriginalCompactEndControl':7,'ActualFilledEndComponents':8},
        'includes_generated_private_internal':True,
        'allowed_transitive_axioms':['propext','Classical.choice','Quot.sound'],
        'rejects':['owned axioms','unsafe','partial','implementedBy']},
    'primary_receipt':final[1]['path'],'audit_receipt':final[2]['path'],
    'final_receipts':final,'toolchain':version,
    'files':files,'all_paths':[str(p/n) for n in files]+[str(p/'READY_FOR_COMMIT.json')],
    'file_sha256':{n:sha(p/n) for n in files},
    'selected_provenance_source_sha256':{str(q):sha(q) for q in provenance},
    'selected_existing_dependency_objects':objects,
    'dependency_hosts':{'filled_hull':'95004bd03a2a985a3f1cc837b17e899145c94c8d',
        'frontier_cover_helper':'cf19acf5c44b05cb75cc12138d9f092d91690e8c',
        'original_endpoint':'dbbe7328e18f8f1c7cef78e3675734698353d380'},
    'remaining':['Component injectivity and finite actual 1-handle exchanges.',
        'Actual closed-tail collar/frontier correspondence and regularity.',
        'Relative pi1/H2/frontier improvements, collared triads and relative 2/3-handle presentation.',
        'Actual working-middle simple connectivity, cancellation, proper product and original theorem.'],
    'no_git_index_state_engine_global_environment_or_old_source_edits':True,
    'dependency_rebuilds_or_other_writer_duplication':False,
    'independent_semantic_acceptance':'Root task; not claimed by author audit.',
    'original_theorem_complete':False,
}
q=p/'READY_FOR_COMMIT.json'
q.write_text(json.dumps(ready,indent=2)+'\n')
print('FROZEN',q,'SHA256',sha(q))
print('MATH002/001 EXIT0 EMPTY; FIRST ALL-OWNED AUDIT001 PASS 15 STANDARD3')
