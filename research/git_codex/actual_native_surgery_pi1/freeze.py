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
for n in ['ActualUpperLevelFromIncoming', 'Audit']:
    q = p / 'build' / (n + '-001.json')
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
log = Path(final[-1]['receipt']['log_path']).read_text()
assert re.search(r'^MODULE\tActualUpperLevelFromIncoming\t2$', log, re.M)
assert re.search(r'^COUNT\t2$', log, re.M)
version = json.loads((p / 'build/toolchain-version.json').read_text())
assert version['exit_code'] == 0 and '4.35.0' in version['output']
assert 'eb6cafb7290e8bd5f2937522d8d804f58f02bafc' in version['output']
assert version['environment_sha256'] == eh
d = Path('/Users/zeng/Lean4D-worktrees/deepseek-4/research/git_deepseek/DS-112-native-literal-complement-pi1')
dr = d / 'build/NativeLiteralComplementPi1-002.json'
dep = json.loads(dr.read_text())
assert dep['exit_code'] == 0 and dep['source_stable']
assert sha(d / 'NativeLiteralComplementPi1.lean') == dep['source_sha256'] == 'be5119c5e4e9b364ece0c90551fbf6721113d3e714e267fab1db03bd1b52644c'
assert sha(d / 'objects/NativeLiteralComplementPi1.olean') == dep['olean_sha256']
assert sha(Path(dep['log_path'])) == dep['log_sha256']
files = ['ActualUpperLevelFromIncoming.lean', 'Audit.lean', 'compile.py', 'freeze.py',
         'environment.json', 'REPORT.md', 'TASK.md', '.gitignore', 'build/toolchain-version.json']
ready = {
    'task': 'CX-ACTUAL-NATIVE-SURGERY-PI1',
    'status': 'AUTHOR_COMPILED_ALL_OWNED_AUDITED',
    'ready_for_root_commit': True,
    'frozen_at': datetime.now(timezone.utc).isoformat(), 'scope': str(p),
    'namespace': 'Poincare4D.ActualNativeSurgeryPi1',
    'mathematical_modules': ['ActualUpperLevelFromIncoming'],
    'theorems': ['actual_upper_simplyConnected_of_incomingLevel',
                 'actual_surgeryAdjunction_simplyConnected_of_incomingLevel'],
    'remaining_input': 'SimplyConnectedSpace (AttachingLevel SAME original indexTwoChart Dq)',
    'incomingLiteral_SC_is_derived_by_actual_DS112': True,
    'same_original_D0_J_q_hq_rho_actual_F_Phi': True,
    'conclusions': ['ENTIRE SAME original upper FullLevel c+handleHeight Dq/2 is simply connected',
                    'Unchanged original surgeryAdjunction is simply connected'],
    'all_owned_audit': {'total': 2, 'counts': {'ActualUpperLevelFromIncoming': 2},
        'includes_generated_private_internal': True,
        'allowed_transitive_axioms': ['propext', 'Classical.choice', 'Quot.sound'],
        'rejects': ['owned axioms', 'unsafe', 'partial', 'implementedBy']},
    'source_and_tool_sha256': {n: sha(p / n) for n in files},
    'final_receipts': final, 'toolchain': version,
    'dependency_commits': {'actual_upper41': 'a38f1236db2fe560540ec8bae55d73653f337970',
        'DS112': 'b3c544612cc3f486a8629e6e433423866903cbcd',
        'DS111': '566a8746cda5a2282e22e7307ba8295b379dad9b',
        'positive_closed_exterior': '450b0378d98df10ef110fdbb9d8ab548eae19b38',
        'DS110': 'b2a80fa85b75d1ca43c736e07a7d8fa6db8e10ca'},
    'DS112_selected_receipt': {'path': str(dr), 'sha256': sha(dr), 'receipt': dep},
    'DS112_host_provenance': 'Root relay after author audit and successful guarded host; source unchanged. Historical compile environment preserved.',
    'upper41_source_sha256': {n: sha(p.parent / 'actual_upper_level_pi1_spec' / n)
        for n in ['UpperBeltOpenCover.lean', 'ActualUpperLevelSimplyConnected.lean', 'READY_FOR_COMMIT.json']},
    'remaining': ['Genuine incoming whole-level SC supply and full working-level induction.',
        'All later Whitney/Casson/DET, cancellation and product conclusions.'],
    'no_SC_W_inference_or_new_desired_certificate_inputs': True,
    'no_git_index_state_global_environment_or_old_source_edits': True,
    'dependency_rebuilds_or_DS112_audit_duplication': False,
    'independent_semantic_acceptance': 'Root task; not claimed by author audit.',
    'global_induction_Freedman10_1_full5D_or_original_Poincare_claimed': False,
}
q = p / 'READY_FOR_COMMIT.json'
q.write_text(json.dumps(ready, indent=2) + '\n')
print('FROZEN', q, 'SHA256', sha(q))
print('SOURCE ActualUpperLevelFromIncoming.lean', sha(p / 'ActualUpperLevelFromIncoming.lean'))
print('FIRST MATH001 EXIT0 EMPTY; FIRST ALL-OWNED AUDIT001 PASS 2 STANDARD3')
