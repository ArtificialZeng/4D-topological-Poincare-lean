from pathlib import Path
from datetime import datetime, timezone
import hashlib
import json
import re

p = Path(__file__).resolve().parent
modules = ['UpperBeltOpenCover', 'ActualUpperLevelSimplyConnected', 'Audit']
def sha(q):
    return hashlib.sha256(q.read_bytes()).hexdigest()

eh = sha(p / 'environment.json')
final = []
for n, index in zip(modules, [5, 3, 1]):
    q = p / 'build' / f'{n}-{index:03d}.json'
    r = json.loads(q.read_text())
    source = p / (n + '.lean')
    assert r['exit_code'] == 0 and r['source_stable']
    assert sha(source) == r['source_sha256'] == r['source_sha256_after']
    assert r['environment_sha256'] == eh
    assert sha(Path(r['log_path'])) == r['log_sha256']
    if n != 'Audit':
        assert Path(r['log_path']).read_bytes() == b''
        assert not re.search(r'\b(sorry|admit|axiom|unsafe|partial|implementedBy)\b', source.read_text())
    final.append({'receipt_path': str(q), 'receipt_sha256': sha(q), 'receipt': r,
                  'object_path': str(p / 'objects' / (n + '.olean')),
                  'object_sha256': sha(p / 'objects' / (n + '.olean'))})
log = Path(final[-1]['receipt']['log_path']).read_text()
counts = dict((n, int(k)) for n, k in re.findall(r'^MODULE\t([^\t\n]+)\t(\d+)$', log, re.M))
assert counts == {'UpperBeltOpenCover': 38, 'ActualUpperLevelSimplyConnected': 3}
assert re.search(r'^COUNT\t41$', log, re.M)
version = json.loads((p / 'build/toolchain-version.json').read_text())
assert version['exit_code'] == 0 and '4.35.0' in version['output']
assert 'eb6cafb7290e8bd5f2937522d8d804f58f02bafc' in version['output']
assert version['environment_sha256'] == eh
base = p.parent
ref = Path('/Users/zeng/.codex/.chatgpt-projects/g-p-6ad1415d97d4819196422fe58fd19182/stable435/differential-geometry/DifferentialGeometry/Topology')
deps = [base / 'actual_literal_critical_tube_complements/ClosedTubeImages.lean',
        base / 'actual_smooth_literal_critical_complement/CanonicalLiteralOpens.lean',
        base / 'actual_smooth_literal_critical_complement/CanonicalLiteralDiffeomorph.lean',
        base / 'actual_morse_level_spheres/ActualBeltProductNeighborhood.lean',
        base / 'actual_upper_surgery_adjunction/UpperSurgeryAdjunction.lean',
        ref / 'VanKampen/SimplyConnectedUnion.lean',
        ref / 'FundamentalGroup/Sphere.lean']
files = [n + '.lean' for n in modules] + ['compile.py', 'freeze.py', 'environment.json',
        'REPORT.md', 'TASK.md', '.gitignore', 'build/toolchain-version.json']
manifest = {
    'task': 'CX-ACTUAL-UPPER-LEVEL-PI1',
    'status': 'AUTHOR_COMPILED_ALL_OWNED_AUDITED',
    'ready_for_root_commit': True,
    'frozen_at': datetime.now(timezone.utc).isoformat(),
    'scope': str(p),
    'namespace': 'Poincare4D.ActualUpperLevelPi1',
    'mathematical_modules': modules[:-1],
    'headline': 'actual_upper_simplyConnected_of_incomingLiteral',
    'explicit_remaining_input': 'SimplyConnectedSpace (incomingLiteralOpen hρ hρr), on the SAME original indexTwoChart',
    'upper_cover': 'actual outgoingLiteralOpen outside CLOSED beta tube plus ORIGINAL full open belt tube',
    'proved_whole_overlap': 'Annulus2(beta,r) times ORIGINAL CellBoundary3; both-direction Homeomorph, nonempty and path connected',
    'overlap_simple_connectivity_assumed_or_claimed': False,
    'desired_coverage_overlap_pi1_certificate_inputs': False,
    'same_original_D0_J_q_rho_F_Phi_and_canonical59_map': True,
    'entire_original_upper_FullLevel': True,
    'actual_upper63_surgeryAdjunction_SC_corollary': True,
    'all_owned_audit': {'counts': counts, 'total': 41,
        'allowed_transitive_axioms': ['propext', 'Classical.choice', 'Quot.sound'],
        'includes_generated_private_internal': True,
        'rejects': ['owned axioms', 'unsafe', 'partial', 'implementedBy']},
    'toolchain': version,
    'source_and_tool_sha256': {n: sha(p / n) for n in files},
    'final_receipts': final,
    'selected_dependency_source_sha256': {str(q): sha(q) for q in deps},
    'dependency_commits': {'canonical59': '56fe61392bfc3b0c7eca6fae24fd6637dec8f3a8',
        'literal42': '9ad1cf5a550361e03bece10089a7fadcda77678b',
        'upper63': '2e36e950729fd48660d20d0c85ecc2639ff452c5'},
    'remaining': ['Root-assigned actual incoming literal SC producer and same-original lower-level SC adapter.',
        'Working handle-sequence group induction and all later global theorems.'],
    'no_git_index_state_global_environment_or_old_source_edits': True,
    'unchanged_library_rebuilds': False,
    'independent_semantic_acceptance': 'root task; not claimed by author audit',
    'Freedman_10_1_proved': False,
    'full_5D_attachment_product_cancellation_or_original_Poincare_complete': False,
}
q = p / 'READY_FOR_COMMIT.json'
q.write_text(json.dumps(manifest, indent=2) + '\n')
print('FROZEN', q, 'SHA256', sha(q))
print('AUDIT 41 = 38 + 3; final math logs empty')
for n in modules[:-1]:
    print(n + '.lean', sha(p / (n + '.lean')))
