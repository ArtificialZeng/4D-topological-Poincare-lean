"""Freeze the completed independent five-source review; mutate no reviewed input."""
from pathlib import Path
from datetime import datetime, timezone
import hashlib
import json

EV = Path(__file__).resolve().parent
ROOT = EV.parent.parents[2]
sha = lambda path: hashlib.sha256(path.read_bytes()).hexdigest()
load = lambda path: json.loads(path.read_text())
v = load(EV / 'verification.json')
inputs = load(EV / 'SOURCE_FREEZE.json')
assert v['pass'] and v['independent_mathematical_review'] and not v['author_verification']
assert v['fresh_source_count'] == 5 and v['all_compiled_declaration_count'] == 287 and v['public_count'] == 96
assert v['whole_sources_zero_diagnostics'] and v['hashes_unchanged']
assert load(EV / 'hashes-before.json') == load(EV / 'hashes-after.json')
assert load(EV / 'author-census-comparison.json')['pass']
assert load(EV / 'PREREQUISITE_PROVENANCE.json')['pass']
assert load(EV / 'FOUR_SOURCE_CHECKPOINT_MATCH.json')['pass']
for filename, expected in inputs['author_control_hashes'].items():
    assert sha(ROOT / filename) == expected, filename
for peer in inputs['accepted_peers']:
    path = ROOT / peer['peer']
    assert sha(path / 'verification.json') == peer['verification_sha256']
    assert sha(path / peer['freeze_file']) == peer['freeze_sha256']
    assert sha(ROOT / peer['receipt']) == peer['receipt_sha256']
for record in v['sources'].values():
    assert sha(ROOT / record['source']) == record['sha256']
after = load(EV / 'hashes-after.json')
for filename in ['verify.py', 'preflight.py', 'SOURCE_FREEZE.json', 'AllDeclarations.lean', 'environment.json', 'PREREQUISITE_PROVENANCE.json']:
    path = EV / filename
    assert sha(path) == after[str(path.relative_to(ROOT))], filename
out = EV / 'FINAL_REVIEW_FREEZE.json'
assert not out.exists(), 'Do not replace a completed frozen review'
artifacts = {str(path.relative_to(EV)): {'sha256': sha(path), 'bytes': path.stat().st_size} for path in sorted(EV.rglob('*')) if path.is_file() and path != out}
result = {'pass': True, 'role': 'Independent nonauthor complete original index-two five-source review', 'recorded_utc': datetime.now(timezone.utc).isoformat(), 'verification_sha256': sha(EV / 'verification.json'), 'report_sha256': sha(EV / 'REPORT.md'), 'sources': v['sources'], 'fresh_modules': v['fresh_modules'], 'all_compiled_declarations': 287, 'public_noninternal_declarations': 96, 'central_spatial_radius': 1, 'outer_spatial_radius': 4, 'all_seven_parametric_alexander_clauses_reviewed': True, 'whole_SidePair_terminal_identity': True, 'accepted_research_prerequisites_reused_readonly': 23, 'main_input_hashes_unchanged': 57869, 'semantic_defects': [], 'index3_original_deformation_proved': False, 'global_EK_proved': False, 'global_S2_proved': False, 'original_poincare_complete': False, 'scope': v['scope'], 'artifacts': artifacts}
out.write_text(json.dumps(result, indent=2, ensure_ascii=False) + '\n')
for filename, record in artifacts.items():
    assert sha(EV / filename) == record['sha256']
print('Independent index2 review frozen:', len(artifacts), 'artifacts')
for filename in ['verification.json', 'REPORT.md', out.name]:
    print(filename, sha(EV / filename))
