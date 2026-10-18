"""Freeze the completed bounded independent review and its precise scope."""
from pathlib import Path
from datetime import datetime, timezone
import hashlib
import json

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[2]
sha = lambda path: hashlib.sha256(path.read_bytes()).hexdigest()
load = lambda path: json.loads(path.read_text())
verification = load(HERE / 'verification.json')
inputs = load(HERE / 'SOURCE_FREEZE.json')
assert verification['pass'] and verification['all_compiled_declaration_count'] == 164
assert verification['fresh_mathematical_source_count'] == 5 and verification['fresh_command_audit_source_count'] == 1
assert verification['whole_sources_zero_diagnostics'] and verification['hashes_unchanged']
assert not verification['intrinsic_zero_framing_proved'] and not verification['whitehead_recognition_proved']
assert load(HERE / 'hashes-before.json') == load(HERE / 'hashes-after.json')
assert load(HERE / 'author-census-comparison.json')['pass']
for filename, expected in (inputs['author_frozen_artifacts'] | inputs['accepted_peer_artifacts']).items():
    assert sha(ROOT / filename) == expected, filename
for record in verification['sources'].values():
    assert sha(ROOT / record['source']) == record['sha256']
prior = load(HERE / 'FROZEN_RESUME003_ARTIFACTS.json')
assert prior['pass'] and prior['artifact_count'] == 11
for filename, expected in prior['artifacts'].items():
    assert sha(ROOT / filename) == expected
for filename in ['verify.py', 'SOURCE_FREEZE.json', 'IndependentOwnershipAudit.lean', 'environment.json']:
    path = HERE / filename
    assert sha(path) == load(HERE / 'hashes-after.json')[str(path.relative_to(ROOT))]
out = HERE / 'FINAL_REVIEW_FREEZE.json'
assert not out.exists(), 'Do not replace a completed frozen review'
artifacts = {str(path.relative_to(HERE)): {'sha256': sha(path), 'bytes': path.stat().st_size} for path in sorted(HERE.rglob('*')) if path.is_file() and path != out}
result = {'pass': True, 'role': 'Independent nonauthor frozen Casson clasp 004 intersection/orientation review', 'recorded_utc': datetime.now(timezone.utc).isoformat(), 'verification_sha256': sha(HERE / 'verification.json'), 'report_sha256': sha(HERE / 'REPORT.md'), 'sources': verification['sources'], 'fresh_modules': verification['fresh_modules'], 'all_compiled_declarations': 164, 'mathematical_source_declarations': 160, 'supplied_command_audit_declarations': 4, 'main_input_hashes_unchanged': 65937, 'source_defects': [], 'documentation_scope_qualification': verification['handoff_scope_findings'], 'intrinsic_zero_framing_proved': False, 'whitehead_recognition_proved': False, 'split_pair_claim_formalized': False, 'original_poincare_complete': False, 'scope': verification['scope'], 'artifacts': artifacts}
out.write_text(json.dumps(result, indent=2, ensure_ascii=False) + '\n')
for filename, record in artifacts.items():
    assert sha(HERE / filename) == record['sha256']
print('Independent review frozen:', len(artifacts), 'artifacts')
for filename in ['verification.json', 'REPORT.md', out.name]:
    print(filename, sha(HERE / filename))
