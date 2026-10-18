"""Freeze the completed independent evidence without changing any reviewed input."""
from pathlib import Path
from datetime import datetime, timezone
import hashlib
import json

HERE = Path(__file__).resolve().parent
ROOT = HERE.parent.parents[2]
sha = lambda path: hashlib.sha256(path.read_bytes()).hexdigest()
load = lambda path: json.loads(path.read_text())
verification = load(HERE / 'verification.json')
inputs = load(HERE / 'FINAL_INPUTS.json')
assert verification['pass'] and verification['all_compiled_declaration_count'] == 38
assert verification['fresh_modules'] == ['OriginalHandleDeformation']
assert verification['whole_sources_zero_diagnostics'] and verification['hashes_unchanged']
assert load(HERE / 'hashes-before.json') == load(HERE / 'hashes-after.json')
assert load(HERE / 'REUSED_RESEARCH_PROVENANCE.json')['pass']
assert load(HERE / 'author-census-comparison.json')['pass']
assert sha(ROOT / verification['source']) == verification['source_sha256']
for filename, expected in inputs['frozen_author_evidence'].items():
    assert sha(ROOT / filename) == expected, filename
for peer in inputs['accepted_peers']:
    directory = ROOT / peer['directory']
    assert sha(directory / 'verification.json') == peer['verification_sha256']
    assert sha(directory / peer['freeze_file']) == peer['freeze_sha256']
    assert sha(ROOT / peer['root_receipt']) == peer['root_receipt_sha256']
for filename in ['verify.py', 'FINAL_INPUTS.json', 'IndependentOwnershipAudit.lean', 'environment.json']:
    path = HERE / filename
    assert sha(path) == load(HERE / 'hashes-after.json')[str(path.relative_to(ROOT))]
out = HERE / 'FINAL_REVIEW_FREEZE.json'
assert not out.exists(), 'Do not replace a completed frozen review'
artifacts = {str(path.relative_to(HERE)): {'sha256': sha(path), 'bytes': path.stat().st_size} for path in sorted(HERE.rglob('*')) if path.is_file() and path != out}
result = {'pass': True, 'role': 'Independent nonauthor whole-source original index-one handle deformation review', 'recorded_utc': datetime.now(timezone.utc).isoformat(), 'verification_sha256': sha(HERE / 'verification.json'), 'report_sha256': sha(HERE / 'REPORT.md'), 'sources': verification['sources'], 'fresh_modules': verification['fresh_modules'], 'all_compiled_declarations': 38, 'central_spatial_radius': 1, 'outer_source_radius': 4, 'accepted_research_prerequisites_reused_readonly': 26, 'main_input_hashes_unchanged': 62778, 'scope': verification['scope'], 'artifacts': artifacts}
out.write_text(json.dumps(result, indent=2, ensure_ascii=False) + '\n')
for filename, record in artifacts.items():
    assert sha(HERE / filename) == record['sha256']
print('Final independent review frozen:', len(artifacts), 'artifacts')
for filename in ['verification.json', 'REPORT.md', out.name]:
    print(filename, sha(HERE / filename))
