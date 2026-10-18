"""Integrate the independently reviewed actual ambient co-core ball chart."""
from pathlib import Path
import hashlib, json, re

r = Path(__file__).resolve().parents[2]
g = r / 'research/build435stable'
p = r / 'stable435/formal'
sha = lambda f: hashlib.sha256(f.read_bytes()).hexdigest()
base = json.loads((g / 'main-verification.json').read_text())
assert base['verification_passed'] and base['module_count'] == 450
assert base['axiom_check_count'] == 7629
assert all(sha(r / f) == h for f, h in base['sources'].items())
old = {str(f.relative_to(p)): sha(f) for f in (p / 'Poincare4D').glob('*.lean')}
assert len(old) == 450
author_path = 'research/cocore_ball_neighborhood/evidence/verification.json'
peer_path = 'research/cocore_ball_neighborhood_peer_review/evidence/verification.json'
author, peer = [json.loads((r / f).read_text()) for f in [author_path, peer_path]]
for result in [author, peer]:
    assert result['pass'] and result['all_public_queries'] == 19
    assert result['source_count'] == 1
    assert result['hashes_unchanged'] and result['freeze_matches']
    assert not result['unresolved_imports'] and not result['forbidden_tokens']
    assert set(result['axioms']) <= {'propext', 'Classical.choice', 'Quot.sound'}
assert author['sources'] == peer['sources']
source = r / 'research/cocore_ball_neighborhood/CocoreBallNeighborhood.lean'
assert peer['sources'] == {str(source.relative_to(r)): sha(source)}
assert sha(source) == 'd35b9fce04770a784dcf95a28d6721da33d63058e65468063a5e4404bdf8b9ed'
target = p / 'Poincare4D/CocoreBallNeighborhood.lean'
assert not target.exists()
assert source.read_text().startswith('import Poincare4D.CocoreHemisphereChart\nimport Poincare4D.CocoreBall\n')
audit = g / 'AxiomAudit.lean'
a = audit.read_text()
old_queries = re.findall(r'^#print axioms (\S+)$', a, re.M)
new_queries = re.findall(r'^#print axioms (\S+)$',
    (r / 'research/cocore_ball_neighborhood_peer_review/evidence/AxiomAudit.lean').read_text(), re.M)
assert len(old_queries) == 7629 and len(new_queries) == 19
assert len(set(old_queries + new_queries)) == 7648
target.write_bytes(source.read_bytes())
agg = p / 'Poincare4D.lean'
agg.write_text(agg.read_text() + 'import Poincare4D.CocoreBallNeighborhood\n')
audit.write_text(a + '\n' + ''.join('#print axioms ' + q + '\n' for q in new_queries))
assert all(sha(p / f) == h for f, h in old.items())
record = {
    'scope': 'A whole Euclidean three-space open embedding into the actual S3, restricting on the entire closed unit ball to the same co-core parameterization; open ball and sphere images are exactly the global interior and frontier of the actual foot. No simultaneous pair placement, joining union ball recognition, Kirby framing, Casson standardness or original theorem is claimed.',
    'local_module_count_before': 450, 'local_module_count_after': 451,
    'vendor_module_count': 41, 'new_public_queries': 19,
    'total_public_queries_requested': 7648,
    'previous_450_proof_sources_unchanged': True,
    'previous_source_sha256': old,
    'new_source_mapping': [{'research_source': str(source.relative_to(r)),
        'research_sha256': sha(source), 'canonical_source': str(target.relative_to(r)),
        'canonical_sha256': sha(target), 'entire_source_byte_identical': True}],
    'author_verification': author_path, 'independent_review': peer_path,
    'full_original_theorem_proved': False, 'submitted': False,
}
(g / 'cocore-ball-neighborhood-integration.json').write_text(json.dumps(record, indent=2) + '\n')
print(json.dumps({k: v for k, v in record.items() if k not in ['previous_source_sha256', 'new_source_mapping']}, indent=2))
