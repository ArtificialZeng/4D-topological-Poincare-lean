"""Integrate independently reviewed marked co-core, flat-face and standard-cylinder constructions."""
from pathlib import Path
import hashlib, json, re
r = Path(__file__).resolve().parents[2]
p = r / 'stable435/formal'
g = r / 'research/build435stable'
sha = lambda f: hashlib.sha256(f.read_bytes()).hexdigest()
base = json.loads((g / 'main-verification.json').read_text())
assert base['verification_passed'] and base['module_count'] == 456
assert all(sha(r / f) == h for f, h in base['sources'].items())
old = {str(f.relative_to(p)): sha(f) for f in (p / 'Poincare4D').glob('*.lean')}
assert len(old) == 456
# peer directory, author directory, author evidence directory, names, public count
batches = [('cocore_marked_ball_peer_review', 'cocore_marked_ball', 'evidence', ['CocoreMarkedBall'], 19), ('cocore_cylinder_coordinates_peer_review', 'cocore_cylinder_coordinates', 'evidence', ['CocoreCylinderCoordinates'], 14), ('cocore_flat_face_chart_peer_review', 'cocore_flat_face_chart', 'evidence', ['FlatFaceCoordinates', 'FlatFaceSphereChart'], 58), ('standard_joining_cylinder_peer_review', 'standard_joining_cylinder', 'evidence', ['StandardJoiningCylinder'], 29)]


sources, new_queries, review_records = [], [], []
for peerfolder, authorfolder, evidencefolder, names, count in batches:
    peername = 'research/' + peerfolder + '/evidence/verification.json'
    authorname = 'research/' + authorfolder + '/' + evidencefolder + '/verification.json'
    peer, author = [json.loads((r / n).read_text()) for n in [peername, authorname]]
    for result in [peer, author]:
        assert result['pass'] and result['all_public_queries'] == count
        assert result['hashes_unchanged'] and result['freeze_matches']
        assert not result['unresolved_imports'] and not result['forbidden_tokens']
        assert set(result['axioms']) <= {'propext', 'Classical.choice', 'Quot.sound'}
    assert peer['sources'] == author['sources']
    expected = peer['sources']
    fs = [r / 'research' / authorfolder / (name + '.lean') for name in names]
    assert set(expected) == {str(f.relative_to(r)) for f in fs}
    assert all(sha(f) == expected[str(f.relative_to(r))] for f in fs)
    qs = re.findall(r'^#print axioms (\S+)$',
        (r / 'research' / peerfolder / 'evidence/AxiomAudit.lean').read_text(), re.M)
    assert len(qs) == count and len(set(qs)) == count
    new_queries += qs
    sources += fs
    review_records.append({'independent_review': peername, 'author_verification': authorname,
                           'module_names': names, 'public_queries': count,
                           'frozen_source_sha256': expected})
assert len(sources) == 5 and len(new_queries) == 120
assert all(not (p / 'Poincare4D' / f.name).exists() for f in sources)
audit = g / 'AxiomAudit.lean'
a = audit.read_text()
previous_queries = re.findall(r'^#print axioms (\S+)$', a, re.M)
assert len(previous_queries) == 7725
assert len(set(previous_queries + new_queries)) == 7845
rewrite = {Path(f).stem: 'Poincare4D.' + Path(f).stem for f in old}
rewrite.update({f.stem: 'Poincare4D.' + f.stem for f in sources})
def body(s):
    return ''.join(l for l in s.splitlines(keepends=True) if not l.startswith('import '))
planned = []
for f in sources:
    source = f.read_text()
    canonical = re.sub(r'^import (\S+)$', lambda m: 'import ' + rewrite.get(m[1], m[1]), source, flags=re.M)
    assert body(source) == body(canonical)
    planned.append((f, p / 'Poincare4D' / f.name, canonical))
records = []
for f, target, canonical in planned:
    target.write_text(canonical)
    records.append({'research_source': str(f.relative_to(r)), 'research_sha256': sha(f),
                    'canonical_source': str(target.relative_to(r)), 'canonical_sha256': sha(target),
                    'proof_body_byte_identical': True})
agg = p / 'Poincare4D.lean'
agg.write_text(agg.read_text() + ''.join('import Poincare4D.' + f.stem + '\n' for f in sources))
audit.write_text(a + '\n' + ''.join('#print axioms ' + n + '\n' for n in new_queries))
assert all(sha(p / f) == h for f, h in old.items())
record = {
    'scope': 'Actual co-core marked ball with full stereographic disk parameters; explicit co-core/cylinder and long-cylinder D3 homeomorphisms; actual full flat-face boundary chart including the corner circle; ordinary two-foot endpoint adjunction identified with the long cylinder retaining every transverse parameter. Actual joined union D3 recognition is a remaining consumer; no ambient standard position, framing or original theorem is asserted.',
    'local_module_count_before': 456, 'local_module_count_after': 456 + len(sources),
    'vendor_module_count': 41, 'new_public_queries': len(new_queries),
    'total_public_queries_requested': len(previous_queries) + len(new_queries),
    'previous_456_proof_sources_unchanged': True, 'previous_source_sha256': old,
    'new_source_mapping': records, 'independent_reviews': review_records,
    'full_original_theorem_proved': False, 'submitted': False,
}
(g / 'marked-ball-and-standard-cylinder-integration.json').write_text(json.dumps(record, indent=2) + '\n')
print(json.dumps({k: v for k, v in record.items() if k not in ['previous_source_sha256', 'new_source_mapping', 'independent_reviews']}, indent=2))
