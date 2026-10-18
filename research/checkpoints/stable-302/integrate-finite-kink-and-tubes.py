"""Integrate independently checked finite-kink geometry and actual boundary tubes, preserving old proofs."""
from pathlib import Path
import hashlib, json, re

r = Path(__file__).resolve().parents[2]
p = r / 'stable435/formal'
g = r / 'research/build435stable'
sha = lambda f: hashlib.sha256(f.read_bytes()).hexdigest()
base = json.loads((g / 'main-verification.json').read_text())
assert base['verification_passed'] and base['module_count'] == 225
assert all(sha(r / f) == h for f, h in base['sources'].items())
old = {str(f.relative_to(p)): sha(f) for f in (p / 'Poincare4D').glob('*.lean')}
assert len(old) == 225
batches = [
    ('research/local_plumbing_port_swap_peer_review/evidence/verification.json',
     'research/local_plumbing_port_swap_peer_review/evidence/AxiomAudit.lean',
     'research/local_plumbing_port_swap', ['LocalPlumbingPortSwap'], 12),
    ('research/two_kink_generator_tubes_peer_review/evidence/verification.json',
     'research/two_kink_generator_tubes_peer_review/evidence/AxiomAudit.lean',
     'research/two_kink_generator_tubes', ['PlaneCompression', 'GeneratorCorridor',
        'CorridorEmbeddings', 'CommonGeneratorBlocks', 'TwoKinkGeneratorTubes',
        'TubeBoundary', 'TubeBoundaryInterior', 'TubeCoreCoordinates'], 141),
    ('research/finite_kink_ports_peer_review/evidence/verification.json',
     'research/finite_kink_ports_peer_review/evidence/AxiomAudit.lean',
     'research/finite_kink_ports', ['FiniteKinkPorts', 'FiniteKinkQuotient',
                                  'FiniteKinkRepresentatives'], 67),
    ('research/cyclic_free_product_peer_review/verification.json',
     'research/cyclic_free_product_peer_review/AxiomAudit.lean',
     'research/cyclic_free_product', ['CyclicFreeProduct'], 10),
]
sources, new_queries, review_records = [], [], []
for peername, auditname, folder, names, count in batches:
    peer = json.loads((r / peername).read_text())
    assert peer['pass'] and peer['all_public_queries'] == count
    assert set(peer['axioms']) <= {'propext', 'Classical.choice', 'Quot.sound'}
    expected = peer['sources']
    fs = [r / folder / (name + '.lean') for name in names]
    assert set(expected) == {str(f.relative_to(r)) for f in fs}
    assert all(sha(f) == expected[str(f.relative_to(r))] for f in fs)
    qs = re.findall(r'^#print axioms (\S+)$', (r / auditname).read_text(), re.M)
    assert len(qs) == count and len(set(qs)) == count
    new_queries += qs
    sources += fs
    review_records.append({'independent_review': peername, 'module_names': names,
                           'public_queries': count, 'frozen_source_sha256': expected})
assert len(sources) == 13 and len(new_queries) == 230
assert all(not (p / 'Poincare4D' / f.name).exists() for f in sources)
audit = g / 'AxiomAudit.lean'
a = audit.read_text()
previous_queries = re.findall(r'^#print axioms (\S+)$', a, re.M)
assert len(previous_queries) == 4056
assert len(set(previous_queries + new_queries)) == 4286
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
    'scope': 'Arbitrary finite actual separated ports and signed local-piece quotient with exact representative formulas and zero-kink disk-bundle homeomorphism; actual local port interchange and two disjoint closed boundary product tubes with open interiors and full-time core projection readings; explicit cyclic coproduct/free-group isomorphism. No preferred zero framing, loop/free-basis compatibility, ambient insertion or original theorem claimed',
    'local_module_count_before': 225, 'local_module_count_after': 238,
    'vendor_module_count': 41, 'new_public_queries': 230,
    'total_public_queries_requested': 4286, 'previous_225_proof_sources_unchanged': True,
    'previous_source_sha256': old, 'new_source_mapping': records,
    'independent_reviews': review_records, 'full_original_theorem_proved': False, 'submitted': False,
}
(g / 'finite-kink-and-tubes-integration.json').write_text(json.dumps(record, indent=2) + '\n')
print(json.dumps({k: v for k, v in record.items() if k not in ['previous_source_sha256', 'new_source_mapping', 'independent_reviews']}, indent=2))
