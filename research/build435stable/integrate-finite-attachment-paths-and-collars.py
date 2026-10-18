"""Integrate independently checked actual finite off-trace regions, paths and relative child collars."""
from pathlib import Path
import hashlib, json, re

r = Path(__file__).resolve().parents[2]
p = r / 'stable435/formal'
g = r / 'research/build435stable'
sha = lambda f: hashlib.sha256(f.read_bytes()).hexdigest()
base = json.loads((g / 'main-verification.json').read_text())
assert base['verification_passed'] and base['module_count'] == 296
assert all(sha(r / f) == h for f, h in base['sources'].items())
old = {str(f.relative_to(p)): sha(f) for f in (p / 'Poincare4D').glob('*.lean')}
assert len(old) == 296
batches = [
 ('research/finite_attachment_off_trace_peer_review/evidence/verification.json',
  'research/finite_attachment_off_trace_peer_review/evidence/AxiomAudit.lean',
  'research/finite_attachment_off_trace', ['FiniteAttachmentOffTrace'], 22),
 ('research/finite_kink_attachment_paths_peer_review/evidence/verification.json',
  'research/finite_kink_attachment_paths_peer_review/evidence/AxiomAudit.lean',
  'research/finite_kink_attachment_paths', ['FiniteKinkAttachmentPaths'], 6),
 ('research/finite_child_collar_absorption_peer_review/evidence/verification.json',
  'research/finite_child_collar_absorption_peer_review/evidence/AxiomAudit.lean',
  'research/finite_child_collar_absorption',
  ['FiniteChildOuterCollar', 'FiniteChildCollarAbsorption', 'FiniteChildrenCollarAbsorption', 'FiniteChildrenCylinderComparison'], 47),
]

sources, new_queries, review_records = [], [], []
for peername, auditname, folder, names, count in batches:
    peer = json.loads((r / peername).read_text())
    assert peer['pass'] and peer['all_public_queries'] == count
    assert peer['hashes_unchanged'] and peer['freeze_matches']
    assert not peer['unresolved_imports'] and not peer['forbidden_tokens']
    assert set(peer['axioms']) <= {'propext', 'Classical.choice', 'Quot.sound'}
    author = json.loads((r / folder / 'evidence/verification.json').read_text())
    assert author['pass'] and author['all_public_queries'] == count
    assert author['sources'] == peer['sources']
    assert author['hashes_unchanged'] and author['freeze_matches']
    assert not author['unresolved_imports'] and not author['forbidden_tokens']
    assert set(author['axioms']) <= {'propext', 'Classical.choice', 'Quot.sound'}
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
assert len(sources) == 6 and len(new_queries) == 75
assert all(not (p / 'Poincare4D' / f.name).exists() for f in sources)
audit = g / 'AxiomAudit.lean'
a = audit.read_text()
previous_queries = re.findall(r'^#print axioms (\S+)$', a, re.M)
assert len(previous_queries) == 5154
assert len(set(previous_queries + new_queries)) == 5229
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
    'scope': 'Actual finite-family off-trace open embeddings and exhaustive quotient point cases; actual block and family-attachment path connectivity; actual finite-child and whole-Sigma outer collars and marked mapping-cylinder absorption/comparison. No complete attachment atlas, preferred framing, new fundamental-group calculation, Casson standardness or original theorem claimed',
    'local_module_count_before': 296, 'local_module_count_after': 302,
    'vendor_module_count': 41, 'new_public_queries': 75,
    'total_public_queries_requested': 5229, 'previous_296_proof_sources_unchanged': True,
    'previous_source_sha256': old, 'new_source_mapping': records,
    'independent_reviews': review_records, 'full_original_theorem_proved': False, 'submitted': False,
}
(g / 'finite-attachment-paths-and-collars-integration.json').write_text(json.dumps(record, indent=2) + '\n')
print(json.dumps({k: v for k, v in record.items() if k not in ['previous_source_sha256', 'new_source_mapping', 'independent_reviews']}, indent=2))
