"""Integrate independently reviewed whole off-cut boundary homeomorphism and exhaustive boundary coverage."""
from pathlib import Path
import hashlib, json, re
r = Path(__file__).resolve().parents[2]
p = r / 'stable435/formal'
g = r / 'research/build435stable'
sha = lambda f: hashlib.sha256(f.read_bytes()).hexdigest()
base = json.loads((g / 'main-verification.json').read_text())
assert base['verification_passed'] and base['module_count'] == 488
assert all(sha(r / f) == h for f, h in base['sources'].items())
old = {str(f.relative_to(p)): sha(f) for f in (p / 'Poincare4D').glob('*.lean')}
assert len(old) == 488
# peer directory, author directory, author evidence directory, names, public count
batches = [('cut_fold_boundary_homeomorph_peer_review', 'cut_fold_boundary_homeomorph', 'evidence', ['CutFoldAway', 'HalfRoofBoundary', 'FoldBoundaryRecognition', 'FoldBoundaryHomeomorph'], 48), ('dumbbell_boundary_cover_peer_review', 'dumbbell_boundary_cover', 'evidence', ['DumbbellBoundaryCover'], 4)]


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
assert len(sources) == 5 and len(new_queries) == 52
assert all(not (p / 'Poincare4D' / f.name).exists() for f in sources)
audit = g / 'AxiomAudit.lean'
a = audit.read_text()
previous_queries = re.findall(r'^#print axioms (\S+)$', a, re.M)
assert len(previous_queries) == 8230
assert len(set(previous_queries + new_queries)) == 8282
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
    'scope': 'The same whole fold restricts to a homeomorphism from the actual S3 minus both entire feet to the literal original physical boundary minus the cut. Boundary recognition is proved on all actual quotient representatives. Every point of the entire dumbbell frontier is covered by original foot-away, attaching-circle, or strict-interior-time lateral tube parameters. No desired geometry premises. Lateral chart transport, global bicollar, framing and original four-dimensional endpoint remain incomplete',
    'local_module_count_before': 488, 'local_module_count_after': 488 + len(sources),
    'vendor_module_count': 41, 'new_public_queries': len(new_queries),
    'total_public_queries_requested': len(previous_queries) + len(new_queries),
    'previous_488_proof_sources_unchanged': True, 'previous_source_sha256': old,
    'new_source_mapping': records, 'independent_reviews': review_records,
    'full_original_theorem_proved': False, 'submitted': False,
}
(g / 'fold-boundary-and-cover-integration.json').write_text(json.dumps(record, indent=2) + '\n')
print(json.dumps({k: v for k, v in record.items() if k not in ['previous_source_sha256', 'new_source_mapping', 'independent_reviews']}, indent=2))
