"""Integrate general native winding/degree/count bridges and actual finite normal push-off."""
from pathlib import Path
import hashlib, json, re
r = Path(__file__).resolve().parents[2]
p = r / 'stable435/formal'
g = r / 'research/build435stable'
sha = lambda f: hashlib.sha256(f.read_bytes()).hexdigest()
base = json.loads((g / 'main-verification.json').read_text())
assert base['verification_passed'] and base['module_count'] == 384
assert all(sha(r / f) == h for f, h in base['sources'].items())
old = {str(f.relative_to(p)): sha(f) for f in (p / 'Poincare4D').glob('*.lean')}
assert len(old) == 384
# peer directory, author directory, author evidence directory, names, public count
batches = [('ball_boundary_degree_peer_review', 'ball_boundary_degree', 'evidence', ['BallBoundaryDegree'], 11), ('complex_boundary_degree_peer_review', 'complex_boundary_degree', 'evidence', ['ComplexBoundaryDegree'], 14), ('native_winding_transport_peer_review', 'native_winding_transport', 'evidence', ['NativeWindingTransport'], 15), ('circle_homology_winding_peer_review', 'circle_homology_winding', 'evidence', ['HurewiczOneCompat', 'HurewiczNaturality', 'CircleReducedComparison', 'CirclePiOneAction', 'CircleHomologyAction'], 38), ('circle_degree_winding_peer_review', 'circle_degree_winding', 'evidence', ['CircleDegreeWinding', 'BoundaryWindingFormula'], 11), ('finite_normal_push_off_peer_review', 'finite_normal_push_off', 'evidence', ['FiniteNormalPushOff', 'FinitePushOffFibers', 'FiniteVariablePushOff', 'GeneralFiniteNormalSection'], 63), ('finite_normal_germs_peer_review', 'finite_normal_germs', 'evidence', ['FiniteNormalCharts', 'FiniteZeroGerms'], 51), ('free_normal_loop_classification_peer_review', 'free_normal_loop_classification', 'evidence', ['FreeNormalLoopClassification'], 9)]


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
assert len(sources) == 17 and len(new_queries) == 212
assert all(not (p / 'Poincare4D' / f.name).exists() for f in sources)
audit = g / 'AxiomAudit.lean'
a = audit.read_text()
previous_queries = re.findall(r'^#print axioms (\S+)$', a, re.M)
assert len(previous_queries) == 6549
assert len(set(previous_queries + new_queries)) == 6761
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
    'scope': 'General relative ball degree equals the degree of the actual normalized boundary sphere map; the actual complex normal index equals native boundary winding via genuine Hurewicz and coefficient/reduced-homology naturality, with arbitrary target basepoint removed by an explicit translation homotopy and native lift invariance. In the single-kink bounded whole-hole-constant normal-graph class, actual geometric signed count is the literal boundary normal winding plus the two crossing signs, and zero count is equivalent to the corrected winding. Separately, arbitrary finite signed kink models have actual jointly continuous normal push-off, whole outer-circle values, exact complete intersections and ncard zero-count+2*n, including n=0. Finite-kink actual open coordinate germs and per-chart derivative determinants are proved. Equal free normal winding produces actual peripheral homotopies without a common basepoint. Finite global orientation consistency/signed count and preferred framing, ambient realization, relative Casson standardness and the original endpoint remain separate unfinished obligations.',
    'local_module_count_before': 384, 'local_module_count_after': 384 + len(sources),
    'vendor_module_count': 41, 'new_public_queries': len(new_queries),
    'total_public_queries_requested': len(previous_queries) + len(new_queries),
    'previous_384_proof_sources_unchanged': True, 'previous_source_sha256': old,
    'new_source_mapping': records, 'independent_reviews': review_records,
    'full_original_theorem_proved': False, 'submitted': False,
}
(g / 'degree-winding-finite-push-off-integration.json').write_text(json.dumps(record, indent=2) + '\n')
print(json.dumps({k: v for k, v in record.items() if k not in ['previous_source_sha256', 'new_source_mapping', 'independent_reviews']}, indent=2))
