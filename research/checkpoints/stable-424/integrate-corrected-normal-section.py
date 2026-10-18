"""Integrate audited actual corrected normal section, four-point signed count and exact boundary twist."""
from pathlib import Path
import hashlib, json, re
r = Path(__file__).resolve().parents[2]
p = r / 'stable435/formal'
g = r / 'research/build435stable'
sha = lambda f: hashlib.sha256(f.read_bytes()).hexdigest()
base = json.loads((g / 'main-verification.json').read_text())
assert base['verification_passed'] and base['module_count'] == 358
assert all(sha(r / f) == h for f, h in base['sources'].items())
old = {str(f.relative_to(p)): sha(f) for f in (p / 'Poincare4D').glob('*.lean')}
assert len(old) == 358
# peer directory, author directory, author evidence directory, names, public count
batches = [('variable_plumbing_push_off_peer_review', 'variable_plumbing_push_off', 'evidence', ['VariablePlumbingPushOff'], 12), ('normal_section_construction_peer_review', 'normal_section_construction', 'evidence', ['NormalSectionConstruction'], 43), ('normal_section_zeros_peer_review', 'normal_section_zeros', 'evidence', ['ZeroPositions', 'SectionZeros'], 29), ('normal_section_local_indices_peer_review', 'normal_section_local_indices', 'evidence', ['NormalPolynomialDerivative', 'NormalGraphCoreFrame'], 31), ('plumbing_orientation_transitions_peer_review', 'plumbing_orientation_transitions', 'evidence', ['PlumbingOrientationTransitions'], 19), ('corrected_plumbing_push_off_peer_review', 'corrected_plumbing_push_off', 'evidence', ['CorrectedPlumbingPushOff'], 13), ('plumbing_frame_transport_peer_review', 'plumbing_frame_transport', 'evidence', ['PlumbingFrameTransport'], 7), ('corrected_boundary_twist_peer_review', 'corrected_boundary_twist', 'evidence', ['CorrectedBoundaryTwist'], 29), ('corrected_push_off_germs_peer_review', 'corrected_push_off_germs', 'evidence', ['ActualNormalFieldDerivative', 'CorrectedOutsideGerms', 'CorrectedCrossingGerms'], 37), ('corrected_signed_count_peer_review', 'corrected_signed_count', 'evidence', ['CorrectedSignedCount'], 19)]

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
assert len(sources) == 14 and len(new_queries) == 239
assert all(not (p / 'Poincare4D' / f.name).exists() for f in sources)
audit = g / 'AxiomAudit.lean'
a = audit.read_text()
previous_queries = re.findall(r'^#print axioms (\S+)$', a, re.M)
assert len(previous_queries) == 6182
assert len(set(previous_queries + new_queries)) == 6421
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
    'scope': 'Actual bounded cutoff normal section; exact two zero germs; corrected quotient-map intersection exactly four distinct points; genuine open source/ambient chart expressions and actual nondegenerate derivatives; full physical atlas positive transitions and local derivative-frame transport; entire actual outer marking equals integer twist; actual finite pointwise determinant-sign sum is zero and its change from the raw two-point count equals the actual boundary normal winding for this concrete perturbation. General relative intersection invariance, preferred child/parent framing, ambient realization, Casson standardness and original Poincare endpoint remain unproved',
    'local_module_count_before': 358, 'local_module_count_after': 358 + len(sources),
    'vendor_module_count': 41, 'new_public_queries': len(new_queries),
    'total_public_queries_requested': len(previous_queries) + len(new_queries),
    'previous_358_proof_sources_unchanged': True, 'previous_source_sha256': old,
    'new_source_mapping': records, 'independent_reviews': review_records,
    'full_original_theorem_proved': False, 'submitted': False,
}
(g / 'corrected-normal-section-integration.json').write_text(json.dumps(record, indent=2) + '\n')
print(json.dumps({k: v for k, v in record.items() if k not in ['previous_source_sha256', 'new_source_mapping', 'independent_reviews']}, indent=2))
