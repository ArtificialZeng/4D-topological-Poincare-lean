"""Integrate independently checked branching stages and relative span parent transports."""
from pathlib import Path
import hashlib, json, re

r = Path(__file__).resolve().parents[2]
p = r / 'stable435/formal'
g = r / 'research/build435stable'
sha = lambda f: hashlib.sha256(f.read_bytes()).hexdigest()
base = json.loads((g / 'main-verification.json').read_text())
assert base['verification_passed'] and base['module_count'] == 308
assert all(sha(r / f) == h for f, h in base['sources'].items())
old = {str(f.relative_to(p)): sha(f) for f in (p / 'Poincare4D').glob('*.lean')}
assert len(old) == 308
batches = [
 ('research/parent_sdr_attachment_peer_review/evidence/verification.json',
  'research/parent_sdr_attachment_peer_review/evidence/AxiomAudit.lean',
  'research/parent_sdr_attachment', ['ParentSDRAttachment'], 25),
 ('research/finite_branching_plumbing_tower_peer_review/evidence/verification.json',
  'research/finite_branching_plumbing_tower_peer_review/evidence/AxiomAudit.lean',
  'research/finite_branching_plumbing_tower', ['BranchingData', 'BranchingTower'], 47),
 ('research/span_parent_homeomorph_peer_review/evidence/verification.json',
  'research/span_parent_homeomorph_peer_review/evidence/AxiomAudit.lean',
  'research/span_parent_homeomorph', ['SpanParentHomeomorph'], 7),
 ('research/homotopic_parent_attachment_peer_review/evidence/verification.json',
  'research/homotopic_parent_attachment_peer_review/evidence/AxiomAudit.lean',
  'research/homotopic_parent_attachment', ['JointRetracing', 'ParametricAdjunction', 'HomotopicParentAttachment'], 80),
 ('research/finite_parent_replacement_peer_review/evidence/verification.json',
  'research/finite_parent_replacement_peer_review/evidence/AxiomAudit.lean',
  'research/finite_parent_replacement', ['ParentSDRReplacement', 'FiniteKinkParentReplacement'], 21),
 ('research/finite_branching_stage_atlas_peer_review/evidence/verification.json',
  'research/finite_branching_stage_atlas_peer_review/evidence/AxiomAudit.lean',
  'research/finite_branching_plumbing_tower', ['FrontierOpen', 'BranchingModel', 'BranchingBoundary', 'BranchingAtlas'], 60),
]

sources, new_queries, review_records = [], [], []
for peername, auditname, folder, names, count in batches:
    peer = json.loads((r / peername).read_text())
    assert peer['pass'] and peer['all_public_queries'] == count
    assert peer['hashes_unchanged'] and peer['freeze_matches']
    assert not peer['unresolved_imports'] and not peer['forbidden_tokens']
    assert set(peer['axioms']) <= {'propext', 'Classical.choice', 'Quot.sound'}
    author_evidence = 'evidence_stage_atlas/verification.json' if 'BranchingAtlas' in names else 'evidence/verification.json'
    author = json.loads((r / folder / author_evidence).read_text())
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
assert len(sources) == 13 and len(new_queries) == 240
assert all(not (p / 'Poincare4D' / f.name).exists() for f in sources)
audit = g / 'AxiomAudit.lean'
a = audit.read_text()
previous_queries = re.findall(r'^#print axioms (\S+)$', a, re.M)
assert len(previous_queries) == 5373
assert len(set(previous_queries + new_queries)) == 5613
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
    'scope': 'Actual recursive finite-level branching quotients, compact/T2/closed embeddings, next trace avoidance, genuine empty-successor homeomorphism, full frontier-away open embeddings and compatible H4 atlas with literal boundary for every finite stage; actual relative homotopic-attaching Span equivalence, seam-fixed parent SDR descent and parent homeomorphism transport, consumed in the two concrete finite-kink SDRs to produce the genuine ordinary finite-child Next pinched-parent homotopy model. No preferred framing, infinite Casson standardness, final recognition or original Poincare endpoint claimed',
    'local_module_count_before': 308, 'local_module_count_after': 321,
    'vendor_module_count': 41, 'new_public_queries': 240,
    'total_public_queries_requested': 5613, 'previous_308_proof_sources_unchanged': True,
    'previous_source_sha256': old, 'new_source_mapping': records,
    'independent_reviews': review_records, 'full_original_theorem_proved': False, 'submitted': False,
}
(g / 'branching-stages-and-parent-transports-integration.json').write_text(json.dumps(record, indent=2) + '\n')
print(json.dumps({k: v for k, v in record.items() if k not in ['previous_source_sha256', 'new_source_mapping', 'independent_reviews']}, indent=2))
