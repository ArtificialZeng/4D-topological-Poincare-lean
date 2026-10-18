"""Promote the independently reviewed stronger radius selection after full mirror regression."""
from pathlib import Path
import hashlib, json, re

root = Path(__file__).resolve().parents[2]
gate = root / 'research/build435stable'
project = root / 'stable435/formal'
author = root / 'research/explicit_periodic_tube_margin_trial'
peer = root / 'research/explicit_periodic_tube_margin_peer_review'
sha = lambda p: hashlib.sha256(p.read_bytes()).hexdigest()
base = json.loads((gate / 'main-verification.json').read_text())
assert base['verification_passed'] and base['module_count'] == 486
assert base['axiom_check_count'] == 8182
assert all(sha(root / p) == h for p, h in base['sources'].items())
author_result = json.loads((author / 'evidence/verification.json').read_text())
peer_result = json.loads((peer / 'evidence/verification.json').read_text())
for d in [author_result, peer_result]:
    assert d['pass'] and d['all_public_queries'] == 41
    assert d['hashes_unchanged'] and d['freeze_matches']
    assert not d['forbidden_tokens'] and not d['unresolved_imports']
    assert set(d['axioms']) <= {'propext', 'Classical.choice', 'Quot.sound'}
assert author_result['sources'] == peer_result['sources']
proposed = author / 'ProposedExplicitPeriodicTube.lean'
assert sha(proposed) == peer_result['sources'][str(proposed.relative_to(root))]
consumers = json.loads((author / 'consumer-evidence/verification.json').read_text())
assert consumers['pass'] and consumers['baseline_module_count'] == 486
assert consumers['baseline_axiom_queries'] == 8182
assert consumers['all_aggregate_axiom_queries'] == 8198
assert consumers['new_api_queries'] == 16 and consumers['legacy_api_contracts'] == 25
assert consumers['legacy_api_types_byte_equal'] and consumers['hashes_unchanged']
assert consumers['canonical_sources_unchanged']
assert consumers['changed_mirror_modules'] == ['Poincare4D.ExplicitPeriodicTube']
assert not consumers['forbidden_tokens'] and not consumers['unresolved_imports']
assert set(consumers['axioms']) <= {'propext', 'Classical.choice', 'Quot.sound'}
consumer_base = json.loads((author / 'consumer-evidence/baseline-main-verification.json').read_text())
assert consumer_base['sources'] == base['sources']
target = project / 'Poincare4D/ExplicitPeriodicTube.lean'
assert sha(author / 'source-mirror/Poincare4D/ExplicitPeriodicTube.lean') == sha(proposed)
old_sources = {str(p.relative_to(project)): sha(p) for p in (project / 'Poincare4D').glob('*.lean')}
assert len(old_sources) == 486
old_hash = sha(target)
audit = gate / 'AxiomAudit.lean'
old_audit = audit.read_text()
queries = re.findall(r'^#print axioms (\S+)$', old_audit, re.M)
peer_queries = re.findall(r'^#print axioms (\S+)$', (peer / 'evidence/AxiomAudit.lean').read_text(), re.M)
assert len(queries) == len(set(queries)) == 8182
assert len(peer_queries) == len(set(peer_queries)) == 41
extra = [q for q in peer_queries if q not in queries]
assert len(extra) == 16
backup = gate / 'explicit-periodic-tube-before-margin.lean'
assert not backup.exists(), 'Do not rerun a completed migration.'
backup.write_bytes(target.read_bytes())
target.write_bytes(proposed.read_bytes())
audit.write_text(old_audit + '\n' + ''.join('#print axioms ' + q + '\n' for q in extra))
assert all(sha(project / p) == h for p, h in old_sources.items()
           if p != 'Poincare4D/ExplicitPeriodicTube.lean')
record = {
    'scope': 'The one public explicit tube radius is now selected with an actual open extension containing the entire closed normal disk. All 25 existing API names/types remain available; 16 additional declarations expose the same-family ambient open embedding and its pointwise whole-disk restriction. All affected consumer modules were rebuilt in a complete source mirror before promotion. No equality to the historical weaker radius choice is claimed.',
    'local_module_count_before': 486, 'local_module_count_after': 486,
    'vendor_module_count': 41, 'new_public_queries': 16,
    'total_public_queries_requested': 8198,
    'modified_canonical_source': str(target.relative_to(root)),
    'previous_source_sha256': old_hash, 'canonical_source_sha256': sha(target),
    'research_source': str(proposed.relative_to(root)), 'research_sha256': sha(proposed),
    'entire_replacement_byte_identical_to_reviewed_source': True,
    'other_485_local_proof_sources_unchanged': True,
    'legacy_api_contracts': 25, 'legacy_api_types_byte_equal': True,
    'fresh_affected_modules_including_aggregate': consumers['fresh_affected_modules_including_aggregate'],
    'author_verification': str((author / 'evidence/verification.json').relative_to(root)),
    'independent_review': str((peer / 'evidence/verification.json').relative_to(root)),
    'consumer_verification': str((author / 'consumer-evidence/verification.json').relative_to(root)),
    'previous_local_source_hashes': old_sources,
    'full_original_theorem_proved': False, 'submitted': False,
}
(gate / 'explicit-periodic-tube-margin-integration.json').write_text(json.dumps(record, indent=2) + '\n')
print(json.dumps({k: v for k, v in record.items() if k != 'previous_local_source_hashes'}, indent=2))
