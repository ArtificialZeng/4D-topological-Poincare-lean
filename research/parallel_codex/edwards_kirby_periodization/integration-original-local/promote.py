"""Execute ONLY inside the explicitly assigned integration directory after exact peer PASS."""
from common import *
assert EV.resolve() == INTENDED.resolve(), 'Copy preparation bundle to the explicitly assigned integration directory before execution'
assert not (EV / 'promotion.json').exists(), 'Promotion already recorded; do not repeat'
old, native, census = old_accepted()
plan = load(EV / 'manifest-preparation.json')
assert plan['actual_filesystem_source_count'] == len(old)
assert sha(FORMAL / 'Poincare4D.lean') == plan['umbrella_before_sha256']
assert all(sha(ROOT / d['path']) == d['sha256'] for d in plan['baseline_evidence'])
records = []
staged = []
inputs = {str(ROOT / d['path']): d['sha256'] for d in plan['baseline_evidence']}
for name, previous in zip(NAMES, plan['sources']):
    review = peer_record(name)
    assert review['status'] == 'PASS', (name, 'All named independent gates required')
    assert previous['peer_review']['status'] == 'PASS', 'Refresh preparation manifest after all PASS records exist'
    assert review['sha256'] == previous['peer_review']['sha256'], (name, 'Peer receipt changed after preparation')
    text, changes, imports = rewritten(name)
    assert hashlib.sha256(text.encode()).hexdigest() == previous['rewritten_sha256']
    assert changes == previous['import_changes'] and imports == previous['imports_after']
    dest = ROOT / previous['destination']
    assert not dest.exists()
    staged.append((dest, text))
    records.append({**previous, 'peer_review': review})
    inputs[str(SOURCES[name])] = EXPECTED[name]
    inputs[str(ROOT / review['path'])] = review['sha256']
assert len(records) == 5 and all(r['peer_review']['status'] == 'PASS' for r in records)
u = FORMAL / 'Poincare4D.lean'
body = u.read_bytes()
additions = plan['planned_umbrella_imports']
assert additions == ['import ' + MAP['OriginalLocalExtension']]
assert all(line not in body.decode().splitlines() for line in additions)
save('old737-canonical-source-hashes.json', old)
save('old737-native-object-hashes.json', native)
save('old17174-name-owners.json', census)
save('research-input-hashes.json', inputs)
(EV / 'umbrella-before.lean').write_bytes(body)
# All mathematical/source/evidence gates above precede the first canonical write.
for dest, text in staged:
    assert dest.parent.is_dir(), 'The accepted EdwardsKirby namespace directory must already exist'
    dest.write_text(text)
u.write_bytes(body + (b'' if body.endswith(b'\n') else b'\n') + ('\n'.join(additions) + '\n').encode())
actual = source_inventory()
expected = {**old, **{r['destination']: r['rewritten_sha256'] for r in records}}
assert actual == expected
assert len(actual) == len(old) + len(records)
save('manifest.json', {**plan, 'status': 'IMPORT_ONLY_CANONICAL_PROMOTION_PERFORMED', 'canonical_writes_performed': True,
                       'actual_canonical_source_count': len(actual), 'sources': records})
save('promotion.json', {'recorded_utc': utc(), 'old_canonical_source_count': len(old), 'actual_canonical_source_count': len(actual),
                       'old_name_owner_count': len(census), 'sources': records, 'root_module': MAP['OriginalLocalExtension'],
                       'umbrella_added_imports': additions, 'umbrella_sha256': sha(u), 'proof_bodies_preserved': True,
                       'integrator_authored': [], 'original_bundle_preparer_authored': ['ParametricRadialCompactification'], 'integrator_is_peer_reviewer': False})
progress('import_only_canonical_promotion_performed', status='verifying', canonical_writes_performed=True,
         integration_directory=str(EV), canonical_source_count=len(actual))
print('Promoted exact import-only five-source chain; actual canonical source inventory', len(actual))
