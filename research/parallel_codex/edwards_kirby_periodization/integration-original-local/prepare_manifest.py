"""Read-only canonical preparation; every output stays beside this script."""
from common import *
old, native, census = old_accepted()
save('old737-canonical-source-hashes.json', old)
save('old737-native-object-hashes.json', native)
save('old17174-name-owners.json', census)
records = []
for name in NAMES:
    text, changes, imports = rewritten(name)
    dest = FORMAL / Path(*MAP[name].split('.')).with_suffix('.lean')
    assert not dest.exists(), ('New destination already exists', dest)
    records.append({'original_module': name, 'source': str(SOURCES[name].relative_to(ROOT)),
                    'source_sha256': sha(SOURCES[name]), 'module': MAP[name],
                    'destination': str(dest.relative_to(ROOT)),
                    'rewritten_sha256': hashlib.sha256(text.encode()).hexdigest(),
                    'import_changes': changes, 'imports_after': imports,
                    'only_import_lines_changed': True, 'peer_review': peer_record(name)})
base_files = ['root-acceptance.json', 'verification.json', 'promotion.json', 'default-native-census.json',
              'old732-canonical-source-hashes.json', 'old-native-object-hashes.json', 'default-native-new-object-hashes.json']
manifest = {'status': 'PREPARATION_ONLY', 'created_utc': utc(), 'intended_integration_directory': str(INTENDED),
            'canonical_writes_performed': False, 'actual_filesystem_source_count': len(old),
            'accepted_name_owner_count': len(census), 'added_source_count': len(records),
            'projected_source_count_not_yet_promoted': len(old) + len(records),
            'root_module': MAP['OriginalLocalExtension'], 'sources': records,
            'baseline_evidence': [{'path': str((PREV / n).relative_to(ROOT)), 'sha256': sha(PREV / n)} for n in base_files],
            'umbrella_source': 'stable435/formal/Poincare4D.lean',
            'umbrella_before_sha256': sha(FORMAL / 'Poincare4D.lean'),
            'planned_umbrella_imports': ['import ' + MAP['OriginalLocalExtension']],
            'integrator_authored': [], 'original_bundle_preparer_authored': ['ParametricRadialCompactification'],
            'integrator_peer_review_claim': False,
            'known_warning': {'module': MAP['ParametricRadialCompactification'], 'line': 215,
                              'text': 'Set.mem_setOf_eq deprecated; use Set.mem_ofPred_eq', 'count': 1}}
root_receipt_path = W / 'original-local-root-acceptance.json'
manifest['baseline_evidence'].append({'path': str(root_receipt_path.relative_to(ROOT)), 'sha256': sha(root_receipt_path)})
save('manifest-preparation.json', manifest)
save('peer-gates.json', {n: r['peer_review'] for n, r in zip(NAMES, records)})
progress('manifest_prepared', status='preparing', canonical_writes_performed=False,
         peer_gate_status={n: r['peer_review']['status'] for n, r in zip(NAMES, records)},
         preparation_directory=str(EV), execution_blocker=None)
print('Prepared five import-only source records; actual baseline', len(old), len(census))
print('Peer gates:', {n: r['peer_review']['status'] for n, r in zip(NAMES, records)})
