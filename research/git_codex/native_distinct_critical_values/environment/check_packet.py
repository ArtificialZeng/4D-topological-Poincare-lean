#!/usr/bin/env python3
"""Check the final manifest and actual metadata; this is not a Lean receipt."""
import datetime
import hashlib
import json
import pathlib

root = pathlib.Path(__file__).resolve().parent.parent
worktree = root.parents[2]
sha = lambda p: hashlib.sha256(p.read_bytes()).hexdigest()
manifest_path = root / 'ARTIFACTS.json'
m = json.loads(manifest_path.read_text())
assert m['scope'] == str(root) and m['commit_sha'] is None and m['no_git_used']
seen = set()
for entry in m['files']:
    p = worktree / entry['path']
    assert p.is_relative_to(root) and p not in seen and p.is_file(), p
    assert sha(p) == entry['sha256'], p
    seen.add(p)
excluded = {root / 'ARTIFACTS.json', root / 'build/PACKET_CHECK.json'}
actual = {p for p in root.rglob('*') if p.is_file() and 'objects' not in p.relative_to(root).parts and '__pycache__' not in p.parts and p not in excluded}
assert seen == actual, (seen - actual, actual - seen)
assert set(m['commit_paths']) == {str(p.relative_to(worktree)) for p in seen | excluded}
for obj in m['objects_not_requested_for_commit']:
    p = pathlib.Path(obj['path'])
    assert p.parent == root / 'objects' and sha(p) == obj['sha256'], p
    assert str(p.relative_to(worktree)) not in m['commit_paths']
provenance = json.loads((root / 'PROVENANCE.json').read_text())
handoff = json.loads((root / 'HANDOFF_FINAL.json').read_text())
for d in [provenance, handoff, m]:
    assert d['remaining_gap_for_frozen_targets'] is None and d['temporary_core_hypotheses'] == []
    assert d['status'] == m['status']
for entry in provenance['target_freezes'] + provenance['checkpoints'] + [provenance['report'], provenance['verification'], handoff['provenance']]:
    assert sha(pathlib.Path(entry['path'])) == entry['sha256'], entry
v = json.loads(pathlib.Path(provenance['verification']['path']).read_text())
assert v['status'] == 'PASS'
assert v['owned_module_count'] == len(list((root / 'source').glob('*.lean'))) == 9
assert v['owned_declaration_count'] == 150
for module, entry in v['current_successful_receipts'].items():
    p = pathlib.Path(entry['receipt'])
    assert sha(p) == entry['receipt_sha256'], p
    r = json.loads(p.read_text())
    assert r['exit_code'] == 0 and r['module'] == module
    assert sha(root / 'source' / (module + '.lean')) == r['source_sha256'] == entry['source_sha256']
    assert sha(pathlib.Path(r['source_snapshot'])) == r['source_snapshot_sha256']
    assert sha(pathlib.Path(r['log_path'])) == r['log_sha256']
    assert sha(pathlib.Path(r['olean_path'])) == r['olean_sha256']
for f in ['TARGET_FREEZE.json', 'FAMILY_TARGET_FREEZE.json']:
    d = json.loads((root / f).read_text())
    assert sha(pathlib.Path(d['target_receipt'])) == d['target_receipt_sha256']
for entry in provenance['failed_compiler_receipts']:
    p = pathlib.Path(entry['path'])
    assert sha(p) == entry['sha256']
    r = json.loads(p.read_text())
    assert r['exit_code'] != 0
    for key, h in [('source_snapshot', 'source_snapshot_sha256'), ('log_path', 'log_sha256')]:
        assert sha(pathlib.Path(r[key])) == r[h]
result = {
    'kind': 'final_scoped_manifest_and_metadata_verification_not_compiler_receipt',
    'checked_at': datetime.datetime.now(datetime.timezone.utc).isoformat(),
    'status': 'PASS', 'manifest': str(manifest_path), 'manifest_sha256': sha(manifest_path),
    'hashed_file_count': len(seen), 'commit_path_count': len(m['commit_paths']),
    'checker_sha256': sha(pathlib.Path(__file__)), 'owned_module_count': v['owned_module_count'],
    'owned_declaration_count': v['owned_declaration_count'],
    'preserved_failed_compiler_attempts': len(v['failure_receipts']),
    'compiler_attempts_checked_by_receipt_verifier': v['compiler_attempts_checked'],
    'remaining_gap_for_frozen_targets': None, 'temporary_core_hypotheses': [], 'commit_sha': None,
}
(root / 'build/PACKET_CHECK.json').write_text(json.dumps(result, indent=2) + '\n')
print(json.dumps(result, indent=2))
