"""Independent exact accepted source/cache/root-receipt verification."""
from pathlib import Path
import hashlib
import json

EV = Path(__file__).resolve().parent
ROOT = EV.parent.parents[2]
sha = lambda path: hashlib.sha256(Path(path).read_bytes()).hexdigest()
load = lambda path: json.loads(Path(path).read_text())
rel = lambda path: str(Path(path).relative_to(ROOT))
PEERS = []


def verify_inputs(base):
    frozen = load(EV / 'SOURCE_FREEZE.json')
    controls = {Path(__file__).resolve()}
    for filename, expected in frozen['author_control_hashes'].items():
        path = ROOT / filename
        assert sha(path) == expected, ('Changed frozen author input', filename)
        controls.add(path)
    for item in frozen['accepted_peers']:
        peer = ROOT / item['peer']
        receipt_path = ROOT / item['receipt']
        assert sha(receipt_path) == item['receipt_sha256']
        receipt = load(receipt_path)
        assert receipt.get('status') in ['ROOT_ACCEPTED', 'ROOT_ACCEPTED_BOUNDED_SCOPE'] or receipt.get('pass') is True
        assert receipt[item['receipt_hash_field']] == item['verification_sha256']
        assert sha(peer / 'verification.json') == item['verification_sha256']
        verification = load(peer / 'verification.json')
        assert verification['pass']
        assert verification.get('independent_mathematical_review',
            verification.get('independent_target_mathematical_review')) is True
        freeze_path = peer / item['freeze_file']
        assert sha(freeze_path) == item['freeze_sha256']
        freeze = load(freeze_path)
        assert freeze['pass']
        artifacts = freeze.get('artifacts', freeze.get('files'))
        assert artifacts
        verification_record = freeze.get('verification_sha256')
        if verification_record is None:
            verification_record = artifacts[rel(peer / 'verification.json')]
            if isinstance(verification_record, dict):
                verification_record = verification_record['sha256']
        assert verification_record == item['verification_sha256']
        for name, record in artifacts.items():
            path = (ROOT / name) if name.startswith('research/') else (peer / name)
            expected = record['sha256'] if isinstance(record, dict) else record
            assert sha(path) == expected, ('Changed accepted peer artifact', path)
            controls.add(path)
        source_freeze_path = (peer / item['source_freeze_file']).resolve()
        if 'source_freeze_sha256' in receipt:
            assert sha(source_freeze_path) == receipt['source_freeze_sha256']
        controls.update([receipt_path, freeze_path, peer / 'verification.json', source_freeze_path])
        PEERS.append(dict(peer=peer, loader=load(peer / 'actual-loader.json'), hashes=load(peer / 'hashes-before.json'), sources=load(source_freeze_path)['sources'], verification_sha256=item['verification_sha256']))
    assert len(PEERS) == 6
    assert {peer['peer'] / 'objects' for peer in PEERS} == {path for path in base if path.is_relative_to(ROOT / 'research')}
    return controls


def verify_dependencies(old, resolved):
    records = {}
    for name, selected in old.items():
        path = resolved[name]
        source_hash = sha(path)
        matches = []
        for peer in PEERS:
            expected = peer['loader'].get(name)
            if expected and expected['resolved_path'] == selected['resolved_path'] and expected['sha256'] == selected['sha256']:
                expected_source_hash = peer['hashes'].get(rel(path), peer['hashes'].get(str(path)))
                assert expected_source_hash == source_hash, ('Changed accepted source', name, peer['peer'])
                matches.append(peer)
        assert matches, ('No accepted exact source/object evidence', name)
        if path.is_relative_to(ROOT / 'research'):
            physical_peer = Path(selected['resolved_path']).parent.parent
            direct = next(peer for peer in matches if peer['peer'] == physical_peer)
            source = direct['sources'][name]
            assert source['source'] == rel(path) and source['sha256'] == source_hash
            assert sha(Path(selected['resolved_path'])) == selected['sha256']
            records[name] = dict(source=rel(path), source_sha256=source_hash, object=selected['resolved_path'], object_sha256=selected['sha256'], accepted_peer=rel(physical_peer), accepted_verification_sha256=direct['verification_sha256'])
    assert len(records) == 23
    (EV / 'PREREQUISITE_PROVENANCE.json').write_text(json.dumps({'pass': True, 'count': len(records), 'all_old_native_and_research_objects_match_accepted_source_object_evidence': True, 'old_object_count': len(old), 'research': records}, indent=2) + '\n')
