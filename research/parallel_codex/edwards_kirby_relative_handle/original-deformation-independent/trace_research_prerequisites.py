"""Read-only direct receipt/source/object trace for every reused research module."""
from pathlib import Path
import collections
import hashlib
import json

HERE = Path(__file__).resolve().parent
WORK = HERE.parent
ROOT = WORK.parents[2]
EK = ROOT / 'research/parallel_codex/edwards_kirby_periodization'
sha = lambda path: hashlib.sha256(path.read_bytes()).hexdigest()
load = lambda path: json.loads(path.read_text())
rel = lambda path: str(path.relative_to(ROOT))
specs = [
    (WORK / 'handle-lift-independent', 'SOURCE_FREEZE.json', WORK / 'handle-lift-root-acceptance.json', 'verification_sha256', '9450b2b82f5e86f5969255615082e902dfaae559b5947fa63ca591bded03d217'),
    (EK / 'slab-family-independent', 'SOURCE_FREEZE.json', EK / 'slab-family-root-acceptance.json', 'peer_sha256', '7455a0e5cb3d3244ac07f160ccd543a419474bea5a2872f4d336026ec2b9ae7e'),
    (WORK / 'relative-cylinder-independent', 'SOURCE_FREEZE.json', WORK / 'relative-cylinder-root-acceptance.json', 'peer_sha256', '440702a681328256c7516d90501b2bd6192029a7745cbbb5836d52472781a7af'),
    (WORK / 'independent', 'SOURCE_FREEZE.json', WORK / 'root-acceptance.json', 'independent_verification_sha256', '6ad961e93d94900b5edede4351d6ccb16d3dc25017237cb08b497da7f23e98e6'),
    (EK / 'original-local-independent', 'REVIEW_SOURCE_FREEZE.json', EK / 'original-local-root-acceptance.json', 'independent_verification_sha256', '65f19f86bb9a3de572b8c0dce341663cff46f1de732a207aae794633ae99e858'),
]
tracked = {Path(__file__).resolve(), HERE / 'accepted-research-provenance.json'}
for peer, freeze_name, receipt, _, _ in specs:
    tracked.update([peer / freeze_name, receipt, peer / 'verification.json', peer / 'actual-loader.json'])
before = {rel(path): sha(path) for path in sorted(tracked)}
peers = {}
for peer, freeze_name, receipt, field, expected in specs:
    assert sha(peer / 'verification.json') == expected
    assert load(peer / 'verification.json')['pass']
    record = load(receipt)
    assert record.get('status') in ['ROOT_ACCEPTED', 'ROOT_ACCEPTED_BOUNDED_SCOPE'] or record.get('pass') is True
    assert record[field] == expected
    peers[peer] = dict(sources=load(peer / freeze_name)['sources'], objects=load(peer / 'actual-loader.json'), source_freeze=rel(peer / freeze_name), verification=rel(peer / 'verification.json'), verification_sha256=expected, root_receipt=rel(receipt), root_receipt_sha256=sha(receipt))
records = {}
research = load(HERE / 'accepted-research-provenance.json')
for name, item in research.items():
    peer = Path(item['resolved_path']).parent.parent
    assert peer in peers, ('Unexpected object provenance', name, peer)
    record = peers[peer]
    source = record['sources'][name]
    assert source['source'] == item['source'] and source['sha256'] == item['source_sha256']
    obj = record['objects'][name]
    assert obj['resolved_path'] == item['resolved_path'] and obj['sha256'] == item['sha256']
    assert sha(ROOT / item['source']) == item['source_sha256'] and sha(Path(item['resolved_path'])) == item['sha256']
    records[name] = dict(peer=rel(peer), source=item['source'], source_sha256=item['source_sha256'], object=item['resolved_path'], object_sha256=item['sha256'], source_freeze=record['source_freeze'], verification=record['verification'], verification_sha256=record['verification_sha256'], root_receipt=record['root_receipt'], root_receipt_sha256=record['root_receipt_sha256'])
assert len(records) == 26
after = {rel(path): sha(path) for path in sorted(tracked)}
assert before == after
result = dict(pass_=True, scope='Direct accepted peer source manifests, actual object loaders and root receipts matched for every reused research module; no prerequisite rebuilt', module_count=len(records), physical_peer_counts=dict(collections.Counter(item['peer'] for item in records.values())), control_hashes_before=before, control_hashes_after=after, control_hashes_unchanged=True, records=records)
result['pass'] = result.pop('pass_')
(HERE / 'REUSED_RESEARCH_PROVENANCE.json').write_text(json.dumps(result, indent=2) + '\n')
print('Direct source/object/root receipt provenance PASS for all', len(records), 'reused research modules across', len(specs), 'accepted object peers')
