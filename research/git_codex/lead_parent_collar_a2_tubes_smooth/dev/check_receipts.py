"""Throw on any changed input, official source, object, snapshot or log."""
from pathlib import Path
import hashlib,json
root=Path(__file__).resolve().parent.parent
sha=lambda p:hashlib.sha256(Path(p).read_bytes()).hexdigest()
for r in json.loads((root/'INPUT_BINDINGS.json').read_text()):
    assert sha(r['path'])==r['sha256'], 'changed input '+r['path']
modules=['PCTSOffTubesComponent','PCTSOffTubesChosen','PCTSOffTubesReduction','PCTSSmooth','PCTSMain']
for m in modules:
    receipts=sorted((root/'build').glob(m+'-*.json'))
    assert len(receipts)==1, (m,'expected exactly one official receipt',len(receipts))
    r=json.loads(receipts[0].read_text())
    assert r['exit_code']==0 and r['watchdog_kill'] is None, m
    assert sha(root/'source'/(m+'.lean'))==r['source_sha256']==r['source_sha256_after']==r['source_snapshot_sha256'],m
    assert sha(r['source_snapshot'])==r['source_snapshot_sha256'],m
    assert sha(r['olean_path'])==r['olean_sha256'],m
    assert sha(r['log_path'])==r['log_sha256'],m
    assert sha(r['environment'])==r['environment_sha256'],m
    assert r['peak_rss_kb']<=8*1048576,m
    assert len((root/'source'/(m+'.lean')).read_text().splitlines())<=300,m
print('PCTS_SOURCE_OBJECT_RECEIPTS_PASS: 5 official successes; bound inputs unchanged')
