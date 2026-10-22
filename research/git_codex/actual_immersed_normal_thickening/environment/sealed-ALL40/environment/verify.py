#!/usr/bin/env python3
"""Verify local compiled evidence, frozen target, suppliers and sealed predecessor."""
import datetime, hashlib, json, pathlib
root = pathlib.Path(__file__).resolve().parent.parent
sha = lambda p: hashlib.sha256(p.read_bytes()).hexdigest()
freeze = json.loads((root/'environment/target-freeze.json').read_text())
assert sha(pathlib.Path(freeze['path'])) == freeze['sha256']
receipts = []
for p in sorted((root/'build').glob('*.json')):
    r = json.loads(p.read_text())
    for name in ['source_snapshot','log_path','environment_snapshot']:
        key = {'source_snapshot':'source_snapshot_sha256','log_path':'log_sha256',
               'environment_snapshot':'environment_sha256'}[name]
        assert sha(pathlib.Path(r[name])) == r[key], (p,name)
    assert r['source_sha256'] == r['source_sha256_after'], p
    receipts.append((p,r))
for source in sorted((root/'source').glob('*.lean')):
    matches = [(p,r) for p,r in receipts if r['module']==source.stem and
               r['exit_code']==0 and r['source_sha256']==sha(source)]
    assert matches, source
    p,r = matches[-1]
    assert sha(pathlib.Path(r['olean_path']))==r['olean_sha256'], p
    text = source.read_text()
    assert not any(token in text for token in ['sorry','admit','Boundaryless']), source
for r in json.loads((root/'environment/reference-inputs.json').read_text()):
    for key in ['source','receipt','olean']:
        if key not in r: continue
        assert sha(pathlib.Path(r[key]))==r[key+'_sha256'], (r['module'],key)
        assert sha(pathlib.Path(r[key+'_snapshot']))==r[key+'_sha256']
pred=json.loads((root/'environment/predecessor-preservation.json').read_text())
manifest=pathlib.Path(pred['manifest'])
assert sha(manifest)==pred['manifest_sha256']
entries=json.loads(manifest.read_text())
for p,h in entries.items(): assert sha(manifest.parent/p)==h,p
checkpoints={p.stem:json.loads(p.read_text())['audited_declarations']
             for p in root.glob('CP*.json')}
result=dict(at=datetime.datetime.now(datetime.timezone.utc).isoformat(),
    status='VERIFIED_COMPILED_PARTIAL_PACKET_FULL_TARGET_OPEN',
    receipts=len(receipts), failures=sum(r['exit_code']!=0 for _,r in receipts),
    watchdog_failures=sum(bool(r.get('watchdog_reason')) for _,r in receipts),
    predecessor_files_verified=len(entries), checkpoints=checkpoints,
    frozen_target_sha256=freeze['sha256'])
(root/'VERIFICATION.json').write_text(json.dumps(result,indent=2)+'\n')
print(json.dumps(result,indent=2))
