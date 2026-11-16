"""Throwing binding checks with the lead-authorized historical LEAN_PATH transition explicit."""
from pathlib import Path
import hashlib,json,re
root=Path(__file__).resolve().parent.parent
sha=lambda p:hashlib.sha256(Path(p).read_bytes()).hexdigest()
b=json.loads((root/'INPUT_BINDINGS5.json').read_text())
for r in b['inputs']:
    assert sha(r['path'])==r['sha256'],'changed bound input '+r['path']
tr=b['authorized_environment_transition']
assert sha(root/'environment/environment.json')==tr['new_sha256']
for r in json.loads((root/'INPUT_BINDINGS4.json').read_text()):
    if r['path']==str(root/'environment/environment.json'):
        assert r['sha256']==tr['old_sha256']
    else:
        assert sha(r['path'])==r['sha256'],'changed prior accepted input '+r['path']
for m in b['local_receipt_modules']:
    ps=sorted((root/'build').glob(m+'-*.json'))
    assert len(ps)==1 and ps[0].name==m+'-001.json',(m,len(ps))
    r=json.loads(ps[0].read_text());src=root/'source'/(m+'.lean')
    assert r['exit_code']==0 and r['watchdog_kill'] is None,m
    assert sha(src)==r['source_sha256']==r['source_sha256_after']==r['source_snapshot_sha256'],m
    assert sha(r['source_snapshot'])==r['source_snapshot_sha256'],m
    assert sha(r['olean_path'])==r['olean_sha256'],m
    assert sha(r['log_path'])==r['log_sha256'],m
    assert r['environment']==str(root/'environment/environment.json'),m
    assert r['environment_sha256']==(tr['new_sha256'] if m=='PCTSFinal' else tr['old_sha256']),m
    assert r['peak_rss_kb']<=8*1048576,m
    assert len(src.read_text().splitlines())<=300,m
    if not m.startswith('PCTSAudit'):
        assert not re.search(r'\b(?:sorry|admit|sorryAx|native_decide|implemented_by)\b|^\s*(?:axiom|unsafe\s+def|partial\s+def)\b',src.read_text(),re.M),m
print('PCTS5_BINDING_PASS: '+str(len(b['local_receipt_modules']))+' prior/final modules; official 001 exit 0; accepted sources/objects/receipts unchanged; authorized environment transition recorded')
