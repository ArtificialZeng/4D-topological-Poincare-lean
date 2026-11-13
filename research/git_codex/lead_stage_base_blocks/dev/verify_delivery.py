#!/usr/bin/env python3
"""Read-only delivery checks; writes only the dev verification record."""
from pathlib import Path
import hashlib,json,re
ROOT=Path(__file__).resolve().parent.parent

def sha(path):
    return hashlib.sha256(Path(path).read_bytes()).hexdigest()

rows=[]
all_receipts=[]
for p in sorted((ROOT/'build').glob('SBase*-*.json')):
    d=json.loads(p.read_text())
    assert d['exit_code']==0 and d['watchdog_kill'] is None,(p,'official failure')
    all_receipts.append(p)
for src in sorted((ROOT/'source').glob('SBase*.lean')):
    receipts=sorted((ROOT/'build').glob(src.stem+'-*.json'))
    assert receipts,(src,'missing receipt')
    p=receipts[-1];d=json.loads(p.read_text())
    h=sha(src)
    assert h==d['source_sha256']==d['source_sha256_after']==d['source_snapshot_sha256'],(src,'source mismatch')
    assert sha(d['source_snapshot'])==h,(src,'snapshot mismatch')
    for pathkey,hashkey in [('log_path','log_sha256'),('olean_path','olean_sha256'),('environment','environment_sha256')]:
        assert sha(d[pathkey])==d[hashkey],(src,pathkey,'mismatch')
    log=Path(d['log_path']).read_text()
    assert not re.search(r'(^|\n).*\b(?:warning|error)\b',log),(src,'diagnostic in official log')
    text=src.read_text()
    text=re.sub(r'"(?:[^"\\]|\\.)*"','""',text)
    text=re.sub(r'/-.*?-/|--[^\n]*','',text,flags=re.S)
    assert not re.search(r'\b(sorry|admit|sorryAx|unsafe|partial|implemented_by|native_decide|axiom)\b',text),(src,'forbidden token')
    rows.append({'module':src.stem,'receipt':str(p.relative_to(ROOT)),'exit_code':d['exit_code'],'source_sha256':h,'olean_sha256':d['olean_sha256'],'peak_rss_kb':d['peak_rss_kb']})
freeze=(ROOT/'STATEMENT_FREEZE.sha256').read_text().split()
assert freeze[0]=='a6f05ffef85c3c232bdfafeb5d5af70d2f0eb437b9387ca6ca87bf0dc554d0d7'
assert sha(ROOT/freeze[1])==freeze[0]
env=json.loads((ROOT/'environment/environment.json').read_text())
assert 'lean-4.35.0' in env['lean']
result={'status':'PASS','statement_sha256':freeze[0],'latest_modules':rows,'official_receipt_count':len(all_receipts),'official_failed_builds':0}
(ROOT/'dev/SOURCE_RECEIPT_CHECK.json').write_text(json.dumps(result,indent=2)+'\n')
print('PASS:',len(rows),'current modules;',len(all_receipts),'successful official receipts; source/snapshot/object/log/environment hashes match; frozen statement unchanged; forbidden-token scan clear.')
