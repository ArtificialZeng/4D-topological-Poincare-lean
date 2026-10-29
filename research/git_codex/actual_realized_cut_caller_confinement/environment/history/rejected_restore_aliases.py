#!/usr/bin/env python3
"""Restore only recorded byte-identical additive unique aliases, never parent providers."""
from pathlib import Path
import json,hashlib,shutil
scope=Path(__file__).resolve().parents[1]
H=lambda p:hashlib.sha256(Path(p).read_bytes()).hexdigest()
for name,e in json.loads((scope/'environment/compatibility_aliases.json').read_text()).items():
    assert H(e['original_object'])==e['sha256']
    assert H(e['original_source'])==e['source_sha256']
    assert H(e['original_receipt'])==e['receipt_sha256']
    assert H(e['source_snapshot'])==e['source_snapshot_sha256']==e['source_sha256']
    assert H(e['original_log'])==e['original_log_sha256']
    d=json.loads(Path(e['original_receipt']).read_text())
    assert d['exit_code']==0 and d['source_sha256']==e['source_sha256'] and d['olean_sha256']==e['sha256']
    target=scope/'objects'/(name+'.olean')
    target.parent.mkdir(parents=True,exist_ok=True)
    if not target.exists() or H(target)!=e['sha256']:
        shutil.copyfile(e['original_object'],target)
    assert H(target)==e['sha256']
    print('RESTORED additive exact alias',name,e['sha256'])
