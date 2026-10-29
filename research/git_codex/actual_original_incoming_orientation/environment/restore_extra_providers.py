#!/usr/bin/env python3
"""Restore only the nine unique, validated imported objects into this scope's prefix."""
import hashlib,json,pathlib,shutil
root=pathlib.Path(__file__).resolve().parent.parent
sha=lambda p:hashlib.sha256(p.read_bytes()).hexdigest()
xs=json.loads((root/'environment/extra_providers.json').read_text())
for x in xs:
 source=pathlib.Path(x['source']);obj=pathlib.Path(x['object']);receipt=pathlib.Path(x['receipt'])
 assert sha(source)==x['source_sha256'] and sha(receipt)==x['receipt_sha256']
 d=json.loads(receipt.read_text());assert d['exit_code']==0 and not d.get('watchdog_reason')
 assert sha(obj)==x['object_sha256']==d['olean_sha256']
 dest=root/'objects'/(x['module']+'.olean');dest.parent.mkdir(exist_ok=True)
 if dest.exists():assert sha(dest)==x['object_sha256'],dest
 else:shutil.copy2(obj,dest)
 assert sha(dest)==x['object_sha256']
print('Validated',len(xs),'unique compiled provider objects; no inherited provider changed')
