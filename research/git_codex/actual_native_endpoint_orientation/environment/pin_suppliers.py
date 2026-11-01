#!/usr/bin/env python3
import json,hashlib
from pathlib import Path
r=Path(__file__).resolve().parent.parent;e=json.loads((r/'environment/environment.json').read_text());sha=lambda p:hashlib.sha256(p.read_bytes()).hexdigest();out=[]
for x in json.loads((r/'provenance/SPEC_SOURCE_PINS.json').read_text())['pins']:
 if 'module' not in x:continue
 m=x['module'];s=Path(x['source']);assert sha(s)==x['source_sha256']
 obj=next(Path(d)/(m+'.olean') for d in e['LEAN_PATH'].split(':') if (Path(d)/(m+'.olean')).exists());assert sha(obj)==x['object_sha256']
 item=dict(module=m,source=str(s),source_sha256=sha(s),olean=str(obj),olean_sha256=sha(obj),resolved_real_path=str(obj.resolve()))
 (r/'provenance'/(m+'.source.lean.txt')).write_bytes(s.read_bytes())
 if 'receipt' in x:
  p=Path(x['receipt']);j=json.loads(p.read_text());assert sha(p)==x['receipt_sha256'];assert j['exit_code']==0 and j['source_sha256']==sha(s)
  assert j.get('olean_sha256')==sha(obj)
  log=Path(j['log_path']);assert sha(log)==j['log_sha256'];item.update(receipt=str(p),receipt_sha256=sha(p),log=str(log),log_sha256=sha(log),binding_mode='successful_receipt_source_and_object_bound',supplier_warning_count=log.read_text().count(': warning:'))
  (r/'provenance'/(m+'.receipt.json')).write_bytes(p.read_bytes());(r/'provenance'/(m+'.log')).write_bytes(log.read_bytes())
 else:item['binding_mode']='accepted_spec_source_and_current_object_pin_no_historical_receipt_supplied'
 out.append(item)
(r/'provenance/DIRECT_SUPPLIERS.json').write_text(json.dumps(out,indent=2)+'\n')
print('Pinned',len(out),'named source/object APIs with honest receipt availability')
