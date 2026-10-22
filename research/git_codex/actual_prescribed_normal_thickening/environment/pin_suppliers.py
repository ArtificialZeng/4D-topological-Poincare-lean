#!/usr/bin/env python3
"""Pin only the named direct source APIs, not a library-wide dependency census."""
import json,hashlib
from pathlib import Path
r=Path(__file__).resolve().parent.parent
e=json.loads((r/'environment/environment.json').read_text())
sha=lambda p:hashlib.sha256(p.read_bytes()).hexdigest()
roles={
'PrescribedNormalCompletion':'APPLIED prescribed same-u completion',
'ConstructedNormalFamily':'APPLIED actual finite master family smoothness',
'SubordinateNativeAtlasCore':'APPLIED actual finite subordinate chart atlas',
'NativeNormalBlock':'APPLIED quotient-basis real block equivalence',
'WeightedNormalJet':'APPLIED actual vertical derivative and re/im identity',
'NativeProductJet':'APPLIED actual full native product derivative',
'NativeFullRankRoom':'APPLIED compact uniform product full-rank shrink ONCE',
'ContractibleOriginalSource':'APPLIED actual source contractibility using SAME e',
'IntegerSmoothGermZeroConsumer':'APPLIED real all-integer smooth anchored germ on SAME Z',
'IntegerSmoothGermMain':'TRANSITIVE actual G producer (supplier gate also pinned)',
'ActualHomotopyZeroExtension':'APPLIED real original-zero full-lens smooth extension',
'ZeroPrescribedTarget':'LITERAL selected-zero record, not reproved',
'PrescribedRelativeEulerTarget':'LITERAL inserted disk native rank and interior data'}
out=[]
for m,role in roles.items():
 obj=next(Path(d)/(m+'.olean') for d in e['LEAN_PATH'].split(':') if (Path(d)/(m+'.olean')).exists())
 s=obj.parent.parent/'source'/(m+'.lean');assert s.exists(),(m,s)
 receipts=[]
 for p in (s.parent.parent/'build').glob(m+'-*.json'):
  j=json.loads(p.read_text())
  if j['exit_code']==0 and j['source_sha256']==sha(s) and j.get('olean_sha256')==sha(obj):receipts.append((p,j))
 assert receipts,(m,s,obj)
 p,j=sorted(receipts)[-1];log=Path(j['log_path']);assert sha(log)==j['log_sha256']
 x=dict(module=m,source=str(s),source_sha256=sha(s),olean=str(obj),olean_sha256=sha(obj),receipt=str(p),receipt_sha256=sha(p),log=str(log),log_sha256=sha(log),supplier_warning_count=log.read_text().count(': warning:'),direct_role=role)
 out.append(x)
(r/'provenance/DIRECT_SUPPLIERS.json').write_text(json.dumps(out,indent=2)+'\n')
for x in out:
 for k,suffix in [('source','.source.lean.txt'),('receipt','.receipt.json'),('log','.log')]:
  (r/'provenance'/(x['module']+suffix)).write_bytes(Path(x[k]).read_bytes())
print('Pinned',len(out),'current supplier source/object/successful receipt/log triples')
