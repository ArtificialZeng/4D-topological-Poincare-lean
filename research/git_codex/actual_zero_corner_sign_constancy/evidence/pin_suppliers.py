#!/usr/bin/env python3
"""Resolve only named critical supplier modules; do not rebuild dependencies."""
from pathlib import Path
import hashlib,json
root=Path(__file__).resolve().parent.parent
hashof=lambda p:hashlib.sha256(Path(p).read_bytes()).hexdigest()
e=json.loads((root/'environment/environment.json').read_text())
modules=['ZeroCornerDeterminantTarget','ZeroCornerDeterminant','DeterminantReadingAlgebra',
'CanonicalSphereNormalSmooth','CanonicalSphereNormal','NativeSphereTangentLift',
'LowerZeroCornerCoefficient','ActualPatchNormalFrame','ActualPairedNormalProjection',
'SameOriginalGamma','OriginalOpenEdgeFinal']
rows=[]
for module in modules:
 obj=next((Path(d)/(module+'.olean') for d in e['LEAN_PATH'].split(':') if (Path(d)/(module+'.olean')).is_file()),None)
 assert obj is not None,module
 scope=obj.parent.parent
 source=next((q for q in [scope/'source'/(module+'.lean'),scope/(module+'.lean')] if q.is_file()),None)
 assert source is not None,module
 row=dict(module=module,source=str(source),source_sha256=hashof(source),object_first_resolved=str(obj),
 object_resolved_path=str(obj.resolve()),object_sha256=hashof(obj))
 matches=[];source_only=[]
 for q in sorted((scope/'build').glob(module+'-*.json')):
  r=json.loads(q.read_text())
  if r.get('exit_code')==0 and r.get('source_sha256')==row['source_sha256']:
   item=dict(receipt=str(q),receipt_sha256=hashof(q),source_sha256=r['source_sha256'],exit_code=0)
   for field in ['olean_path','olean_sha256','log_path','log_sha256','environment_sha256','environment_snapshot','wrapper_sha256']:
    if field in r:item[field]=r[field]
   if r.get('olean_sha256')==row['object_sha256']:
    if 'log_path' in r: assert hashof(r['log_path'])==r['log_sha256']
    matches.append(item)
   else: source_only.append(item)
 row['existing_source_object_receipt']=matches[-1] if matches else None
 row['matching_source_only_receipts']=source_only if not matches else []
 row['receipt_qualification']=None if matches else 'Older supplier receipt does not bind object/log hashes; current exact source and first-resolved object are pinned without inventing historical bindings.'
 rows.append(row)
print(json.dumps(dict(scope=str(root),suppliers=rows,base_environments=[dict(path=q,sha256=hashof(q)) for q in e['read_only_base_environments']],dependency_rebuild=False),indent=2))
