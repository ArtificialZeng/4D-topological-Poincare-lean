from pathlib import Path
import hashlib,json
r=Path(__file__).resolve().parent
sha=lambda p:hashlib.sha256(Path(p).read_bytes()).hexdigest()
checks=[]
for p in sorted((r/'build').glob('*.json')):
 d=json.loads(p.read_text()); row={'receipt':str(p.relative_to(r)),'exit_code':d['exit_code']}
 for key,filekey in [('source_snapshot_sha256','source_snapshot'),('log_sha256','log_path'),('environment_sha256','environment')]:
  row[key]=sha(d[filekey])==d[key]
 if d['exit_code']==0:
  row['source_current']=sha(r/'source'/(d['module']+'.lean'))==d['source_sha256']==d['source_sha256_after']
  row['object_current']=sha(d['olean_path'])==d['olean_sha256']
 checks.append(row)
 assert all(v for k,v in row.items() if k not in ['receipt','exit_code']),row
provenance=[]
for l in (r/'SUPPLIER_PROVENANCE.sha256').read_text().splitlines():
 digest,rest=l.split('  ',1); local,original=rest.split('  <- ')
 ok=sha(r/local)==digest==sha(original);assert ok,l
 provenance.append({'local':local,'original':original,'sha256':digest,'byte_identical':ok})
if (r/'TARGET_FREEZE.sha256').exists():
 for l in (r/'TARGET_FREEZE.sha256').read_text().splitlines():
  digest,p=l.split('  ',1);assert sha(r/p)==digest,(p,'freeze mismatch')
(r/'RECEIPT_CHECKS.json').write_text(json.dumps({'receipts':checks,'supplier_provenance':provenance,'all_checks_pass':True},indent=2)+'\n')
print('RECEIPT_BINDINGS_PASS official_receipts='+str(len(checks))+' unchanged_supplier_sources='+str(len(provenance)))
