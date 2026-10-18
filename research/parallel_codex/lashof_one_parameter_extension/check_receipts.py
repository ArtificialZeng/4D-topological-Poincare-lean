"""Check immutable accepted receipt/freeze artifacts with their recorded path conventions."""
from pathlib import Path
import datetime,hashlib,json
W=Path(__file__).resolve().parent
ROOT=W.parents[2]
sha=lambda f:hashlib.sha256(Path(f).read_bytes()).hexdigest()
results=[]
for relative in ['research/parallel_codex/ambient_restriction_and_recenter_review','research/parallel_codex/lashof_time_cover/independent-review']:
 peer=ROOT/relative
 receipt=json.loads((peer/'root-acceptance.json').read_text())
 assert receipt['status']=='ROOT_ACCEPTED'
 row={'directory':relative,'receipt_sha256':sha(peer/'root-acceptance.json')}
 for key,names in [('verification_sha256',['verification.json','evidence/verification.json']),('report_sha256',['REPORT.md']),('final_freeze_sha256',['FINAL_FREEZE.json','FINAL_REVIEW_FREEZE.json'])]:
  path=next((peer/n for n in names if(peer/n).is_file()and sha(peer/n)==receipt[key]),None)
  assert path,(relative,key)
  row[key]=sha(path)
  if key=='final_freeze_sha256':freeze=json.loads(path.read_text())
 if 'gate_verification_sha256'in receipt:
  assert sha(peer/'evidence/verification.json')==receipt['gate_verification_sha256']
  row['gate_verification_sha256']=receipt['gate_verification_sha256']
 files=freeze.get('files',freeze.get('artifacts'))
 assert files
 checked={}
 for name,record in files.items():
  expected=record.get('sha256')if isinstance(record,dict)else record
  rel=Path(name)
  candidates=[rel]if rel.is_absolute()else[peer/rel,ROOT/rel]
  path=next((p for p in candidates if p.is_file()and sha(p)==expected),None)
  assert path,('Frozen artifact missing/changed',relative,name)
  checked[str(path.resolve())]=expected
 row['frozen_regular_artifacts_checked']=len(files)
 row['checked_regular_files']=checked
 results.append(row)
(W/'UPSTREAM_RECEIPT_CHECK.json').write_text(json.dumps({'status':'PASS','recorded_utc':datetime.datetime.now(datetime.timezone.utc).isoformat(),'receipts':results},indent=2)+'\n')
print('ROOT_ACCEPTED freeze checks PASS',[(r['directory'],r['frozen_regular_artifacts_checked'])for r in results])
