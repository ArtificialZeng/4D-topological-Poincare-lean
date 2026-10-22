#!/usr/bin/env python3
"""Read-only source/object/receipt/freeze/gate verification; writes this scope's verification receipt."""
from pathlib import Path
import datetime,hashlib,json,re
root=Path(__file__).resolve().parent.parent
sha=lambda p:hashlib.sha256(Path(p).read_bytes()).hexdigest()
official=json.loads((root/'environment/official435.json').read_text())
config=json.loads((root/'environment/environment.json').read_text())
assert official['executable']==config['lean'] and sha(config['lean'])==official['sha256']
receipts=[]
for path in sorted((root/'build').glob('*.json')):
 d=json.loads(path.read_text())
 assert d['source_sha256']==d['source_sha256_after'],path
 assert sha(d['source_snapshot'])==d['source_snapshot_sha256']==d['source_sha256'],path
 assert sha(d['log_path'])==d['log_sha256'],path
 assert sha(d['environment_snapshot'])==d['environment_sha256']==d['environment_sha256_after'],path
 assert d['wrapper_sha256']==sha(root/'environment/build.py'),path
 assert 'lean-4.35.0-darwin_aarch64/bin/lean' in d['command'][0],path
 assert d['command'][-2]=='-o' and Path(d['command'][-1]).parent==root/'objects',path
 receipts.append((path,d))
pins=[]
for source in sorted((root/'source').glob('*.lean')):
 module=source.stem
 good=[(p,d) for p,d in receipts if d['module']==module and d['exit_code']==0 and d['source_sha256']==sha(source)]
 assert good,('No successful current-source receipt',module)
 p,d=good[-1]
 assert sha(d['olean_path'])==d['olean_sha256'],module
 assert not d['watchdog_reason'] and not d['timed_out'],module
 pins.append({'module':module,'source':str(source),'source_sha256':sha(source),'object':d['olean_path'],
  'object_sha256':d['olean_sha256'],'receipt':str(p),'receipt_sha256':sha(p),'object_host_commit':False})
f=json.loads((root/'TARGET_FREEZE.json').read_text())
frozen={d['module'] for d in f['frozen_modules']}
for pin in f['frozen_modules']:
 assert sha(pin['source'])==pin['sha256']
 dr=json.loads((root/pin['receipt']).read_text())
 assert dr['exit_code']==0 and dr['source_sha256']==pin['sha256']
 assert all(dr['finished_at']<d['started_at'] for _,d in receipts if d['module'] not in frozen)
for pin in json.loads((root/'SPEC_ACCEPTANCE.json').read_text()):
 for k in ['source','object','receipt']:assert sha(pin[k])==pin[k+'_sha256']
 assert sha(root/'source'/(pin['module']+'.lean'))==pin['source_sha256']
target=(root/'source/PrescribedMarkedCoreTarget.lean').read_text()
given=(root/'source/PrescribedMarkedCoreGivenTarget.lean').read_text()
raw=(root/'source/PrescribedMarkedCoreRawConsumer.lean').read_text()
types=[
 ('given_compatible_marked_core_expanded_raw_consumer','givenCompatibleMarkedCoreTarget_holds',given.split('def givenCompatibleMarkedCoreTarget : Prop :=\n',1)[1].split('\nend Poincare4D.ActualPrescribedMarkedCoreSpec',1)[0].strip()),
 ('given_normalized_marked_core_expanded_raw_consumer','givenNormalizedMarkedCoreTarget_holds',target.split('def givenNormalizedMarkedCoreTarget : Prop :=\n',1)[1].split('\n/-- Original lens, same original Tn',1)[0].strip()),
 ('prescribed_marked_core_expanded_raw_consumer','prescribedMarkedCoreTarget_holds',target.split('def prescribedMarkedCoreTarget : Prop :=\n',1)[1].split('\nend Poincare4D.ActualPrescribedMarkedCoreSpec',1)[0].strip())]
for name,producer,rhs in types:
 assert raw.split('theorem '+name+' :\n',1)[1].split(' := '+producer,1)[0].strip()==rhs
for p in (root/'source').glob('*.lean'):
 if p.stem not in frozen|{'PrescribedMarkedCoreAudit'}:
  assert 'canonicalMarkedCoreTarget_holds' not in p.read_text()
  assert 'actualCanonicalPlumbingRealizationTarget_holds' not in p.read_text()
main=(root/'source/PrescribedMarkedCoreMain.lean').read_text()
assert main.count('normalizedPrescribedCompatibleTarget_holds')==1
composer=(root/'source/PrescribedMarkedCoreComposer.lean').read_text()
assert 'normalizedCompatibleOutput_of_second_stage' in composer
assert 'normalizedPrescribedCompatibleTarget_holds' not in composer
for pin in json.loads((root/'references/SPEC_SOURCE_PINS.json').read_text())['suppliers']:
 assert sha(pin['path'])==pin['sha256']
for fn in ['SUPPLIER_PINS.json','DIRECT_SUPPLIER_PINS.json']:
 for d in json.loads((root/fn).read_text()):
  for k in ['source','object','receipt']:assert sha(d[k])==d[k+'_sha256'],(d['module'],k)
  supplier_receipt=json.loads(Path(d['receipt']).read_text())
  assert supplier_receipt['exit_code']==0
  assert supplier_receipt['source_sha256']==d['source_sha256']
  assert supplier_receipt.get('olean_sha256',supplier_receipt.get('object_sha256'))==d['object_sha256']
  search=json.loads((root/'environment/environment.json').read_text())['LEAN_PATH'].split(':')
  resolved=next(Path(base)/(d['module']+'.olean') for base in search if (Path(base)/(d['module']+'.olean')).is_file())
  assert sha(resolved)==d['object_sha256'],('Shadowed direct dependency',d['module'],resolved)

src=(root/'source/PrescribedMarkedCoreAudit.lean').read_text()
owned=set(re.findall(r'`([A-Za-z][A-Za-z0-9_]*)',src.split('let owned :')[1].split('let reused :')[0]))
assert owned=={p['module'] for p in pins},('Owned source inventory mismatch',owned)
gate=next(p for p in pins if p['module']=='PrescribedMarkedCoreAudit')
gd=json.loads(Path(gate['receipt']).read_text());log=Path(gd['log_path']).read_text()
assert 'PRESCRIBED_MARKED_CORE_FINAL_ALL_OWNED_PRIVATE_GENERATED_STD3_SAFETY_PASS' in log
assert 'PRESCRIBED_MARKED_CORE_FINAL_EXACT_THREE_RAW_SAME_G_MARKED_CORE_PASS' in log
counts={m:int(n) for m,n in re.findall(r'^MODULE\t([^\t]+)\t(\d+)$',log,re.M)}
assert set(counts)==owned and all(counts.values())
total=int(re.search(r'^COUNT\t(\d+)$',log,re.M)[1]);assert total==sum(counts.values())
audit_rows=[l.split('\t') for l in log.splitlines() if l.startswith('AUDIT\t')]
result={'primary_target_status':'PROVED','targets':f['targets'],'target_statuses':{t:'PROVED' for t in f['targets']},'status':'PASS','verified_utc':datetime.datetime.now(datetime.timezone.utc).isoformat(),
 'official435':json.loads((root/'environment/official435.json').read_text()),'modules':pins,'module_counts':counts,
 'all_owned_declarations':total,'generated_rows':sum(r[4]=='true' for r in audit_rows),
 'private_rows':sum(r[3]=='true' for r in audit_rows),'receipts':len(receipts),
 'successful_attempts':sum(d['exit_code']==0 for _,d in receipts),'failed_attempts':sum(d['exit_code']!=0 for _,d in receipts),
 'watchdog_kills':[str(p) for p,d in receipts if d['watchdog_reason']],
 'peak_rss_bytes':max(d['peak_rss_bytes'] for _,d in receipts),
 'first_attempt':min(d['started_at'] for _,d in receipts),'last_completion':max(d['finished_at'] for _,d in receipts),
 'all_receipt_pins':[{'path':str(p),'sha256':sha(p),'exit_code':d['exit_code']} for p,d in receipts],
 'objects_local_only':True,'new_commit_sha':None,'no_git_used':True,'no_dependency_rebuild':True}
(root/'FINAL_VERIFICATION.json').write_text(json.dumps(result,indent=2)+'\n')
print('FINAL_VERIFICATION PASS',total,'declarations',len(pins),'modules;',result['failed_attempts'],'preserved failures')
