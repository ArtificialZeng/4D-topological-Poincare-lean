from pathlib import Path
import hashlib,json,re,datetime
p=Path(__file__).resolve().parent.parent
sha=lambda x:hashlib.sha256(Path(x).read_bytes()).hexdigest()
mods=['LensRetractionTarget','HalfPlaneRetraction','LensRetractionCore','LensRetractionConsumer','LensRetractionAudit']
assert set(x.stem for x in (p/'source').glob('*.lean'))==set(mods)
f=json.loads((p/'TARGET_FREEZE.json').read_text());assert sha(p/f['raw_target'])==f['sha256'];assert sha(p/f['receipt'])==f['receipt_sha256']
selected=[]
for m in mods:
 src=p/'source'/(m+'.lean');good=[]
 for rp in sorted((p/'build').glob(m+'-*.json')):
  r=json.loads(rp.read_text())
  if r['exit_code']==0 and r['source_sha256']==sha(src) and r['environment_sha256']==r['environment_sha256_after'] and r['source_sha256']==r['source_sha256_after']:good.append((rp,r))
 assert good,m
 rp,r=good[-1]
 for path,key in [('source_snapshot','source_snapshot_sha256'),('log_path','log_sha256'),('olean_path','olean_sha256'),('environment_snapshot','environment_sha256')]: assert sha(r[path])==r[key],(m,path)
 assert sha(r['source_snapshot'])==sha(src)
 assert not r['watchdog_reason'] and not r['timed_out']
 log=Path(r['log_path']).read_text();assert not re.search(r'warning:|sorryAx|declaration uses.*sorry',log),(m,'warning or sorry')
 selected.append({'module':m,'source':str(src),'source_sha256':sha(src),'object':r['olean_path'],'object_sha256':r['olean_sha256'],'receipt':str(rp),'receipt_sha256':sha(rp)})
audit=(p/'build/LensRetractionAudit-001.log').read_text()
for marker in ['EXACT_FROZEN_MAIN_AND_EXPANDED_TYPES_PASS','UNIQUE_ALL_OWNED_PRIVATE_GENERATED_STD3_SAFETY_PASS','AUDIT_ZERO_DECLARATIONS']:assert marker in audit
rows=[x.split('\t') for x in audit.splitlines() if x.startswith('AUDIT\t')];count=int(re.search(r'^COUNT\t(\d+)$',audit,re.M)[1]);assert len(rows)==count
v={'status':'AUTHOR_COMPILED_ACTUAL_LENS_COMPLEMENT_RETRACTION_PASS','checked_at':datetime.datetime.now(datetime.timezone.utc).isoformat(),'all_owned':count,'modules':selected,'private':sum(x[3]=='true' for x in rows),'generated':sum(x[4]=='true' for x in rows),'full_original_poincare_complete':False,'remaining_formal_input':None,'downstream_gap':'Smooth relative normal-coordinate matching and the whole disk relative Euler theorem remain downstream; this actual lens retraction assumes only genuine native fitting geometry','failure_receipts_preserved':[str(x.relative_to(p)) for x in (p/'build').glob('*.json') if json.loads(x.read_text())['exit_code']!=0],'source_changed_after_accepted_build':False}
(p/'FINAL_VERIFICATION.json').write_text(json.dumps(v,indent=2)+'\n')
print('PASS',count,len(mods))
