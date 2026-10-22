from pathlib import Path
import hashlib,json,re,datetime
p=Path(__file__).resolve().parent.parent
sha=lambda x:hashlib.sha256(Path(x).read_bytes()).hexdigest()
mods=['BaselineReadingTarget','BaselineGeometry','BaselineReadingCore','BaselineReadingConsumer','BaselineReadingAudit']
assert set(x.stem for x in (p/'source').glob('*.lean'))==set(mods)
f=json.loads((p/'TARGET_FREEZE.json').read_text())
assert sha(p/'source/BaselineReadingTarget.lean')==f['source_sha256']
fr=json.loads((p/f['receipt']).read_text())
assert fr['exit_code']==0 and fr['source_sha256']==f['source_sha256']
off=json.loads((p/'environment/official435.json').read_text())
assert sha(off['executable'])==off['sha256'] and '4.35.0' in off['version']
selected=[]
all_receipts=[]
for m in mods:
 src=p/'source'/(m+'.lean');good=[]
 for rp in sorted((p/'build').glob(m+'-*.json')):
  r=json.loads(rp.read_text());all_receipts.append((rp,r))
  for path,key in [('source_snapshot','source_snapshot_sha256'),('log_path','log_sha256'),('environment_snapshot','environment_sha256')]: assert sha(r[path])==r[key],(m,path)
  assert r['source_sha256']==r['source_sha256_after'] and r['environment_sha256']==r['environment_sha256_after']
  assert sha(r['source_snapshot'])==r['source_sha256']
  assert r['wrapper_sha256']==sha(p/'environment/build.py')
  if m!='BaselineReadingTarget': assert fr['finished_at']<r['started_at']
  if r['exit_code']==0 and r['source_sha256']==sha(src):good.append((rp,r))
 assert good,m
 rp,r=good[-1]
 assert sha(r['olean_path'])==r['olean_sha256']
 assert not r['watchdog_reason'] and not r['timed_out']
 log=Path(r['log_path']).read_text();assert not re.search(r'warning:|sorryAx|declaration uses.*sorry',log),(m,'warning or sorry')
 selected.append({'module':m,'source':str(src),'source_sha256':sha(src),'object':r['olean_path'],'object_sha256':r['olean_sha256'],'receipt':str(rp),'receipt_sha256':sha(rp)})
audit=Path(json.loads(Path(selected[-1]['receipt']).read_text())['log_path']).read_text()
for marker in ['UNIQUE_ALL_OWNED_PRIVATE_GENERATED_STD3_SAFETY_PASS','AUDIT_ZERO_DECLARATIONS']:assert marker in audit
rows=[x.split('\t') for x in audit.splitlines() if x.startswith('AUDIT\t')]
count=int(re.search(r'^COUNT\t(\d+)$',audit,re.M)[1]);assert len(rows)==count
counts=dict(re.findall(r'^MODULE\t([^\t]+)\t(\d+)$',audit,re.M))
assert set(counts)==set(mods[:-1]) and sum(map(int,counts.values()))==count
for d in json.loads((p/'DIRECT_SUPPLIER_PINS.json').read_text()):
 for key in ['source','object','receipt']: assert sha(d[key])==d[key+'_sha256']
 dr=json.loads(Path(d['receipt']).read_text());assert dr['exit_code']==0 and dr['source_sha256']==d['source_sha256'] and dr['olean_sha256']==d['object_sha256']
 c=json.loads((p/'environment/environment.json').read_text())
 resolved=next(Path(q)/(d['module']+'.olean') for q in c['LEAN_PATH'].split(':') if (Path(q)/(d['module']+'.olean')).is_file())
 assert sha(resolved)==d['object_sha256']
v={'status':'AUTHOR_COMPILED_ACTUAL_OLD_BASELINE_READING_PASS','checked_at':datetime.datetime.now(datetime.timezone.utc).isoformat(),'primary_target':'Poincare4D.ActualOldBaselineNormalReading.oldBaselineNormalReadingTarget','primary_target_status':'PROVED','all_owned':count,'modules':selected,'private':sum(x[3]=='true' for x in rows),'generated':sum(x[4]=='true' for x in rows),'module_counts':counts,'official435':off,'full_original_poincare_complete':False,'remaining_formal_input':'Original RelativeTwistGeometry G is explicit; its fields are not discharged here','downstream_gap':'Relative normal-coordinate matching, literal ratio traces, and whole prescribed relative Euler identity remain separate; no Whitney integer change or zero claimed','failure_receipts_preserved':[str(rp.relative_to(p)) for rp,r in all_receipts if r['exit_code']!=0],'source_changed_after_accepted_build':False,'peak_rss_bytes':max(r['peak_rss_bytes'] for rp,r in all_receipts),'no_dependency_rebuild':True,'objects_local_only':True}
(p/'FINAL_VERIFICATION.json').write_text(json.dumps(v,indent=2)+'\n')
print('PASS',count,len(mods))
