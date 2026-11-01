from pathlib import Path
import json,subprocess,hashlib,re,datetime
BASE=Path('/Users/zeng/Lean4D-worktrees/codex-desk')
PACKET=BASE/'research/git_codex/actual_unit_cap_relative_integer_change'
OUT=BASE/'research/git_codex/review_unit_relative_integer_repair_20261101'
PIN='eefcdf3cba17c5ec1fb0a6cf8f3ef6b27c3d03a5'
RAW='63cb5b8152f8aeb18e1f47f1ed62dd8a9ed9a4a5'
def sha(b):return hashlib.sha256(b).hexdigest()
def gitcheck(pin,path,repo=BASE):
 p=subprocess.run(['git','show',f'{pin}:{path.relative_to(repo)}'],cwd=repo,capture_output=True)
 return p.returncode==0 and p.stdout==path.read_bytes()
def gitrepo(path):return Path(subprocess.check_output(['git','rev-parse','--show-toplevel'],cwd=path.parent,text=True).strip())
verification=PACKET/'VERIFICATION.json';ver=json.loads(verification.read_text())
config=PACKET/'environment/environment.json';env=json.loads(config.read_text())
resolve=lambda m:next(Path(d)/(m+'.olean') for d in env['LEAN_PATH'].split(':') if (Path(d)/(m+'.olean')).exists())
result={'checked_at':datetime.datetime.now(datetime.timezone.utc).isoformat(),'final_root_proof_commit':PIN,'raw_freeze_commit':RAW,'verification_sha256':sha(verification.read_bytes()),'verification_git_bytes_match':gitcheck(PIN,verification),'method':'Independent read-only binding verification, semantic claim-map reviewed separately; no Lean rebuild, foreign writes, or all-library hashing','modules':[],'selected_providers':[],'attempts':[]}
for v in ver['accepted']:
 m=v['module']; checks={}; files={}
 for field,hfield in [('source','source_sha256'),('receipt','receipt_sha256'),('object','object_sha256'),('log','log_sha256')]:
  p=Path(v[field]);files[field]=str(p);checks[field+'_sha256']=sha(p.read_bytes())==v[hfield]
  if field!='object':checks[field+'_git_bytes']=gitcheck(PIN,p)
 receipt=json.loads(Path(v['receipt']).read_text())
 snap=Path(receipt['source_snapshot']);checks['snapshot_exact']=snap.read_bytes()==Path(v['source']).read_bytes()
 checks['snapshot_git_bytes']=gitcheck(PIN,snap)
 checks['source_receipt']=all(receipt[k]==v['source_sha256'] for k in ['source_sha256','source_sha256_after','source_snapshot_sha256'])
 checks['object_receipt']=receipt['olean_sha256']==v['object_sha256']
 checks['log_receipt']=receipt['log_sha256']==v['log_sha256']
 checks['exit_zero']=receipt['exit_code']==0 and receipt['raw_exit_code']==0
 checks['finite_guards']=not receipt['timed_out'] and receipt['watchdog_reason'] is None and receipt['peak_rss_bytes']<=env['watchdog']['rss_limit_bytes']
 checks['zero_warning']='warning:' not in Path(v['log']).read_text()
 checks['environment_current_exact']=receipt['environment_sha256']==receipt['environment_sha256_after']==sha(Path(receipt['environment_snapshot']).read_bytes())==sha(config.read_bytes())
 checks['build_wrapper']=receipt['wrapper_sha256']==sha((PACKET/'environment/build.py').read_bytes())
 checks['first_object']=resolve(m)==Path(v['object'])
 checks['source_no_placeholder_or_unsafe']=not re.search(r'\b(sorry|admit|axiom|unsafe|partial)\b|implemented_by|implementedBy',Path(v['source']).read_text())
 result['modules'].append({'module':m,'source_sha256':v['source_sha256'],'object_sha256':v['object_sha256'],'files':files,'checks':checks})
for v in ver['selected_providers']:
 m=v['module'];src=Path(v['source']);obj=Path(v['first_object']);rp=Path(v['receipt']);receipt=json.loads(rp.read_text());repo=gitrepo(src)
 checks={'source_hash':sha(src.read_bytes())==v['source_sha256'],'object_hash':sha(obj.read_bytes())==v['object_sha256'],'receipt_hash':sha(rp.read_bytes())==v['receipt_sha256'],'first_object':resolve(m)==obj,'source_git_bytes':gitcheck(v['git_commit'],src,repo),'receipt_git_bytes':gitcheck(PIN,rp) if repo==BASE else gitcheck(v['git_commit'],rp,repo),'source_snapshot':Path(receipt['source_snapshot']).read_bytes()==src.read_bytes(),'source_receipt':all(receipt[k]==v['source_sha256'] for k in ['source_sha256','source_sha256_after','source_snapshot_sha256']),'object_receipt':receipt['olean_sha256']==v['object_sha256'],'exit_zero':receipt['exit_code']==0 and receipt['raw_exit_code']==0,'guard':receipt['watchdog_reason'] is None and not receipt['timed_out'],'environment':receipt['environment_sha256']==receipt['environment_sha256_after']==sha(Path(receipt['environment_snapshot']).read_bytes()),'log_hash':receipt['log_sha256']==sha(Path(receipt['log_path']).read_bytes()),'wrapper_hash':receipt['wrapper_sha256']==v['wrapper_sha256']==sha(Path(v['wrapper']).read_bytes())}
 result['selected_providers'].append({'module':m,'source':str(src),'object':str(obj),'source_git_commit':v['git_commit'],'checks':checks,'historical_warning_count':v['historical_warning_count']})
for v in ver['attempts']:
 rp=Path(v['receipt']);r=json.loads(rp.read_text());checks={'receipt_git_bytes':gitcheck(PIN,rp),'snapshot':r['source_sha256']==sha(Path(r['source_snapshot']).read_bytes()),'log':r['log_sha256']==sha(Path(r['log_path']).read_bytes())}
 result['attempts'].append({'receipt':str(rp),'exit_code':r['exit_code'],'guard':r['watchdog_reason'],'checks':checks})
raw=PACKET/'source/UnitRelativeIntegerTarget.lean'
result['frozen_raw_git_bytes_match']=gitcheck(RAW,raw)
result['environment_git_bytes_match']=gitcheck(PIN,config)
result['gate_source_git_bytes_match']=gitcheck(PIN,PACKET/'source/AuditUnitRelativeInteger.lean')
result['verifier_source_git_bytes_match']=gitcheck(PIN,PACKET/'environment/verify_receipts.py')
log=(PACKET/'build/AuditUnitRelativeInteger-001.log').read_text()
pattern=r'ALL (\d+) private (\d+) generated (\d+) CLOSURE (\d+) SUPPLIERS (\d+) EXACT_TARGETS (\d+) LITERALS (\d+) STD3 #\[propext, Classical.choice, Quot.sound\]'
match=re.search(pattern,log)
result['gate_summary']=dict(zip(['owned','private','generated','closure','suppliers','exact_targets','literal_consumers'],map(int,match.groups()))) if match else None
result['gate_checks']={'summary_matches':result['gate_summary']=={'owned':40,'private':0,'generated':7,'closure':55069,'suppliers':24,'exact_targets':2,'literal_consumers':2},'actual_audited_declaration_count':len(re.findall('^AUDIT ',log,re.M))==40,'actual_supplier_count':len(re.findall('^USES ',log,re.M))==24,'raw_exact_count':len(re.findall('^SUPPLIED ',log,re.M))==2,'expanded_literal_count':len(re.findall('^LITERAL ',log,re.M))==2,'zero_warning':'warning:' not in log}
result['attempt_summary']={'total':len(result['attempts']),'ordinary_failures':sum(v['exit_code']!=0 for v in result['attempts']),'guard_hits':sum(v['guard'] is not None for v in result['attempts'])}
result['all_pass']=all([result['verification_git_bytes_match'],result['frozen_raw_git_bytes_match'],result['environment_git_bytes_match'],result['gate_source_git_bytes_match'],result['verifier_source_git_bytes_match'],all(result['gate_checks'].values()),*([all(v['checks'].values()) for v in result['modules']]),*([all(v['checks'].values()) for v in result['selected_providers']]),*([all(v['checks'].values()) for v in result['attempts']])])
(OUT/'FINAL_BINDINGS.json').write_text(json.dumps(result,indent=2)+'\n')
print(json.dumps({'all_pass':result['all_pass'],'final_root_proof_commit':PIN,'module_count':len(result['modules']),'provider_count':len(result['selected_providers']),'gate_summary':result['gate_summary'],'attempt_summary':result['attempt_summary'],'failures':{group:[{'module':v.get('module',v.get('receipt')),'failed_checks':[k for k,x in v['checks'].items() if not x]} for v in result[group] if not all(v['checks'].values())] for group in ['modules','selected_providers','attempts']}},indent=2))
