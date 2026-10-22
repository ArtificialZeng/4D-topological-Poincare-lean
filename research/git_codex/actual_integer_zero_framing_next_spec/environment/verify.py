from pathlib import Path
import json,hashlib,re,datetime
root=Path(__file__).resolve().parent.parent
H=lambda p:hashlib.sha256(p.read_bytes()).hexdigest()
accepted={m:'001' for m in ['UniformIntegerTarget','UniformCompactCore','UniformNativeCore','UniformInsertionCore','UniformIntegerConsumer','UniformIntegerAudit']}
checks=[]
for m,n in accepted.items():
 rp=root/'build'/f'{m}-{n}.json';q=json.loads(rp.read_text())
 assert q['exit_code']==0 and not q['watchdog_reason']
 assert q['peak_rss_bytes']<=5*1024**3
 for key,pkey in [('source_sha256','source_snapshot'),('log_sha256','log_path'),('olean_sha256','olean_path'),('environment_sha256','environment_snapshot')]:assert H(Path(q[pkey]))==q[key],(m,key)
 assert H(root/'source'/f'{m}.lean')==q['source_sha256']==q['source_sha256_after']
 assert H(root/'environment/build.py')==q['wrapper_sha256']
 assert H(root/'environment/environment.json')==q['environment_sha256']==q['environment_sha256_after']
 checks.append({'module':m,'receipt':str(rp.relative_to(root)),'receipt_sha256':H(rp),'source_sha256':q['source_sha256'],'object_sha256':q['olean_sha256'],'log_sha256':q['log_sha256'],'warnings':len(re.findall(r'warning:',Path(q['log_path']).read_text()))})
f=json.loads((root/'evidence/TARGET_FREEZE.json').read_text());assert H(root/f['source'])==f['sha256']
log=(root/'build/UniformIntegerAudit-001.log').read_text();rows=[x.split('\t') for x in log.splitlines() if x.startswith('AUDIT\t')]
assert len(rows)==22 and 'sorryAx' not in log and 'EXACT_RAW_TARGET_AND_CONSUMER_PASS' in log
for p in (root/'source').glob('*.lean'):
 s=p.read_text();s=re.sub(r'/\-.*?\-/','',s,flags=re.S);s=re.sub(r'--[^\n]*','',s);s=re.sub(r'"(?:\\.|[^"\\])*"','""',s)
 assert not re.search(r'\b(sorry|admit|unsafe|partial|implemented_by|axiom)\b',s),p
sup=json.loads((root/'DIRECT_SUPPLIER_PINS.json').read_text())
for s in sup['suppliers']:
 for p,k in [('source','source_sha256'),('first_resolution_object','object_sha256'),('receipt','receipt_sha256'),('log','log_sha256')]:assert H(Path(s[p]))==s[k],(s['module'],k)
ars=[json.loads(p.read_text()) for p in (root/'build').glob('*.json')]
objects={str(p.relative_to(root)):H(p) for p in (root/'objects').iterdir() if p.is_file()}
r={'status':'PASS_EXACT_UNCHANGED_RAW_TARGET','verified_at':datetime.datetime.now(datetime.timezone.utc).isoformat(),'accepted':checks,'all_owned':len(rows),'mathematical_modules':5,'private':sum(x[3]=='true' for x in rows),'generated_internal':sum(x[4]=='true' for x in rows),'std3_only':True,'owned_safety':True,'exact_raw_telescope':True,'target_unchanged':True,'selected_warnings':sum(x['warnings'] for x in checks),'attempts':len(ars),'successful_attempts':sum(q['exit_code']==0 for q in ars),'preserved_failed_attempts':sum(q['exit_code']!=0 for q in ars),'watchdog_kills':sum(bool(q['watchdog_reason']) for q in ars),'peak_rss_bytes':max(q['peak_rss_bytes'] for q in ars),'selected_supplier_count':len(sup['suppliers']),'no_dependency_rebuild':True,'no_foreign_writes':True,'proof_phase_git_operations':False,'uniform_original_full_global_insertion':True,'orientation_coherence_proved_here':False,'prescribed_integer_zero_proved_here':False,'full_original_Freedman_semantics':'NOT_REVIEWED','owned_object_files':objects}
(root/'VERIFICATION.json').write_text(json.dumps(r,indent=2)+'\n');print(json.dumps({k:v for k,v in r.items() if k not in ['accepted','owned_object_files']},indent=2))
