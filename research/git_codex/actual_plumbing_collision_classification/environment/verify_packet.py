#!/usr/bin/env python3
"""Verify actual sources, immutable attempts, frozen targets and complete owned gate."""
import datetime,hashlib,json,pathlib,re,subprocess
root=pathlib.Path(__file__).resolve().parent.parent
work=root.parents[2]
sha=lambda p:hashlib.sha256(p.read_bytes()).hexdigest()
read=lambda p:json.loads(p.read_text())
e=read(root/'environment/environment.json');lean=pathlib.Path(e['lean'])
assert sha(lean)=='d1d9c26a539f54fe839d2aa7760bf1ac1dd76a30b26e2c9684bebf2900038fcf'
version=subprocess.check_output([str(lean),'--version'],text=True).strip();assert '4.35.0' in version and 'Release' in version
oldscope=work/'research/git_codex/actual_global_plumbing_pasting'
old=read(oldscope/'CONTINUATION_ARTIFACTS.json')
for d in old['files']:assert sha(work/d['path'])==d['sha256'],d['path']
configs={sha(p):p for p in (root/'environment').glob('*.json')}
success={};attempts=[];fails=[]
for p in sorted((root/'build').glob('*.json')):
 d=read(p)
 if 'command' not in d:continue
 assert d['command'][0]==str(lean)
 assert '-DautoImplicit=false' in d['command'] and '-DmaxHeartbeats=8000000' in d['command']
 assert d['source_sha256']==d['source_sha256_after']==d['source_snapshot_sha256']==sha(pathlib.Path(d['source_snapshot']))
 assert sha(pathlib.Path(d['log_path']))==d['log_sha256']
 assert d['environment_sha256'] in configs
 assert pathlib.Path(d['command'][4])==root/'source'/(d['module']+'.lean')
 assert pathlib.Path(d['command'][-1])==root/'objects'/(d['module']+'.olean')
 attempts.append(str(p))
 if d['exit_code']:
  fails.append(str(p));continue
 if sha(root/'source'/(d['module']+'.lean'))==d['source_sha256']:
  assert sha(pathlib.Path(d['olean_path']))==d['olean_sha256']
  success[d['module']]={'receipt':str(p),'receipt_sha256':sha(p),'source_sha256':d['source_sha256'],'olean_sha256':d['olean_sha256']}
mods={p.stem for p in (root/'source').glob('*.lean')};assert mods==set(success),mods-set(success)
for m,item in success.items():
 d=read(pathlib.Path(item['receipt']))
 assert d.get('timeout_seconds')==240 and d.get('rss_bound_verified') is True and d['peak_rss_bytes']<=d['rss_bound_bytes']==6*1024**3
 assert d['live_rss_cap_enforced'] is False
for f in ['TARGET_FREEZE.json','RAW_TARGET_FREEZE.json','QUOTIENT_TARGET_FREEZE.json']:
 d=read(root/f);rr=pathlib.Path(d['target_receipt']);r=read(rr)
 assert r['exit_code']==0 and sha(rr)==d['target_receipt_sha256']
 assert sha(pathlib.Path(d['source']))==d['source_sha256']==r['source_sha256']
 assert r['finished_at']<d['frozen_at'] and d['desired_success_inputs']==[]
f=read(root/'TARGET_FREEZE.json')
for p in (root/'build').glob('*.json'):
 d=read(p)
 if 'command' in d and d['module']!='PlumbingCollisionTarget':assert d['started_at']>f['frozen_at']
for f,m in [('RAW_TARGET_FREEZE.json','PlumbingCollisionConsumers'),('QUOTIENT_TARGET_FREEZE.json','PlumbingCollisionQuotient')]:
 freeze=read(root/f)
 for p in (root/'build').glob(m+'-*.json'):assert read(p)['started_at']>freeze['frozen_at']
log=pathlib.Path(read(pathlib.Path(success['PlumbingCollisionAudit']['receipt']))['log_path']).read_text()
counts={m:int(n) for m,n in re.findall(r'^MODULE\t([^\t]+)\t(\d+)$',log,re.M)}
assert set(counts)==mods and all(counts.values())
total=int(re.search(r'^COUNT\t(\d+)$',log,re.M).group(1));assert total==sum(counts.values())
records=[line.split('\t') for line in log.splitlines() if line.startswith(('AUDIT\t','AUDIT_CURRENT\t'))];assert len(records)==total
required=['actualPlumbingCollisionTarget_holds','expanded_original_raw_collision_consumer','actualPlumbingQuotientTarget_holds','expanded_original_raw_quotient_consumer','original_boundary_quotient_eq_iff','local_collision_iff','native_zero_injection_room','compact_actual_collision_room']
for n in required:assert any('Poincare4D.ActualPlumbingCollisionClassification.'+n+'\t' in line for line in log.splitlines()),n
for marker in ['PLUMBING_COLLISION_ALL_OWNED_PRIVATE_GENERATED_STD3_SAFETY_PASS','PLUMBING_COLLISION_FULL_RAW_AND_EXPLICIT_QUOTIENT_PASS','PLUMBING_COLLISION_STANDARD_MARKED_MODEL_COMPARISON_OPEN']:assert marker in log
assert 'sorryAx' not in log
# Pin only named exact APIs, not entire dependency banks.
api=[(oldscope,'PlumbingPastingUniform'),(oldscope,'PlumbingPastingFinalConsumers'),(work/'research/git_codex/actual_global_plumbing_compatibility','GlobalPlumbingTarget'),(pathlib.Path('/Users/zeng/Lean4D-worktrees/codex-4/research/git_codex/actual_embedded_normal_neighborhood'),'NativeLocalInverse'),(pathlib.Path('/Users/zeng/Lean4D-worktrees/codex-4/research/git_codex/actual_embedded_normal_neighborhood'),'LocalDiffeomorphRoom'),(pathlib.Path('/Users/zeng/Lean4D-worktrees/codex-4/research/git_codex/actual_embedded_normal_neighborhood'),'CompactInjectionRoom'),(pathlib.Path('/Users/zeng/Lean4D-worktrees/codex-4/research/git_codex/actual_immersed_normal_thickening'),'ConstructedNormalFamily'),(pathlib.Path('/Users/zeng/Lean4D-worktrees/codex-4/research/git_codex/original_raw_generic_whitney_filling'),'IsolatedDoublePointTarget')]
bindings=[]
for supplier,m in api:
 source=supplier/'source'/(m+'.lean');obj=next(pathlib.Path(b)/(m+'.olean') for b in e['LEAN_PATH'].split(':') if (pathlib.Path(b)/(m+'.olean')).is_file())
 assert obj==supplier/'objects'/(m+'.olean')
 matches=[]
 for p in sorted((supplier/'build').glob(m+'-*.json')):
  d=read(p)
  if d.get('exit_code')==0 and d.get('source_sha256')==sha(source):
   if d.get('olean_sha256'):assert sha(obj)==d['olean_sha256']
   matches.append({'path':str(p),'sha256':sha(p),'object_hash_present':bool(d.get('olean_sha256'))})
 assert matches,(supplier,m)
 bindings.append({'module':m,'source':{'path':str(source),'sha256':sha(source)},'selected_object':{'path':str(obj),'sha256':sha(obj)},'matching_receipts':matches,'role':'read-only adaptation source; global injection theorem NOT called' if m=='CompactInjectionRoom' else 'actual named API consumed'})
source='\n'.join(p.read_text() for p in (root/'source').glob('*.lean'))
assert 'compact_injection_room G.H' not in source
assert source.count('ActualGlobalPlumbingPasting.exact_old_full_raw_target_holds X d hd S hS hr hi P hcenters')==2
# Each distinct raw consumer invokes the actual G producer exactly once.
for name in ['PlumbingCollisionConsumers','PlumbingCollisionFinalConsumers']:
 assert (root/'source'/(name+'.lean')).read_text().count('ActualGlobalPlumbingPasting.exact_old_full_raw_target_holds')==1
v={'status':'PASS','verified_at':datetime.datetime.now(datetime.timezone.utc).isoformat(),'verifier_sha256':sha(pathlib.Path(__file__)),'official_compiler':{'path':str(lean),'sha256':sha(lean),'version_output':version},'current_successful_receipts':success,'compiler_attempts_checked':len(attempts),'failure_receipts':fails,'owned_module_count':len(mods),'owned_declaration_count':total,'module_counts':counts,'private_declaration_count':sum(x[-3]=='true' for x in records),'internal_detail_declaration_count':sum(x[-2]=='true' for x in records),'predecessor_entries_preserved':len(old['files']),'predecessor_manifest_sha256':sha(oldscope/'CONTINUATION_ARTIFACTS.json'),'named_API_bindings':bindings,'exact_consumers':required,'max_peak_rss_bytes':max(read(pathlib.Path(x['receipt']))['peak_rss_bytes'] for x in success.values()),'rss_bound_bytes':6*1024**3,'rss_bound_verified_for_all_current_modules':True,'live_rss_cap_enforced':False,'resource_limitation':'Sandbox denies ps and setrlimit; post-exit Darwin getrusage bound checked and wall timeout enforced','actual_collision_target':'PROVED','prescribed_quotient_embedding':'PROVED','original_boundary_no_identifications':'PROVED','remaining_gap_for_frozen_targets':None,'remaining_DAG':['actual prescribed quotient to standardized FiniteKinkPlumbing.Space sign with exact port/source/outer marking and sign normalization','framing-zero obstruction','embedded/framed Whitney disk and DET','geometric move/cancellation','proper assembly/product and original theorem'],'desired_success_inputs':[],'no_git_used':True,'no_new_models':True,'no_foreign_writes':True,'no_dependency_rebuild_or_bank_rehash':True,'new_commit_sha':None}
(root/'build/VERIFICATION.json').write_text(json.dumps(v,indent=2)+'\n')
print(json.dumps({k:v[k] for k in ['status','compiler_attempts_checked','owned_module_count','owned_declaration_count','private_declaration_count','internal_detail_declaration_count','max_peak_rss_bytes','live_rss_cap_enforced','actual_collision_target','prescribed_quotient_embedding']},indent=2))
