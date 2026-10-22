#!/usr/bin/env python3
"""Completion verification, preserving the sealed ALL110 packet and failures."""
import datetime,hashlib,json,pathlib,re,subprocess
root=pathlib.Path(__file__).resolve().parent.parent;work=root.parents[2]
sha=lambda p:hashlib.sha256(p.read_bytes()).hexdigest();read=lambda p:json.loads(p.read_text())
e=read(root/'environment/environment.json');lean=pathlib.Path(e['lean'])
assert sha(lean)=='d1d9c26a539f54fe839d2aa7760bf1ac1dd76a30b26e2c9684bebf2900038fcf'
version=subprocess.check_output([str(lean),'--version'],text=True).strip();assert '4.35.0' in version and 'Release' in version
old=read(root/'ARTIFACTS.json');oldmods=set(read(root/'build/VERIFICATION.json')['current_successful_receipts'])
for d in old['files']:assert sha(work/d['path'])==d['sha256'],d['path']
for fn in ['TARGET_FREEZE.json','CONTINUATION_TARGET_FREEZE.json','CONTINUATION_RAW_TARGET_FREEZE.json','CONTINUATION_AD_TARGET_FREEZE.json']:
 f=read(root/fn);p=pathlib.Path(f['target_receipt']);d=read(p)
 assert d['exit_code']==0 and sha(p)==f['target_receipt_sha256']
 assert sha(pathlib.Path(f['source']))==f['source_sha256']==d['source_sha256']
 assert d['finished_at']<f['frozen_at'] and f['desired_success_inputs']==[]
f=read(root/'CONTINUATION_TARGET_FREEZE.json')
success={};attempts=[];fails=[]
for p in sorted((root/'build').glob('*.json')):
 d=read(p)
 if 'command' not in d:continue
 assert d['command'][0]==str(lean) and '-DautoImplicit=false' in d['command'] and '-DmaxHeartbeats=8000000' in d['command']
 assert d['source_sha256']==d['source_sha256_after']==d['source_snapshot_sha256']==sha(pathlib.Path(d['source_snapshot']))
 assert sha(pathlib.Path(d['log_path']))==d['log_sha256'] and sha(root/'environment/environment.json')==d['environment_sha256']
 assert pathlib.Path(d['command'][4])==root/'source'/(d['module']+'.lean') and pathlib.Path(d['command'][-1])==root/'objects'/(d['module']+'.olean')
 if d['module'] not in oldmods|{'OriginalCutInverseTarget'}:assert d['started_at']>f['frozen_at']
 attempts.append(str(p))
 if d['exit_code']:fails.append(str(p));continue
 if sha(root/'source'/(d['module']+'.lean'))==d['source_sha256']:
  assert sha(pathlib.Path(d['olean_path']))==d['olean_sha256']
  assert d['timeout_seconds']==240 and d['rss_bound_verified'] and d['peak_rss_bytes']<=d['rss_bound_bytes']==6*1024**3
  success[d['module']]={'receipt':str(p),'receipt_sha256':sha(p),'source_sha256':d['source_sha256'],'olean_sha256':d['olean_sha256']}
mods={p.stem for p in (root/'source').glob('*.lean')};assert mods==set(success),mods-set(success)
for fn,m in [('CONTINUATION_RAW_TARGET_FREEZE.json','OriginalCutFullConsumers'),('CONTINUATION_AD_TARGET_FREEZE.json','OriginalCutADConsumer')]:
 f=read(root/fn)
 for p in (root/'build').glob(m+'-*.json'):assert read(p)['started_at']>f['frozen_at']
log=pathlib.Path(read(pathlib.Path(success['OriginalCutCompletionAudit']['receipt']))['log_path']).read_text()
counts={m:int(n) for m,n in re.findall(r'^MODULE\t([^\t]+)\t(\d+)$',log,re.M)};assert set(counts)==mods and all(counts.values())
total=int(re.search(r'^COUNT\t(\d+)$',log,re.M).group(1));assert total==sum(counts.values())
records=[line.split('\t') for line in log.splitlines() if line.startswith(('AUDIT\t','AUDIT_CURRENT\t'))];assert len(records)==total
required=['actualOriginalCutPresentationTarget_holds','expanded_original_full_cut_consumer','expanded_original_AD_full_cut_consumer','coverParameter_quotient','parameter_to_cut_continuous','parameter_to_cut_respects','global_to_cut_continuous','global_to_cut_left_inverse','global_to_cut_right_inverse','actualCutHomeomorph']
for n in required:assert any('Poincare4D.ActualPlumbingCutPresentation.'+n+'\t' in line for line in log.splitlines()),n
for marker in ['ORIGINAL_CUT_ALL_OWNED_PRIVATE_GENERATED_STD3_SAFETY_PASS','ORIGINAL_CUT_EXACT_FULL_HOMEOMORPHISM_TARGET_PROVED','ORIGINAL_CUT_LITERAL_RAW_AND_ORIGINAL_AD_FULL_CONSUMERS_PASS','ORIGINAL_CUT_STANDARD_SIGNED_PORT_MARKED_COMPARISON_OPEN']:assert marker in log
assert 'sorryAx' not in log
raw=(root/'source/OriginalCutFullConsumers.lean').read_text();ad=(root/'source/OriginalCutADConsumer.lean').read_text()
assert raw.count('ActualGlobalPlumbingPasting.exact_old_full_raw_target_holds')==1
assert ad.count('ActualGlobalPlumbingPasting.originalADPlumbingTarget_holds')==1
# Verify exact unchanged original target and each additional original-input supplier.
assert (root/'source/OriginalCutInverseTarget.lean').read_text().count('actualOriginalCutPresentationTarget')==1
pins=[]
for supplier,m in [(work/'research/git_codex/actual_global_plumbing_pasting','PlumbingPastingUniform'),(work/'research/git_codex/actual_global_plumbing_pasting','PlumbingPastingOriginalTarget'),(work/'research/git_codex/actual_global_plumbing_pasting','PlumbingPastingOriginalConsumer'),(work/'research/git_codex/actual_global_plumbing_compatibility','GlobalPlumbingTarget')]:
 sp=supplier/'source'/(m+'.lean');obj=next(pathlib.Path(b)/(m+'.olean') for b in e['LEAN_PATH'].split(':') if (pathlib.Path(b)/(m+'.olean')).is_file())
 matches=[]
 for p in sorted((supplier/'build').glob(m+'-*.json')):
  d=read(p)
  if d.get('exit_code')==0 and d.get('source_sha256')==sha(sp):
   if d.get('olean_sha256'):assert sha(obj)==d['olean_sha256']
   matches.append({'path':str(p),'sha256':sha(p)})
 assert matches,m
 pins.append({'module':m,'source':{'path':str(sp),'sha256':sha(sp)},'selected_object':{'path':str(obj),'sha256':sha(obj)},'matching_success_receipts':matches})
v={'status':'PASS','verified_at':datetime.datetime.now(datetime.timezone.utc).isoformat(),'verifier_sha256':sha(pathlib.Path(__file__)),'official_compiler':{'path':str(lean),'sha256':sha(lean),'version':version},'current_successful_receipts':success,'compiler_attempts_checked':len(attempts),'failure_receipts':fails,'owned_module_count':len(mods),'owned_declaration_count':total,'module_counts':counts,'private_declaration_count':sum(x[-3]=='true' for x in records),'internal_detail_declaration_count':sum(x[-2]=='true' for x in records),'predecessor_entries_preserved':len(old['files']),'predecessor_manifest_sha256':sha(root/'ARTIFACTS.json'),'predecessor_verification_sha256':sha(root/'build/VERIFICATION.json'),'additional_named_API_bindings':pins,'max_peak_rss_bytes':max(read(pathlib.Path(x['receipt']))['peak_rss_bytes'] for x in success.values()),'rss_bound_bytes':6*1024**3,'live_rss_cap_enforced':False,'resource_limitation':'Unchanged working post-exit Darwin getrusage RSS check <=6GiB and enforced 240s wall timeout; live RSS limit remains unavailable','exact_full_frozen_target':'PROVED','literal_raw_dSP_consumer':'PROVED','literal_original_AD_consumer':'PROVED','actual_continuous_inverse':'CONSTRUCTED_AND_PROVED','extra_Hausdorff_quotient_assumption':False,'remaining_gap_for_frozen_target':None,'desired_success_inputs':[],'remaining_DAG':['actual relative source/port/whole outer marking comparison to standardized FiniteKinkPlumbing.Space sign','actual orientation compatibility of independent left/right signs','relative port straightening with appropriate compact support','framing-zero and embedded/framed Whitney disk/DET','geometric move/cancellation, proper assembly/product and original theorem'],'no_git_used':True,'no_new_models':True,'no_foreign_writes':True,'new_commit_sha':None}
(root/'build/CONTINUATION_VERIFICATION.json').write_text(json.dumps(v,indent=2)+'\n');print(json.dumps({k:v[k] for k in ['status','compiler_attempts_checked','owned_module_count','owned_declaration_count','private_declaration_count','internal_detail_declaration_count','max_peak_rss_bytes','exact_full_frozen_target','literal_original_AD_consumer']},indent=2))
