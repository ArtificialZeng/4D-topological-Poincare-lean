#!/usr/bin/env python3
"""Verify current full construction and preserved ALL89 predecessor, without rewriting it."""
import datetime,hashlib,json,pathlib,re,subprocess
root=pathlib.Path(__file__).resolve().parent.parent
work=root.parents[2]
sha=lambda p:hashlib.sha256(p.read_bytes()).hexdigest()
read=lambda p:json.loads(p.read_text())
old=read(root/'ARTIFACTS.json')
preserved=[]
for item in old['files']:
 p=work/item['path']
 assert p.is_file() and sha(p)==item['sha256'],str(p)
 preserved.append(str(p))
lean=pathlib.Path(read(root/'environment/environment.json')['lean'])
assert sha(lean)=='d1d9c26a539f54fe839d2aa7760bf1ac1dd76a30b26e2c9684bebf2900038fcf'
version=subprocess.check_output([str(lean),'--version'],text=True).strip()
assert '4.35.0' in version and 'Release' in version
configs={sha(p):p for p in (root/'environment').glob('*.json')}
success={};attempts=[];failures=[]
for p in sorted((root/'build').glob('*.json')):
 d=read(p)
 if 'command' not in d:continue
 assert d['command'][0]==str(lean)
 assert '-DautoImplicit=false' in d['command'] and '-DmaxHeartbeats=8000000' in d['command']
 assert d['source_sha256']==d['source_sha256_after']==sha(pathlib.Path(d['source_snapshot']))==d['source_snapshot_sha256']
 assert sha(pathlib.Path(d['log_path']))==d['log_sha256']
 assert d['environment_sha256'] in configs,d['environment_sha256']
 assert pathlib.Path(d['command'][4])==root/'source'/(d['module']+'.lean')
 assert pathlib.Path(d['command'][-1])==root/'objects'/(d['module']+'.olean')
 attempts.append(str(p))
 if d['exit_code']:
  failures.append(str(p));continue
 source=root/'source'/(d['module']+'.lean')
 if sha(source)==d['source_sha256']:
  assert sha(pathlib.Path(d['olean_path']))==d['olean_sha256']
  success[d['module']]={'receipt':str(p),'receipt_sha256':sha(p),'source_sha256':d['source_sha256'],'olean_sha256':d['olean_sha256']}
mods={p.stem for p in (root/'source').glob('*.lean')}
assert mods==set(success),(mods-set(success))
for name in ['CONTINUATION_TARGET_FREEZE.json','CONTINUATION_RAW_FREEZE.json','CONTINUATION_ORIGINAL_FREEZE.json']:
 f=read(root/name);p=pathlib.Path(f['source']);d=read(pathlib.Path(f['receipt']))
 assert d['exit_code']==0 and sha(p)==d['source_sha256']==f.get('sha256',f.get('source_sha256'))
 if 'receipt_sha256' in f:assert sha(pathlib.Path(f['receipt']))==f['receipt_sha256']
f=read(root/'CONTINUATION_TARGET_FREEZE.json');fr=read(pathlib.Path(f['receipt']))
for m in ['PlumbingPastingTranslated','PlumbingPastingAssembly','PlumbingPastingUniform']:
 for p in (root/'build').glob(m+'-*.json'):
  assert read(p)['started_at']>f['timestamp']>fr['finished_at']
for name,m in [('CONTINUATION_RAW_FREEZE.json','PlumbingPastingFinalConsumers'),('CONTINUATION_ORIGINAL_FREEZE.json','PlumbingPastingOriginalConsumer')]:
 f=read(root/name)
 for p in (root/'build').glob(m+'-*.json'):assert read(p)['started_at']>f['frozen_at']
log=pathlib.Path(read(pathlib.Path(success['PlumbingPastingAuditFinal']['receipt']))['log_path']).read_text()
counts={m:int(n) for m,n in re.findall(r'^MODULE\t([^\t]+)\t(\d+)$',log,re.M)}
assert set(counts)==mods and all(counts.values())
total=int(re.search(r'^COUNT\t(\d+)$',log,re.M).group(1));assert total==sum(counts.values())
records=[line.split('\t') for line in log.splitlines() if line.startswith(('AUDIT\t','AUDIT_CURRENT\t'))]
assert len(records)==total
required=['exact_old_full_raw_target_holds','expanded_original_raw_plumbing_consumer','expanded_original_AD_plumbing_consumer','complete_actual_assembly','assemble_actual_family','SupportedBranchPiece.toOriginal']
for n in required:assert any('Poincare4D.ActualGlobalPlumbingPasting.'+n+'\t' in line for line in log.splitlines()),n
for marker in ['PLUMBING_PASTING_ALL_OWNED_PRIVATE_GENERATED_STD3_SAFETY_PASS','PLUMBING_PASTING_EXACT_RAW_AND_ORIGINAL_AD_CONSUMERS_PASS','PLUMBING_PASTING_EXACT_OLD_FULL_RAW_TARGET_PROVED']:assert marker in log
assert 'sorryAx' not in log
# Recheck every pre-existing selected supplier binding; no dependency rebuild.
bindings=read(root/'environment/supplier_bindings.json')
for s in bindings['suppliers']:
 for k in ['source','selected_object']:
  item=s[k];assert sha(pathlib.Path(item['path']))==item['sha256']
# Pin the original A/D supplier actually loaded by the continuation.
e=read(root/'environment/continuation.json');paths=e['LEAN_PATH'].split(':');newbindings=[]
for m in ['SameRichTarget','SameRichMain','SameRichConsumers']:
 supplier=work/'research/git_codex/same_rich_collar_generic_disk'
 source=supplier/'source'/(m+'.lean')
 obj=next(pathlib.Path(b)/(m+'.olean') for b in paths if (pathlib.Path(b)/(m+'.olean')).is_file())
 assert obj==supplier/'objects'/(m+'.olean')
 receipts=[]
 for p in sorted((supplier/'build').glob(m+'-*.json')):
  d=read(p)
  if d.get('exit_code')==0 and d.get('source_sha256')==sha(source):
   assert d['olean_sha256']==sha(obj)
   assert sha(pathlib.Path(d['log_path']))==d['log_sha256']
   receipts.append({'path':str(p),'sha256':sha(p)})
 assert receipts
 newbindings.append({'module':m,'source':{'path':str(source),'sha256':sha(source)},'selected_object':{'path':str(obj),'sha256':sha(obj)},'matching_success_receipts':receipts})
metadata=[]
for p in (root/'build').glob('METADATA_FAILURE-*.json'):
 d=read(p);assert sha(pathlib.Path(d['source_snapshot']))==d['source_snapshot_sha256'];assert sha(pathlib.Path(d['log_path']))==d['log_sha256'];metadata.append(str(p))
v={'status':'PASS','verified_at':datetime.datetime.now(datetime.timezone.utc).isoformat(),'verifier_sha256':sha(pathlib.Path(__file__)),'official_compiler':{'path':str(lean),'sha256':sha(lean),'version_output':version},'preserved_predecessor_manifest_entries':len(preserved),'predecessor_manifest_sha256':sha(root/'ARTIFACTS.json'),'current_successful_receipts':success,'compiler_attempts_checked':len(attempts),'failure_receipts':failures,'metadata_failure_receipts':metadata,'owned_module_count':len(mods),'owned_declaration_count':total,'module_counts':counts,'private_declaration_count':sum(x[-3]=='true' for x in records),'internal_detail_declaration_count':sum(x[-2]=='true' for x in records),'exact_consumers':required,'preexisting_supplier_count':len(bindings['suppliers']),'additional_actual_supplier_bindings':newbindings,'exact_old_full_raw_target':'PROVED','expanded_original_AD_consumer':'PROVED','desired_success_inputs':[],'remaining_gap_for_frozen_target':None,'remaining_geometric_DAG':['original framing-zero obstruction','embedded/framed disk and DET','geometric Whitney move/cancellation','proper assembly/product','original theorem'],'no_git_used':True,'no_new_models':True,'no_foreign_writes':True,'new_commit_sha':None}
(root/'build/CONTINUATION_VERIFICATION.json').write_text(json.dumps(v,indent=2)+'\n')
print(json.dumps({k:v[k] for k in ['status','compiler_attempts_checked','preserved_predecessor_manifest_entries','owned_module_count','owned_declaration_count','private_declaration_count','internal_detail_declaration_count','exact_old_full_raw_target','expanded_original_AD_consumer']},indent=2))
