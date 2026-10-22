#!/usr/bin/env python3
"""Source-bound SAME-scope completion verification; preserve the ALL63 packet."""
import datetime, hashlib, json, pathlib, re
root=pathlib.Path(__file__).resolve().parent.parent
sha=lambda p:hashlib.sha256(p.read_bytes()).hexdigest()
read=lambda p:json.loads(p.read_text())
def seal(p,v):
 b=json.dumps(v,indent=2)+'\n'
 if p.exists():assert p.read_text()==b,('immutable seal mismatch',str(p))
 else:p.write_text(b)
prior=root/'provenance/prior_ALL63_handoff'
assert sha(prior/'MANIFEST.json')=='80e5bfdbf3cbca8efe39e7c7b579d6b7232703e466f9bc037c97f43f07b8ca6a'
# Map only the current narrative/DAG to their preserved previous versions.
for x in read(prior/'MANIFEST.json')['artifacts']:
 p=pathlib.Path(x['path'])
 if p in [root/'REPORT.md',root/'REMAINING_DAG.json']:p=prior/p.name
 assert sha(p)==x['sha256'],('changed prior sealed artifact',str(p))
freeze=read(root/'TARGET_FREEZE.json');target=root/'source/NativeOrientationTarget.lean'
assert sha(target)==freeze['source_sha256']=='8763b48f4bd5976883f52e09381ff50bbcfd80d92a91e747f556ff4347c6383c'
assert sha(pathlib.Path(freeze['receipt']))==freeze['receipt_sha256']
assert read(pathlib.Path(freeze['receipt']))['exit_code']==0
cfg=read(root/'environment/environment.json')
attempts=[];selected=[];by_module={}
for p in sorted((root/'build').glob('*.json')):
 r=read(p)
 for k,h in [('source_snapshot','source_snapshot_sha256'),('log_path','log_sha256'),('environment_snapshot','environment_sha256')]:assert sha(pathlib.Path(r[k]))==r[h],(p,k)
 assert r['source_sha256']==r['source_sha256_after']==r['source_snapshot_sha256']
 assert r['environment_sha256']==r['environment_sha256_after']==sha(root/'environment/environment.json')
 assert r['wrapper_sha256']==sha(root/'environment/build.py')
 assert r['command'][0]==cfg['lean'] and '-DmaxHeartbeats=8000000' in r['command']
 assert r['cwd']==str(root)
 e=read(pathlib.Path(r['environment_snapshot']))
 assert e['watchdog']['timeout_seconds']==240 and e['watchdog']['rss_limit_bytes']==5*1024**3
 attempts.append(dict(receipt=str(p),sha256=sha(p),module=r['module'],exit_code=r['exit_code'],watchdog_reason=r['watchdog_reason'],source_sha256=r['source_sha256'],log_sha256=r['log_sha256'],warnings=pathlib.Path(r['log_path']).read_text().count(': warning:'),peak_rss_bytes=r['peak_rss_bytes']))
for s in sorted((root/'source').glob('*.lean')):
 assert not re.search(r'\b(sorry|admit|sorryAx)\b',s.read_text()),s
 candidates=[(p,read(p)) for p in (root/'build').glob(s.stem+'-*.json')]
 p,r=max(((p,r) for p,r in candidates if r['exit_code']==0 and r['source_sha256']==sha(s)),key=lambda x:x[0].name)
 assert sha(pathlib.Path(r['olean_path']))==r['olean_sha256'] and not r['watchdog_reason']
 warnings=pathlib.Path(r['log_path']).read_text().count(': warning:')
 assert warnings==(2 if s.stem=='NativeOrientationTarget' else 0),(p,warnings)
 x=dict(module=s.stem,source=str(s),source_sha256=sha(s),receipt=str(p),receipt_sha256=sha(p),olean=r['olean_path'],olean_sha256=r['olean_sha256'],log=r['log_path'],log_sha256=r['log_sha256'],warning_count=warnings)
 selected.append(x);by_module[s.stem]=(x,r)
for m,(x,r) in by_module.items():
 for parent in re.findall(r'^import (\w+)$',pathlib.Path(x['source']).read_text(),re.M):
  if parent in by_module:assert by_module[parent][1]['finished_at']<r['started_at'],(m,parent)
raw=target.read_text().split('def nativeEndpointOrientationConstancyTarget : Prop :=\n',1)[1].split('\n#print axioms standardNativeOrientation',1)[0].rstrip()
consumer=(root/'source/NativeEndpointOrientationRawConsumer.lean').read_text().split('theorem exact_raw_native_endpoint_orientation :\n',1)[1].split(' :=\n',1)[0]
assert raw==consumer
main=(root/'source/NativeEndpointOrientationMain.lean').read_text()
assert 'nativeEndpointOrientationConstancyTarget_holds :\n    nativeEndpointOrientationConstancyTarget := by' in main
assert 'auxiliary_orientation_sign_locallyConstant oX E' in main
assert 'corrected_endpoint_eq_auxiliary_sign oX E' in main
assert 'corrected_endpoint_coefficient_conversion oX E' in main
for name in ['CHECKPOINT1.json','CHECKPOINT2.json']:
 assert sha(root/name)==sha(prior/name) if (prior/name).exists() else True
assert read(root/'CHECKPOINT2.json')['all_owned_count']==63
assert not read(root/'CHECKPOINT2.json')['full_constancy_target_proved']
for x in read(root/'CHECKPOINT1.json')['modules']:
 assert sha(root/'checkpoint1_objects'/(x['module']+'.olean'))==x['olean_sha256']
for x in read(root/'CHECKPOINT3_AUTHOR_COMPILED_FRAME.json')['modules']:
 assert sha(pathlib.Path(x['receipt']))==x['receipt_sha256']
 assert sha(root/'objects'/(x['module']+'.olean'))==x['olean_sha256']
gate,gr=by_module['AuditEndpointOrientationCompletion'];log=pathlib.Path(gate['log']).read_text()
marker='ACTUAL_NATIVE_ENDPOINT_ORIENTATION_FULL_FROZEN_TARGET_ALL_OWNED_STD3_SAFETY_PASS'
assert marker in log and 'FULL_FROZEN_ENDPOINT_CONSTANCY_AND_COMMON_CHI_CONVERSION_PROVED_NO_SUCCESS_PREMISE_ADDED' in log
counts={m:int(n) for m,n in re.findall(r'^MODULE\t(\S+)\t(\d+)$',log,re.M)}
rows=re.findall(r'^AUDIT\t[^\n]+$',log,re.M);total=int(re.search(r'^COUNT\t(\d+)$',log,re.M)[1])
assert total==sum(counts.values())==len(rows) and set(counts)==set(by_module)
for x,r in by_module.values():assert r['finished_at']<=gr['finished_at']
for x in read(root/'provenance/DIRECT_SUPPLIERS.json'):
 for k in ['source','olean']:assert sha(pathlib.Path(x[k]))==x[k+'_sha256']
 resolved=next(pathlib.Path(d)/(x['module']+'.olean') for d in cfg['LEAN_PATH'].split(':') if (pathlib.Path(d)/(x['module']+'.olean')).exists())
 assert sha(resolved)==x['olean_sha256']
 if 'receipt' in x:
  for k in ['receipt','log']:assert sha(pathlib.Path(x[k]))==x[k+'_sha256']
  rr=read(pathlib.Path(x['receipt']));assert rr['exit_code']==0 and rr['source_sha256']==x['source_sha256'] and rr['olean_sha256']==x['olean_sha256']
for x in read(root/'provenance/CONTINUATION_ORIENTATION_API_USAGE.json'):
 for k in ['source','olean']:assert sha(pathlib.Path(x[k]))==x[k+'_sha256']
for x in read(root/'provenance/CONTINUATION_DIRECT_API_PINS.json'):
 for k in ['source','olean']:assert sha(pathlib.Path(x[k]))==x[k+'_sha256']
compiler=read(root/'provenance/COMPILER_CHECK.json')
assert compiler['exit_code']==0 and 'version 4.35.0,' in compiler['version'] and 'Release' in compiler['version']
assert sha(pathlib.Path(cfg['lean']))==compiler['sha256']
start=read(root/'provenance/CONTINUATION_START.json');timing=read(root/'provenance/CONTINUATION_DELIVERY_TIME.json')
assert datetime.datetime.fromisoformat(gr['finished_at'])<datetime.datetime.fromisoformat(start['deadline'].replace('Z','+00:00'))
assert datetime.datetime.fromisoformat(timing['prepared_at'])<datetime.datetime.fromisoformat(start['deadline'].replace('Z','+00:00'))
remaining=read(root/'REMAINING_DAG.json');assert remaining['full_raw_target_proved'] and remaining['pending_in_this_target']==[]
failed=[a for a in attempts if a['exit_code']!=0]
assert len(attempts)>=19
prior_attempts=read(prior/'BUILD_ACCOUNTING.json')['attempts']
assert all(x in attempts for x in prior_attempts)
seal(root/'CUMULATIVE_BUILD_ACCOUNTING.json',dict(attempts=attempts,attempt_count=len(attempts),successful_attempts=len(attempts)-len(failed),failed_attempts=len(failed),watchdog_kills=[a for a in attempts if a['watchdog_reason']],peak_rss_bytes=max(a['peak_rss_bytes'] for a in attempts),prior_attempt_count=19,proof_and_gate_warning_count=0,inherited_frozen_target_warning_count=2))
seal(root/'CHECKPOINT4_FULL_TARGET.json',dict(status=marker,full_constancy_target_proved=True,all_owned_count=total,module_counts=counts,modules=selected,gate=gate))
local_only=lambda p:any(part.endswith('objects') for part in p.relative_to(root).parts)
future={'CONTINUATION_HOST_COMMIT_FILES.json','CONTINUATION_RECEIPT.json','CONTINUATION_MANIFEST.json'}
files=sorted({str(p.relative_to(root)) for p in root.rglob('*') if p.is_file() and not local_only(p)}|future)
seal(root/'CONTINUATION_HOST_COMMIT_FILES.json',dict(scope=str(root),paths=files,files=[dict(path=f,sha256=sha(root/f),bytes=(root/f).stat().st_size) for f in files if f not in future],excluded=['objects/','checkpoint1_objects/'],host_is_commit_owner=True,author_git_used=False,author_commit_sha=None,hash_self_reference_exclusions=sorted(future)))
receipt=dict(task='CX-CODEX2-NATIVE-ENDPOINT-ORIENTATION/SAME_SCOPE_CONTINUATION',contract=start['integration_contract'],prior_host_commit=start['prior_host_commit'],status=marker,full_raw_constancy_target_proved=True,common_chi_conversion_proved=True,actual_normal_total_continuity_proved=True,actual_preferred_chart_four_frame_operator_continuity_proved=True,actual_auxiliary_orientation_sign_local_constancy_on_Icc_proved=True,preconnected_endpoint_equality_proved=True,expanded_frozen_raw_consumer_proved=True,successful_frame_or_constancy_premise_added=False,left_arc_kappa_all_times_constancy_claim=False,untransported_native_coordinate_continuity_claim=False,normalBallValueDerivative_identity_assumed=False,Boundaryless_ambient_assumed=False,target_freeze=freeze,all_owned_declarations=total,module_counts=counts,private_generated_included=True,private_present=sum(x.split('\t')[2]=='true' for x in rows),generated_present=sum(x.split('\t')[3]=='true' for x in rows),allowed_axioms=['propext','Classical.choice','Quot.sound'],rejected=['sorryAx','owned axiom','unsafe','partial','implementedBy'],proof_and_gate_warning_count=0,inherited_frozen_target_warning_count=2,compiler=compiler,selected_builds=selected,preserved_failed_builds=failed,gate=gate,prior_manifest_sha256=sha(prior/'MANIFEST.json'),checkpoint4_sha256=sha(root/'CHECKPOINT4_FULL_TARGET.json'),per_build_limits=dict(seconds=240,heartbeats=8000000,RSS_bytes=5*1024**3),bounded_continuation_seconds=start['bounded_task_seconds'],timing=timing,remaining_dag_sha256=sha(root/'REMAINING_DAG.json'),host_commit_files_sha256=sha(root/'CONTINUATION_HOST_COMMIT_FILES.json'),git_used=False,models_dispatched=False,foreign_writes=False,previous_scope_sources_rewritten=False,dependencies_rebuilt=False,full_bank_scan=False,UI_used=False,pushed=False,network_account_billing_changes=False)
seal(root/'CONTINUATION_RECEIPT.json',receipt)
seal(root/'CONTINUATION_MANIFEST.json',dict(status=marker,scope=str(root),artifacts=[dict(path=str(p),sha256=sha(p),bytes=p.stat().st_size) for p in sorted(root.rglob('*')) if p.is_file() and not local_only(p) and p!=root/'CONTINUATION_MANIFEST.json']))
assert set(files)=={str(p.relative_to(root)) for p in root.rglob('*') if p.is_file() and not local_only(p)}
print('PASS full unchanged endpoint orientation target and literal raw consumer; ALL'+str(total)+' std3/safety; '+str(len(selected))+' modules; cumulative attempts '+str(len(attempts))+', failures '+str(len(failed)))
print('No remaining input in this frozen target. Original sheet-germ/label comparisons and downstream global topology remain separate obligations.')
