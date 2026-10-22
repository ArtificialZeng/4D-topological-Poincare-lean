#!/usr/bin/env python3
"""Verify a genuine partial proof packet without claiming the frozen constancy target."""
import hashlib,json,pathlib,re
root=pathlib.Path(__file__).resolve().parent.parent
sha=lambda p:hashlib.sha256(p.read_bytes()).hexdigest()
read=lambda p:json.loads(p.read_text())
def seal(p,v):
 b=json.dumps(v,indent=2)+'\n'
 if p.exists():assert p.read_text()==b,('immutable seal mismatch',str(p))
 else:
  with p.open('x') as f:f.write(b)
expected='8763b48f4bd5976883f52e09381ff50bbcfd80d92a91e747f556ff4347c6383c'
freeze=read(root/'TARGET_FREEZE.json');target=root/'source/NativeOrientationTarget.lean'
spec=pathlib.Path('/Users/zeng/Lean4D-worktrees/codex-desk/research/git_codex/actual_native_orientation_next_spec/source/NativeOrientationTarget.lean')
assert sha(target)==sha(spec)==freeze['source_sha256']==expected
assert sha(pathlib.Path(freeze['receipt']))==freeze['receipt_sha256']
fr=read(pathlib.Path(freeze['receipt']));assert fr['exit_code']==0
assert fr['finished_at']<freeze['frozen_at']<read(root/'build/ActualSecondTubeFrame-001.json')['started_at']
cfg=read(root/'environment/environment.json');assert cfg['LEAN_PATH'].split(':')[0]==str(root/'objects')
assert cfg['scope']==str(root)
selected=[];by_module={};attempts=[]
for p in sorted((root/'build').glob('*.json')):
 r=read(p)
 for k,h in [('source_snapshot','source_snapshot_sha256'),('log_path','log_sha256'),('environment_snapshot','environment_sha256')]:assert sha(pathlib.Path(r[k]))==r[h],(p,k)
 assert r['source_sha256']==r['source_sha256_after']==r['source_snapshot_sha256']
 assert r['environment_sha256']==r['environment_sha256_after']==sha(root/'environment/environment.json')
 assert r['wrapper_sha256']==sha(root/'environment/build.py')
 assert r['command'][0]==cfg['lean'] and '-DmaxHeartbeats=8000000' in r['command']
 assert r['cwd']==str(root)
 e=read(pathlib.Path(r['environment_snapshot']));assert e['watchdog']['timeout_seconds']==240 and e['watchdog']['rss_limit_bytes']==5*1024**3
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
# The consumer repeats the actual original full telescope and the proved partial conclusion.
main=(root/'source/NativeOrientationCheckpoint.lean').read_text().split('theorem actual_original_endpoint_orientation_checkpoint :\n',1)[1].split(' := by\n',1)[0]
raw=(root/'source/NativeOrientationConsumer.lean').read_text().split('theorem exact_raw_original_endpoint_orientation_checkpoint :\n',1)[1].split(' :=\n',1)[0]
assert main==raw
prefix=target.read_text().split('def nativeEndpointOrientationConstancyTarget : Prop :=\n',1)[1].split('    correctedEndpointFactor oX E 0 = correctedEndpointFactor oX E 1',1)[0]
assert main.startswith(prefix)
assert 'correctedEndpointFactor oX E t * orientedEndpointCoefficient oX E t' in main
assert 'correctedEndpointFactor oX E 0 * orientedEndpointCoefficient oX E t' not in main
for s in (root/'source').glob('*.lean'):
 assert 'theorem nativeEndpointOrientationConstancyTarget_holds' not in s.read_text()
 assert 'axiom ' not in s.read_text()
cp=read(root/'CHECKPOINT1.json');assert cp['all_owned_count']==47 and not cp['full_constancy_target_proved']
for x in cp['modules']:
 assert sha(root/'checkpoint1_objects'/(x['module']+'.olean'))==x['olean_sha256']
 assert sha(pathlib.Path(x['receipt']))==x['receipt_sha256']
assert read(root/'build/AuditEndpointFrameCP1-002.json')['finished_at']<read(root/'build/NativeFrameOrientationAlgebra-001.json')['started_at']
gate,gr=by_module['AuditEndpointOrientationFinal'];log=pathlib.Path(gate['log']).read_text()
marker='ACTUAL_NATIVE_ENDPOINT_FRAME_IDENTIFICATION_AND_POINTWISE_CONVERSION_PARTIAL_ALL_OWNED_STD3_SAFETY_PASS'
assert marker in log and 'FULL_FROZEN_ENDPOINT_CONSTANCY_AND_COMMON_CHI_CONVERSION_REMAIN_OPEN_NO_SUCCESS_PREMISE_ADDED' in log
counts={m:int(n) for m,n in re.findall(r'^MODULE\t(\S+)\t(\d+)$',log,re.M)}
rows=re.findall(r'^AUDIT\t[^\n]+$',log,re.M);total=int(re.search(r'^COUNT\t(\d+)$',log,re.M)[1])
assert total==sum(counts.values())==len(rows) and set(counts)==set(by_module)
for x,r in by_module.values():assert r['finished_at']<=gr['finished_at']
suppliers=read(root/'provenance/DIRECT_SUPPLIERS.json');assert len(suppliers)==8
for x in suppliers:
 for k in ['source','olean']:assert sha(pathlib.Path(x[k]))==x[k+'_sha256']
 assert sha(root/'provenance'/(x['module']+'.source.lean.txt'))==x['source_sha256']
 resolved=next(pathlib.Path(d)/(x['module']+'.olean') for d in cfg['LEAN_PATH'].split(':') if (pathlib.Path(d)/(x['module']+'.olean')).exists())
 assert sha(resolved)==x['olean_sha256']
 if 'receipt' in x:
  for k in ['receipt','log']:assert sha(pathlib.Path(x[k]))==x[k+'_sha256']
  rr=read(pathlib.Path(x['receipt']));assert rr['exit_code']==0 and rr['source_sha256']==x['source_sha256'] and rr['olean_sha256']==x['olean_sha256']
  for k,suf in [('receipt','.receipt.json'),('log','.log')]:assert sha(root/'provenance'/(x['module']+suf))==x[k+'_sha256']
for x in read(root/'provenance/SPEC_SOURCE_PINS.json')['pins']:
 if 'source' in x:assert sha(pathlib.Path(x['source']))==x['source_sha256']
for x in read(root/'provenance/READ_ONLY_ORIENTATION_APIS.json'):
 for k in ['source','olean']:assert sha(pathlib.Path(x[k]))==x[k+'_sha256']
compiler=read(root/'provenance/COMPILER_CHECK.json');assert compiler['exit_code']==0 and 'version 4.35.0,' in compiler['version'] and 'Release' in compiler['version']
assert sha(pathlib.Path(cfg['lean']))==compiler['sha256']
start=read(root/'provenance/START.json');timing=read(root/'provenance/DELIVERY_TIME.json');assert gr['finished_at']<start['deadline'] and timing['prepared_at']<start['deadline']
remaining=read(root/'REMAINING_DAG.json');assert not remaining['full_raw_target_proved'] and remaining['local_contract']=='PARTIAL_GENUINE_GEOMETRIC_CHECKPOINT'
seal(root/'CHECKPOINT2.json',dict(status=marker,full_constancy_target_proved=False,all_owned_count=total,module_counts=counts,modules=selected,gate=gate))
failed=[a for a in attempts if a['exit_code']!=0]
seal(root/'BUILD_ACCOUNTING.json',dict(attempts=attempts,attempt_count=len(attempts),successful_attempts=len(attempts)-len(failed),failed_attempts=len(failed),watchdog_kills=[a for a in attempts if a['watchdog_reason']],peak_rss_bytes=max(a['peak_rss_bytes'] for a in attempts),proof_and_gate_warning_count=0,inherited_frozen_target_warning_count=2))
local_only=lambda p:any(part.endswith('objects') for part in p.relative_to(root).parts)
future={'HOST_COMMIT_FILES.json','RECEIPT.json','MANIFEST.json'}
files=sorted({str(p.relative_to(root)) for p in root.rglob('*') if p.is_file() and not local_only(p)}|future)
seal(root/'HOST_COMMIT_FILES.json',dict(scope=str(root),paths=files,files=[dict(path=f,sha256=sha(root/f),bytes=(root/f).stat().st_size) for f in files if f not in future],excluded=['objects/','checkpoint1_objects/'],host_is_commit_owner=True,author_git_used=False,author_commit_sha=None,hash_self_reference_exclusions=sorted(future)))
receipt=dict(task='CX-CODEX2-NATIVE-ENDPOINT-ORIENTATION',contract=start['contract'],status=marker,full_raw_constancy_target_proved=False,common_chi_conversion_proved=False,actual_second_tube_frame_constructed=True,true_normal_ball_inclusion_derivative_inverse_used=True,actual_normal_reading_identity_and_sphere_columns_proved=True,endpoint_only_block_determinant_and_kappa_comparison_proved=True,genuine_ambient_orientation_frame_comparison_at_endpoints_proved=True,actual_native_total_velocity_and_cross_column_continuity_proved=True,own_endpoint_factor_square_one_and_conversion_proved=True,expanded_original_raw_checkpoint_consumer_proved=True,successful_frame_or_constancy_premise_added=False,left_arc_kappa_all_times_constancy_claim=False,untransported_native_coordinate_continuity_claim=False,normalBallValueDerivative_identity_assumed=False,Boundaryless_ambient_assumed=False,full_theorem_claim=False,target_freeze=freeze,all_owned_declarations=total,module_counts=counts,private_generated_included=True,private_present=sum(x.split('\t')[2]=='true' for x in rows),generated_present=sum(x.split('\t')[3]=='true' for x in rows),allowed_axioms=['propext','Classical.choice','Quot.sound'],rejected=['sorryAx','owned axiom','unsafe','partial','implementedBy'],proof_and_gate_warning_count=0,inherited_frozen_target_warning_count=2,compiler=compiler,selected_builds=selected,preserved_failed_builds=failed,gate=gate,checkpoint1_sha256=sha(root/'CHECKPOINT1.json'),checkpoint2_sha256=sha(root/'CHECKPOINT2.json'),suppliers= suppliers,per_build_limits=dict(seconds=240,heartbeats=8000000,RSS_bytes=5*1024**3),bounded_task_seconds=start['bounded_task_seconds'],timing=timing,remaining_dag=str(root/'REMAINING_DAG.json'),remaining_dag_sha256=sha(root/'REMAINING_DAG.json'),host_commit_files_sha256=sha(root/'HOST_COMMIT_FILES.json'),git_used=False,models_dispatched=False,foreign_writes=False,previous_scopes_rewritten=False,dependencies_rebuilt=False,full_bank_scan=False,UI_used=False,pushed=False,network_account_billing_changes=False)
seal(root/'RECEIPT.json',receipt)
seal(root/'MANIFEST.json',dict(status=marker,scope=str(root),artifacts=[dict(path=str(p),sha256=sha(p),bytes=p.stat().st_size) for p in sorted(root.rglob('*')) if p.is_file() and not local_only(p) and p.name!='MANIFEST.json']))
assert set(files)=={str(p.relative_to(root)) for p in root.rglob('*') if p.is_file() and not local_only(p)}
print('PASS genuine endpoint frame/comparison CHECKPOINT, ALL'+str(total)+' std3/safety; '+str(len(selected))+' modules; frozen Target warnings 2, all other current warnings 0; failures preserved '+str(len(failed)))
print('OPEN: actual preferred-chart transport and local constancy of auxiliaryOrientationSign on Icc, hence chi(0)=chi(1) and the frozen common-chi conversion. Full raw target is NOT proved.')
