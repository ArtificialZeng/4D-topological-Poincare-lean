#!/usr/bin/env python3
"""Verify frozen target, coherent official kernel builds and immutable source-bound handoff."""
import datetime,hashlib,json,pathlib,re
root=pathlib.Path(__file__).resolve().parent.parent
sha=lambda p:hashlib.sha256(p.read_bytes()).hexdigest()
read=lambda p:json.loads(p.read_text())
def seal(p,v):
    b=json.dumps(v,indent=2)+'\n'
    if p.exists():assert p.read_text()==b,('immutable seal mismatch',str(p))
    else:
        with p.open('x') as f:f.write(b)
freeze=read(root/'TARGET_FREEZE.json')
assert sha(pathlib.Path(freeze['source']))==freeze['sha256']
assert sha(pathlib.Path(freeze['receipt']))==freeze['receipt_sha256']
fr=read(pathlib.Path(freeze['receipt']))
assert fr['exit_code']==0 and fr['source_sha256']==freeze['sha256']
assert fr['finished_at']<read(root/'build/VariableFrame-001.json')['started_at']
assert read(root/'environment/REBUILD_RESULT.json')['all_pass']
config=read(root/'environment/environment.json')
selected=[];selected_paths=set()
for source in sorted((root/'source').glob('*.lean')):
    attempts=[(p,read(p)) for p in (root/'build').glob(source.stem+'-*.json')]
    p,r=max(((p,r) for p,r in attempts if r['exit_code']==0 and r['source_sha256']==sha(source)),key=lambda x:x[0].name)
    for field,h in [('source_snapshot','source_snapshot_sha256'),('log_path','log_sha256'),('environment_snapshot','environment_sha256'),('olean_path','olean_sha256')]:assert sha(pathlib.Path(r[field]))==r[h],(source,field)
    assert r['source_sha256_after']==sha(source) and r['watchdog_reason'] is None
    assert r['environment_sha256']==r['environment_sha256_after']==sha(root/'environment/environment.json')
    assert ': warning:' not in pathlib.Path(r['log_path']).read_text(),p
    selected_paths.add(p)
    selected.append(dict(module=source.stem,source=str(source),source_sha256=sha(source),receipt=str(p),receipt_sha256=sha(p),olean=r['olean_path'],olean_sha256=r['olean_sha256'],log=r['log_path'],log_sha256=r['log_sha256'],peak_rss_bytes=r['peak_rss_bytes']))
gate=next(x for x in selected if x['module']=='AuditNativeRoomFull')
gr=read(pathlib.Path(gate['receipt']));log=pathlib.Path(gate['log']).read_text()
for marker in ['UNCHANGED_ORIGINAL_NATIVE_ROOM_TARGET_AND_EXPANDED_CONSUMER_ALL_OWNED_STD3_SAFETY_PASS','ACTUAL_FOUR_TO_X_CHART_BOTH_MAPS_SMOOTH_CANONICAL_NATIVE_LIFT_PASS','NO_BOUNDARYLESS_X_INSERTION_INTEGER_DET_OR_POINCARE_CLAIM']:assert marker in log
counts={m:int(n) for m,n in re.findall(r'^MODULE\t(\S+)\t(\d+)$',log,re.M)}
audit=re.findall(r'^AUDIT\t[^\n]+$',log,re.M)
total=int(re.search(r'^COUNT\t(\d+)$',log,re.M)[1])
assert total==sum(counts.values())==len(audit)
assert set(counts)=={x['module'] for x in selected}
for x in selected:assert read(pathlib.Path(x['receipt']))['finished_at']<=gr['finished_at']
failed=[];oldpasses=[]
for p in sorted((root/'build').glob('*.json')):
    r=read(p)
    for field,h in [('source_snapshot','source_snapshot_sha256'),('log_path','log_sha256'),('environment_snapshot','environment_sha256')]:assert sha(pathlib.Path(r[field]))==r[h],(p,field)
    assert r['source_sha256']==r['source_sha256_after']==r['source_snapshot_sha256']
    assert r['environment_sha256']==r['environment_sha256_after']
    assert r['wrapper_sha256']==sha(root/'environment/build.py')
    assert r['command'][0]==config['lean'] and '-DmaxHeartbeats=8000000' in r['command']
    cfg=read(pathlib.Path(r['environment_snapshot']))
    assert cfg['watchdog']['timeout_seconds']==240 and cfg['watchdog']['rss_limit_bytes']==5*1024**3
    entry=dict(receipt=str(p),sha256=sha(p),exit_code=r['exit_code'],watchdog_reason=r['watchdog_reason'],source_snapshot=r['source_snapshot'],source_sha256=r['source_sha256'],log=r['log_path'],log_sha256=r['log_sha256'])
    if r['exit_code']!=0:failed.append(entry)
    elif p not in selected_paths:oldpasses.append(entry)
for pin in read(root/'provenance/PREDECESSOR_PINS.json'):assert sha(pathlib.Path(pin['path']))==pin['sha256'],pin
previous=root.parent/'actual_native_twist_room'
for pin in read(previous/'MANIFEST.json')['artifacts']:assert sha(pathlib.Path(pin['path']))==pin['sha256'],pin
cp1=read(root/'CHECKPOINT1.json')
assert cp1['unchanged_terminal_proved'] is True
for e in cp1['modules']:
    assert sha(root/'checkpoint1_objects'/(e['module']+'.olean'))==e['olean_sha256']
    assert sha(pathlib.Path(e['receipt']))==e['receipt_sha256']
    r=read(pathlib.Path(e['receipt']));assert r['exit_code']==0 and r['source_sha256']==e['source_sha256']
version=(root/'provenance/lean-version.txt').read_text().strip()
assert 'version 4.35.0,' in version and 'Release' in version
start=read(root/'provenance/START.json');timing=read(root/'provenance/DELIVERY_TIME.json')
parse=lambda x:datetime.datetime.fromisoformat(x.replace('Z','+00:00'))
assert parse(gr['finished_at'])<parse(start['deadline']) and parse(timing['prepared_at'])<parse(start['deadline'])
seal(root/'CHECKPOINT2.json',dict(status='UNCHANGED_FULL_NATIVE_ROOM_EXPANDED_CONSUMER_ALL_OWNED_STD3_SAFETY_PASS',full_native_room_proved=True,all_owned_count=total,gate=gate,modules=selected))
local_only=lambda p:any(part.endswith('objects') for part in p.relative_to(root).parts)
future={'HOST_COMMIT_FILES.json','RECEIPT.json','MANIFEST.json'}
files=sorted({str(p.relative_to(root)) for p in root.rglob('*') if p.is_file() and not local_only(p)}|future)
# The receipt binds this hash list; the manifest binds both. No recursive self-hash.
no_self={'HOST_COMMIT_FILES.json','RECEIPT.json','MANIFEST.json'}
payload=[dict(path=f,sha256=sha(root/f),bytes=(root/f).stat().st_size) for f in files if f not in no_self]
seal(root/'HOST_COMMIT_FILES.json',dict(scope=str(root),paths=files,files=payload,excluded=['objects/','checkpoint1_objects/'],host_is_commit_owner=True,author_git_used=False,author_commit_sha=None,hash_self_reference_exclusions=sorted(no_self),exclusion_explanation='RECEIPT pins this list; MANIFEST pins receipt and this list. Objects are local-only.'))
receipt=dict(task='CX-CODEX2-ACTUAL-NATIVE-TWIST-ROOM-FULL',contract=start['contract'],contract_source='user dispatch; no Git queried',status='UNCHANGED_FULL_ORIGINAL_NATIVE_ROOM_KERNEL_STD3_SAFETY_PASS',actualNativeTwistRoomTarget_proved=True,exact_unchanged_original_consumer_proved=True,exact_expanded_raw_consumer_proved=True,full_four_to_X_partial_chart_produced=True,both_native_maps_smooth_on_entire_source_and_target=True,original_canonical_native_v_column_proved=True,original_middle_baseline_and_whole_sheet_incidence_preserved=True,original_source_side_fields_preserved=True,ambient_X_boundaryless_assumed=False,JFour_boundaryless_assumed=False,successful_NativeRoom_or_chart_assumed=False,original_disk_insertion_proved=False,canonical_integer_change_proved=False,DET_or_Poincare_claim=False,raw_targets_frozen_before_core=True,target_freeze=freeze,all_owned_declarations=total,module_counts=counts,private_generated_included=True,private_present=sum(x.split('\t')[2]=='true' for x in audit),generated_present=sum(x.split('\t')[3]=='true' for x in audit),allowed_axioms=['propext','Classical.choice','Quot.sound'],rejected=['owned axiom','unsafe','partial','implementedBy'],selected_warning_count=0,official_compiler=version,official_compiler_sha256=sha(pathlib.Path(config['lean'])),selected_builds=selected,preserved_failed_builds=failed,preserved_other_successes=oldpasses,final_gate=gate,per_build_limits=dict(seconds=240,heartbeats=8000000,RSS_bytes=5*1024**3),bounded_task_seconds=1800,final_gate_finished_at=gr['finished_at'],timing=timing,checkpoint1_sha256=sha(root/'CHECKPOINT1.json'),checkpoint2_sha256=sha(root/'CHECKPOINT2.json'),remaining_dag=str(root/'REMAINING_DAG.json'),remaining_dag_sha256=sha(root/'REMAINING_DAG.json'),HOST_COMMIT_FILES_sha256=sha(root/'HOST_COMMIT_FILES.json'),previous_sealed_manifest_verified_unchanged=True,dependencies_rebuilt=False,local_shallow_compiled_CrossProduct_overlay=True,git_used=False,models_dispatched=False,foreign_writes=False,pushed=False)
seal(root/'RECEIPT.json',receipt)
artifacts=[dict(path=str(p),sha256=sha(p),bytes=p.stat().st_size) for p in sorted(root.rglob('*')) if p.is_file() and not local_only(p) and p.name!='MANIFEST.json']
seal(root/'MANIFEST.json',dict(status=receipt['status'],scope=str(root),artifacts=artifacts))
assert set(files)=={str(p.relative_to(root)) for p in root.rglob('*') if p.is_file() and not local_only(p)}
print('PASS unchanged full original NativeRoom and expanded consumer; ALL'+str(total)+' std3/safety; '+str(len(selected))+' modules; zero selected warnings; failures preserved: '+str(len(failed)))
print('Remaining: finite fitting/isolation, actual original disk insertion, NEW collar and whole-frontier canonical framing comparison. No integer/DET/Poincare completion claim.')
