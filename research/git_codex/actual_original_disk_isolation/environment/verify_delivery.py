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
assert fr['finished_at']<read(root/'build/ExteriorIsolation-001.json')['started_at']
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
gate=next(x for x in selected if x['module']=='AuditOriginalDiskIsolation')
gr=read(pathlib.Path(gate['receipt']));log=pathlib.Path(gate['log']).read_text()
for marker in ['ORIGINAL_DISK_ISOLATION_INTERNAL_NATIVE_ROOM_BOTH_SIGNED_FITTINGS_ALL_OWNED_STD3_SAFETY_PASS','EXACT_ORIGINAL_P0_COLLAR_BASELINE_INVERSE_AND_NATIVE_COLLISION_READOUT_PASS','NO_GLOBAL_BETA_INJECTIVITY_OR_OTHER_WHOLE_SHEET_AVOIDANCE_CLAIM']:assert marker in log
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
for name in ['SUPPLIER_PINS.json','DIRECT_INPUTS.json']:
    for pin in read(root/'provenance'/name):assert sha(pathlib.Path(pin['path']))==pin['sha256'],pin
previous=root.parent/'actual_native_twist_room_full'
for pin in read(previous/'MANIFEST.json')['artifacts']:assert sha(pathlib.Path(pin['path']))==pin['sha256'],pin
for x in read(previous/'RECEIPT.json')['selected_builds']:
    for k in ['source','receipt','olean']:assert sha(pathlib.Path(x[k]))==x[k+'_sha256'],(x['module'],k)
    resolved=next(pathlib.Path(p)/(x['module']+'.olean') for p in config['LEAN_PATH'].split(':') if (pathlib.Path(p)/(x['module']+'.olean')).is_file())
    assert sha(resolved)==x['olean_sha256']
fitting=pathlib.Path('/Users/zeng/Lean4D-worktrees/codex-4/research/git_codex/actual_native_twist_fitting')
for rel,h in read(fitting/'MANIFEST.json').items():assert sha(fitting/rel)==h,rel
for module,x in read(fitting/'OBJECT_BINDINGS.json').items():
    for k in ['source','receipt','olean']:assert sha(pathlib.Path(x[k]))==x[k+'_sha256'],(module,k)
    resolved=next(pathlib.Path(p)/(module+'.olean') for p in config['LEAN_PATH'].split(':') if (pathlib.Path(p)/(module+'.olean')).is_file())
    assert sha(resolved)==x['olean_sha256']
cp1=read(root/'CHECKPOINT1.json')
assert cp1['exteriorIsolationTarget_proved'] is True
for e in cp1['modules']:
    assert sha(root/'checkpoint1_objects'/(e['module']+'.olean'))==e['olean_sha256']
    assert sha(pathlib.Path(e['receipt']))==e['receipt_sha256']
    r=read(pathlib.Path(e['receipt']));assert r['exit_code']==0 and r['source_sha256']==e['source_sha256']
version=(root/'provenance/lean-version.txt').read_text().strip()
assert 'version 4.35.0,' in version and 'Release' in version
start=read(root/'provenance/START.json');timing=read(root/'provenance/DELIVERY_TIME.json')
parse=lambda x:datetime.datetime.fromisoformat(x.replace('Z','+00:00'))
assert parse(gr['finished_at'])<parse(start['deadline']) and parse(timing['prepared_at'])<parse(start['deadline'])
seal(root/'CHECKPOINT2.json',dict(status='ORIGINAL_EXTERIOR_ISOLATION_AND_INTERNAL_BOTH_SIGNED_FITTINGS_ALL_OWNED_STD3_SAFETY_PASS',exterior_isolation_proved=True,original_data_isolated_fitting_proved=True,collar_collision_coordinate_iff_proved=True,all_owned_count=total,gate=gate,modules=selected))
local_only=lambda p:any(part.endswith('objects') for part in p.relative_to(root).parts)
future={'HOST_COMMIT_FILES.json','RECEIPT.json','MANIFEST.json'}
files=sorted({str(p.relative_to(root)) for p in root.rglob('*') if p.is_file() and not local_only(p)}|future)
# The receipt binds this hash list; the manifest binds both. No recursive self-hash.
no_self={'HOST_COMMIT_FILES.json','RECEIPT.json','MANIFEST.json'}
payload=[dict(path=f,sha256=sha(root/f),bytes=(root/f).stat().st_size) for f in files if f not in no_self]
seal(root/'HOST_COMMIT_FILES.json',dict(scope=str(root),paths=files,files=payload,excluded=['objects/','checkpoint1_objects/'],host_is_commit_owner=True,author_git_used=False,author_commit_sha=None,hash_self_reference_exclusions=sorted(no_self),exclusion_explanation='RECEIPT pins this list; MANIFEST pins receipt and this list. Objects are local-only.'))
receipt=dict(task='CX-CODEX2-ACTUAL-ORIGINAL-DISK-ISOLATION',contract=start['contract'],contract_source='user dispatch; no Git queried',status='ORIGINAL_DATA_EXTERIOR_ISOLATION_BOTH_SIGNED_ISOLATED_FITTINGS_KERNEL_STD3_SAFETY_PASS',exteriorIsolationTarget_proved=True,isolatedFittingTarget_proved=True,exact_expanded_raw_consumers_proved=True,every_open_P_containing_exact_p0=True,exact_p0='planeCoordinates.symm (WholeWhitneyCollar.diam (1/2))',original_beta_center_equality_proved=True,internally_selected_source_P='sourcePatch room.delta',actual_open_U_produced=True,exterior_excluded='B.beta image (complexLens minus sourcePatch room.delta)',actual_room_produced_internally=True,fitting_scale_U_V_success_assumed=False,both_signs_entire_rectangle_in_U=True,whole_open_V_original_beta_germs_preserved=True,exact_time_oldSource_and_sourceReadout_proved=True,original_native_e1_canonical_mark_retained=True,original_collar_chart_inverse_proved=True,local_beta_collar_injectivity_proved=True,patch_vs_old_collar_collision_coordinate_iff_proved=True,whole_beta_injectivity_assumed=False,whole_beta_injectivity_proved=False,other_whole_sheet_avoidance_proved=False,other_sheet_missing_input='A.arcs.leftExtension (1/2) notin range (normalSlice Q S b)',global_old_new_cross_collision_exclusion_proved=False,original_disk_insertion_proved=False,C4_global_insertion_duplicated=False,new_collar_proved=False,canonical_integer_change_proved=False,DET_or_Poincare_claim=False,raw_targets_frozen_before_core=True,target_freeze=freeze,all_owned_declarations=total,module_counts=counts,private_generated_included=True,private_present=sum(x.split('\t')[2]=='true' for x in audit),generated_present=sum(x.split('\t')[3]=='true' for x in audit),allowed_axioms=['propext','Classical.choice','Quot.sound'],rejected=['owned axiom','unsafe','partial','implementedBy'],selected_warning_count=0,official_compiler=version,official_compiler_sha256=sha(pathlib.Path(config['lean'])),selected_builds=selected,preserved_failed_builds=failed,preserved_other_successes=oldpasses,final_gate=gate,per_build_limits=dict(seconds=240,heartbeats=8000000,RSS_bytes=5*1024**3),bounded_task_seconds=1800,final_gate_finished_at=gr['finished_at'],timing=timing,checkpoint1_sha256=sha(root/'CHECKPOINT1.json'),checkpoint2_sha256=sha(root/'CHECKPOINT2.json'),remaining_dag=str(root/'REMAINING_DAG.json'),remaining_dag_sha256=sha(root/'REMAINING_DAG.json'),HOST_COMMIT_FILES_sha256=sha(root/'HOST_COMMIT_FILES.json'),both_supplier_manifests_verified_unchanged=True,supplier_objects_match_pinned_successful_receipts=True,dependencies_rebuilt=False,git_used=False,models_dispatched=False,foreign_writes=False,pushed=False)
seal(root/'RECEIPT.json',receipt)
artifacts=[dict(path=str(p),sha256=sha(p),bytes=p.stat().st_size) for p in sorted(root.rglob('*')) if p.is_file() and not local_only(p) and p.name!='MANIFEST.json']
seal(root/'MANIFEST.json',dict(status=receipt['status'],scope=str(root),artifacts=artifacts))
assert set(files)=={str(p.relative_to(root)) for p in root.rglob('*') if p.is_file() and not local_only(p)}
print('PASS original-data exterior isolation, internal room and both signed isolated fittings; ALL'+str(total)+' std3/safety; '+str(len(selected))+' modules; zero selected warnings; failures preserved: '+str(len(failed)))
print('Remaining: whole other-sheet center nonmembership, global insertion/cross-collision ledger, NEW collar and canonical framing/integer comparison. No original global theorem claim.')
