#!/usr/bin/env python3
"""Verify exact relative smooth source saturation and seal immutable handoff."""
import datetime,hashlib,json,pathlib,re
root=pathlib.Path(__file__).resolve().parent.parent
sha=lambda p:hashlib.sha256(p.read_bytes()).hexdigest()
read=lambda p:json.loads(p.read_text())
def seal(p,v):
    b=json.dumps(v,indent=2)+'\n'
    if p.exists():assert p.read_text()==b,('immutable seal mismatch',str(p))
    else:
        with p.open('x') as f:f.write(b)
start=read(root/'provenance/START.json');cfg=read(root/'environment/environment.json');prep=read(root/'provenance/PREPARATION.json')
assert cfg['scope']==str(root) and cfg['LEAN_PATH'].split(':')[0]==str(root/'objects')
assert cfg['watchdog']==dict(timeout_seconds=240,rss_limit_bytes=5*1024**3,poll_seconds=0.25)
assert cfg['max_seconds']==240 and cfg['max_rss_gb']==5
assert sha(root/'environment/environment.json')==prep['author_environment_sha256']
assert sha(root/'environment/build.py')==prep['wrapper_sha256']
pred=root/'provenance/TESTED_PREDECESSOR_ENVIRONMENT.json'
assert sha(pred)==prep['tested_predecessor_environment_sha256']
assert cfg['LEAN_PATH']==str(root/'objects')+':'+read(pred)['LEAN_PATH']
compiler=read(root/'provenance/COMPILER_CHECK.json')
assert compiler['exit_code']==0 and 'version 4.35.0,' in compiler['version'] and 'Release' in compiler['version']
assert cfg['lean']==compiler['compiler'] and sha(pathlib.Path(cfg['lean']))==compiler['sha256']
freeze=read(root/'TARGET_FREEZE.json');target=root/'source/SourceSaturationTarget.lean'
spec=pathlib.Path('/Users/zeng/Lean4D-worktrees/integration/coord/lead/tasks/CX-CODEX2-RELATIVE-SMOOTH-SOURCE-SATURATION/SourceSaturationTarget.lean')
assert sha(target)==sha(spec)==freeze['source_sha256']=='543966e4b24730f15ee53cb17b654c2fc558441586ee2e00efd511eda2b91b6f'
assert read(root/'provenance/SPEC_FREEZE.json')['source_sha256']==sha(target)
assert sha(pathlib.Path(freeze['receipt']))==freeze['receipt_sha256']
fr=read(pathlib.Path(freeze['receipt']));assert fr['exit_code']==0 and fr['finished_at']<freeze['frozen_at']
sr=read(root/'provenance/SPEC_SourceSaturationTarget-003.json')
assert sha(root/'provenance/SPEC_SourceSaturationTarget-003.json')==read(root/'provenance/SPEC_FREEZE.json')['receipt_sha256']
assert sr['exit_code']==0 and sr['source_sha256']==sha(target)
assert sha(root/'provenance/SPEC_SourceSaturationTarget-003.log')==sr['log_sha256']
assert sha(root/'provenance/SPEC_SourceSaturationTarget-003.source.lean.txt')==sha(target)
spec_attempts=[]
for p in sorted((root/'provenance').glob('SPEC_SourceSaturationTarget-*.json')):
    rr=read(p)
    for k,h in [('source_snapshot','source_sha256'),('log_path','log_sha256')]:
        assert sha(root/'provenance'/('SPEC_'+pathlib.Path(rr[k]).name))==rr[h]
    spec_attempts.append(dict(receipt=str(p),receipt_sha256=sha(p),exit_code=rr['exit_code'],source_sha256=rr['source_sha256'],log_sha256=rr['log_sha256']))
assert spec_attempts
attempts=[];selected=[];by_module={}
for p in sorted((root/'build').glob('*.json')):
    r=read(p)
    for k,h in [('source_snapshot','source_snapshot_sha256'),('log_path','log_sha256'),('environment_snapshot','environment_sha256'),('wrapper_snapshot','wrapper_sha256')]:assert sha(pathlib.Path(r[k]))==r[h],(p,k)
    assert r['source_sha256']==r['source_sha256_after']==r['source_snapshot_sha256']
    assert r['environment_sha256']==r['environment_sha256_after']==sha(root/'environment/environment.json')
    assert r['wrapper_sha256']==r['wrapper_sha256_after']==sha(root/'environment/build.py')
    assert r['command'][0]==cfg['lean'] and '-DmaxHeartbeats=8000000' in r['command'] and r['cwd']==str(root)
    if r['module']!='SourceSaturationTarget':assert freeze['frozen_at']<r['started_at']
    assert read(pathlib.Path(r['environment_snapshot']))['watchdog']==cfg['watchdog']
    attempts.append(dict(receipt=str(p),receipt_sha256=sha(p),module=r['module'],exit_code=r['exit_code'],watchdog_reason=r['watchdog_reason'],source_sha256=r['source_sha256'],log_sha256=r['log_sha256'],warnings=pathlib.Path(r['log_path']).read_text().count(': warning:'),peak_rss_bytes=r['peak_rss_bytes']))
for s in sorted((root/'source').glob('*.lean')):
    assert not re.search(r'\b(sorry|admit|sorryAx)\b',s.read_text()),s
    candidates=[(p,read(p)) for p in (root/'build').glob(s.stem+'-*.json')]
    p,r=max(((p,r) for p,r in candidates if r['exit_code']==0 and r['source_sha256']==sha(s)),key=lambda t:t[0].name)
    assert sha(pathlib.Path(r['olean_path']))==r['olean_sha256'] and not r['watchdog_reason']
    assert ': warning:' not in pathlib.Path(r['log_path']).read_text(),p
    x=dict(module=s.stem,source=str(s),source_sha256=sha(s),receipt=str(p),receipt_sha256=sha(p),olean=r['olean_path'],olean_sha256=r['olean_sha256'],log=r['log_path'],log_sha256=r['log_sha256'],warning_count=0)
    selected.append(x);by_module[s.stem]=(x,r)
assert set(by_module)=={'SourceSaturationTarget','SmoothRadialPrimitive','RadialSaturationBounds','SourceSaturationMain','SourceSaturationRawConsumer','SourceSaturationGerms','AuditSourceSaturation'}
for m,(x,r) in by_module.items():
    for parent in re.findall(r'^import (\w+)$',pathlib.Path(x['source']).read_text(),re.M):
        if parent in by_module:assert by_module[parent][1]['finished_at']<r['started_at'],(m,parent)
raw=target.read_text().split('def sourceSaturationTarget : Prop :=\n',1)[1].split('\nend Poincare4D.NativeInteriorWorkingRegion',1)[0].rstrip()
consumer=(root/'source/SourceSaturationRawConsumer.lean').read_text().split('theorem exact_raw_source_saturation :\n',1)[1].split(' :=\n',1)[0]
assert raw==consumer
assert 'theorem sourceSaturationTarget_holds : sourceSaturationTarget := by' in (root/'source/SourceSaturationMain.lean').read_text()
assert 'theorem sourceSaturation_closed_disk_consumer' in (root/'source/SourceSaturationGerms.lean').read_text()
for cpfile,objdir in [('CHECKPOINT1_ACTUAL_SMOOTH_BOUNDED_RADIAL_PRIMITIVE.json','checkpoint1_objects'),('CHECKPOINT2_OPEN_DISK_AND_FULL_RAW_TARGET.json','checkpoint2_objects')]:
    for x in read(root/cpfile)['modules']:
        assert sha(pathlib.Path(x['receipt']))==x['receipt_sha256']
        assert sha(root/objdir/(x['module']+'.olean'))==x['olean_sha256']
assert read(root/'CHECKPOINT2_OPEN_DISK_AND_FULL_RAW_TARGET.json')['sourceSaturationTarget_proved']
gate,gr=by_module['AuditSourceSaturation'];log=pathlib.Path(gate['log']).read_text()
marker='RELATIVE_SMOOTH_SOURCE_SATURATION_FULL_TARGET_ALL_OWNED_STD3_SAFETY_PASS'
assert marker in log and 'GLOBAL_SMOOTH_BOUNDED_SOURCE_OPEN_IDENTITY_DISK_OUTSIDE_UNIT_SEPARATION_EXACT_CORNER_PREIMAGES' in log
counts={m:int(n) for m,n in re.findall(r'^MODULE\t(\S+)\t(\d+)$',log,re.M)}
rows=re.findall(r'^AUDIT\t[^\n]+$',log,re.M);total=int(re.search(r'^COUNT\t(\d+)$',log,re.M)[1])
assert total==sum(counts.values())==len(rows) and set(counts)==set(by_module)
for x,r in by_module.values():assert r['finished_at']<=gr['finished_at']
suppliers=read(root/'provenance/DIRECT_SUPPLIERS.json');assert len(suppliers)==5
for x in suppliers:
    for k in ['source','olean']:assert sha(pathlib.Path(x[k]))==x[k+'_sha256']
    assert sha(pathlib.Path(x['source_snapshot']))==x['source_sha256'] and x['module'].startswith('Mathlib.')
    assert 'receipt_status' in x
    rel=pathlib.Path(x['module'].replace('.','/')).with_suffix('.olean')
    resolved=next(pathlib.Path(d)/rel for d in cfg['LEAN_PATH'].split(':') if (pathlib.Path(d)/rel).exists())
    assert sha(resolved)==x['olean_sha256']
remaining=read(root/'REMAINING_DAG.json')
assert remaining['assigned_target_proved'] and remaining['pending_in_assigned_target']==[]
assert not remaining['global_injectivity_or_embedding_claimed'] and not remaining['global_properness_claimed'] and not remaining['outside_disk_derivative_rank_claimed'] and not remaining['Casson_DET_proved']
timing=read(root/'provenance/DELIVERY_TIME.json');deadline=datetime.datetime.fromisoformat(start['deadline'].replace('Z','+00:00'))
assert datetime.datetime.fromisoformat(gr['finished_at'])<deadline and datetime.datetime.fromisoformat(timing['prepared_at'])<deadline
assert str(total) in (root/'REPORT.md').read_text()
failed=[a for a in attempts if a['exit_code']!=0]
seal(root/'FINAL_VERIFICATION.json',dict(status='PASS',exact_frozen_target=True,literal_expanded_raw_consumer=True,actual_germ_derivative_and_corner_consumer=True,current_sources_and_oleans_match_receipts=True,all_attempt_snapshots_and_logs_verified=True,all_owned_count=total,all_owned_std3_and_safety=True,named_supplier_resolution_verified=True,legacy_Mathlib_module_receipts_not_invented=True,before_deadline=True,verification_time=timing['prepared_at'],verifier_sha256=sha(pathlib.Path(__file__))))
seal(root/'BUILD_ACCOUNTING.json',dict(attempts=attempts,attempt_count=len(attempts),successful_attempts=len(attempts)-len(failed),failed_attempts=len(failed),warning_attempts_preserved=[a for a in attempts if a['warnings']],pre_freeze_spec_attempts_preserved=spec_attempts,watchdog_kills=[a for a in attempts if a['watchdog_reason']],peak_rss_bytes=max(a['peak_rss_bytes'] for a in attempts),current_warning_count=0))
seal(root/'CHECKPOINT3_FULL_RAW_CONSUMER_CORNERS_AND_SAFETY.json',dict(status=marker,unchanged_full_target_proved=True,expanded_raw_consumer_proved=True,closed_disk_full_germs_identity_derivatives_exact_corner_preimages=True,all_owned_count=total,module_counts=counts,modules=selected,gate=gate))
local_only=lambda p:any(part.endswith('objects') for part in p.relative_to(root).parts)
future={'HOST_COMMIT_FILES.json','RECEIPT.json','MANIFEST.json'}
files=sorted({str(p.relative_to(root)) for p in root.rglob('*') if p.is_file() and not local_only(p)}|future)
seal(root/'HOST_COMMIT_FILES.json',dict(scope=str(root),paths=files,files=[dict(path=f,sha256=sha(root/f),bytes=(root/f).stat().st_size) for f in files if f not in future],excluded=['objects/','checkpoint1_objects/','checkpoint2_objects/'],host_is_commit_owner=True,author_git_used=False,author_commit_sha=None,hash_self_reference_exclusions=sorted(future)))
receipt=dict(task=start['task'],contract=start['contract'],predecessor_host_commit_supplied=start['predecessor_host_commit_supplied'],status=marker,unchanged_full_target_proved=True,expanded_frozen_raw_consumer_proved=True,globally_C_infinity_actual_radial_map_produced=True,uniform_image_norm_strictly_below_R=True,identity_on_open_disk_of_radius_greater_than_one=True,strict_output_norm_above_one_for_outside_unit_points=True,whole_closed_disk_fixed=True,full_open_identity_germs_and_identity_real_derivatives=True,exact_original_two_corner_preimage_equality=True,explicit_radii_and_cutoff_constructed=True,successful_sigma_or_diffeomorphism_assumed=False,global_injectivity_or_embedding_claimed=False,global_properness_claimed=False,outside_disk_derivative_rank_claimed=False,working_region_atlas_lift_or_geometry_duplicated=False,prepared_round_disk_rewritten=False,full_original_assembly_claimed=False,Casson_DET_proved=False,project_theorem_proved=False,target_freeze=freeze,all_owned_declarations=total,module_counts=counts,private_generated_included=True,private_present=sum(x.split('\t')[2]=='true' for x in rows),generated_present=sum(x.split('\t')[3]=='true' for x in rows),allowed_axioms=['propext','Classical.choice','Quot.sound'],rejected=['sorryAx','owned axiom','unsafe','partial','implementedBy'],current_warning_count=0,compiler=compiler,selected_builds=selected,preserved_failed_builds=failed,gate=gate,suppliers=suppliers,per_build_limits=dict(seconds=240,wrapper_heartbeats=8000000,RSS_bytes=5*1024**3),bounded_task_seconds=start['bounded_task_seconds'],timing=timing,remaining_dag_sha256=sha(root/'REMAINING_DAG.json'),host_commit_files_sha256=sha(root/'HOST_COMMIT_FILES.json'),git_used=False,models_dispatched=False,foreign_writes=False,previous_scope_sources_rewritten=False,dependencies_rebuilt=False,full_bank_scan=False,UI_used=False,pushed=False,network_account_billing_changes=False)
seal(root/'RECEIPT.json',receipt)
seal(root/'MANIFEST.json',dict(status=marker,scope=str(root),artifacts=[dict(path=str(p),sha256=sha(p),bytes=p.stat().st_size) for p in sorted(root.rglob('*')) if p.is_file() and not local_only(p) and p!=root/'MANIFEST.json']))
assert set(files)=={str(p.relative_to(root)) for p in root.rglob('*') if p.is_file() and not local_only(p)}
print('PASS unchanged relative smooth source saturation target, literal consumer and closed-disk germs/derivatives/exact corner preimages; ALL'+str(total)+' std3/safety; '+str(len(selected))+' modules; '+str(len(attempts))+' attempts, '+str(len(failed))+' failures preserved')
print('Assigned source primitive complete. Intrinsic-interior margin, workspace atlas/lift, prepared-disk composition and full original assembly remain separately owned; Casson/DET not claimed.')
