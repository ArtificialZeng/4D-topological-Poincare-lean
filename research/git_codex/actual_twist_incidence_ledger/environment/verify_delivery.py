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
assert freeze['sha256']==freeze['unchanged_spec_sha256']=='5a2c30193aee36c5e750c264a50d10cbd679a6206be85ad402a56607e2f88c94'
assert sha(pathlib.Path(freeze['source']))==freeze['sha256']
assert sha(pathlib.Path(freeze['receipt']))==freeze['receipt_sha256']
fr=read(pathlib.Path(freeze['receipt']))
assert fr['exit_code']==0 and fr['source_sha256']==freeze['sha256']
assert fr['finished_at']<read(root/'build/ModelBaselineIntersection-001.json')['started_at']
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
gate=next(x for x in selected if x['module']=='AuditIncidenceLedger')
gr=read(pathlib.Path(gate['receipt']));log=pathlib.Path(gate['log']).read_text()
for marker in ['ALL_THREE_UNCHANGED_INCIDENCE_TARGETS_AND_EXPANDED_CONSUMERS_ALL_OWNED_STD3_SAFETY_PASS','RETAINED_SAME_A_WHOLE_OTHER_SHEET_AND_ALL_OLD_SOURCE_COLLISION_IFF_PASS','NO_GLOBAL_SELFPAIRS_OR_NEW_CROSSING_SIGN_CLAIM']:assert marker in log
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
for x in read(root/'provenance/DIRECT_SUPPLIERS.json'):
    for k in ['source','receipt','olean']:assert sha(pathlib.Path(x[k]))==x[k+'_sha256'],(x['module'],k)
    rr=read(pathlib.Path(x['receipt']))
    assert rr['exit_code']==0 and rr['source_sha256']==x['source_sha256'] and rr['olean_sha256']==x['olean_sha256']
    if x['resolve_in_LEAN_PATH']:
        resolved=next(pathlib.Path(p)/(x['module']+'.olean') for p in config['LEAN_PATH'].split(':') if (pathlib.Path(p)/(x['module']+'.olean')).is_file())
        assert sha(resolved)==x['olean_sha256'],(x['module'],str(resolved))
    else:
        assert x['module']=='TwistIncidenceNextTarget' and x['source_sha256']==freeze['sha256']
cp1=read(root/'CHECKPOINT1.json')
assert cp1['modelBaselineIntersectionTarget_proved'] is True and cp1['insidePCollisionTarget_proved'] is True
for e in cp1['modules']:
    assert sha(root/'checkpoint1_objects'/(e['module']+'.olean'))==e['olean_sha256']
    assert sha(pathlib.Path(e['receipt']))==e['receipt_sha256']
    r=read(pathlib.Path(e['receipt']));assert r['exit_code']==0 and r['source_sha256']==e['source_sha256']
version=(root/'provenance/lean-version.txt').read_text().strip()
assert 'version 4.35.0,' in version and 'Release' in version
start=read(root/'provenance/START.json');timing=read(root/'provenance/DELIVERY_TIME.json')
parse=lambda x:datetime.datetime.fromisoformat(x.replace('Z','+00:00'))
assert parse(gr['finished_at'])<parse(start['deadline']) and parse(timing['prepared_at'])<parse(start['deadline'])
seal(root/'CHECKPOINT2.json',dict(status='ALL_THREE_UNCHANGED_ACTUAL_INCIDENCE_TARGETS_EXPANDED_CONSUMERS_ALL_OWNED_STD3_SAFETY_PASS',modelBaselineIntersectionTarget_proved=True,insidePCollisionTarget_proved=True,retainedSignedIsolationLedgerTarget_proved=True,all_owned_count=total,gate=gate,modules=selected))
local_only=lambda p:any(part.endswith('objects') for part in p.relative_to(root).parts)
future={'HOST_COMMIT_FILES.json','RECEIPT.json','MANIFEST.json'}
files=sorted({str(p.relative_to(root)) for p in root.rglob('*') if p.is_file() and not local_only(p)}|future)
# The receipt binds this hash list; the manifest binds both. No recursive self-hash.
no_self={'HOST_COMMIT_FILES.json','RECEIPT.json','MANIFEST.json'}
payload=[dict(path=f,sha256=sha(root/f),bytes=(root/f).stat().st_size) for f in files if f not in no_self]
seal(root/'HOST_COMMIT_FILES.json',dict(scope=str(root),paths=files,files=payload,excluded=['objects/','checkpoint1_objects/'],host_is_commit_owner=True,author_git_used=False,author_commit_sha=None,hash_self_reference_exclusions=sorted(no_self),exclusion_explanation='RECEIPT pins this list; MANIFEST pins receipt and this list. Objects are local-only.'))
receipt=dict(task='CX-CODEX2-ACTUAL-TWIST-INCIDENCE-LEDGER',contract=start['contract'],contract_source='user dispatch; no Git queried',status='ALL_THREE_UNCHANGED_ACTUAL_TWIST_INCIDENCE_TARGETS_KERNEL_STD3_SAFETY_PASS',modelBaselineIntersectionTarget_proved=True,insidePCollisionTarget_proved=True,retainedSignedIsolationLedgerTarget_proved=True,exact_expanded_literal_original_consumers_proved=True,immutable_spec_byte_identical=True,spec_sha256=freeze['sha256'],all_real_q_both_sign_model_calculation_proved=True,inside_P_exact_original_sourcePoint_and_patch_baseline_iff=True,true_retained_SAME_A_left_and_right_matches_explicit=True,whole_g_sphere_native_sheet_correspondence_explicit=True,desired_hOther_not_assumed=True,retained_midpoint_supplier_consumed_not_reproved=True,whole_other_sheet_closed_from_compact_sphere=True,other_sheet_complement_intersected_before_fitting=True,one_original_room_and_one_U_and_one_fitting_for_both_signs=True,whole_other_sheet_avoidance_entire_rectangle=True,all_original_z_in_complexLens_collision_iff=True,genuinely_modified_patch_misses_entire_original_beta_image=True,whole_open_V_original_beta_germs_preserved=True,exact_time_oldSource_and_sourceReadout_retained=True,original_native_e1_canonical_mark_retained=True,whole_beta_injectivity_assumed=False,successful_room_U_scale_fitting_or_collision_assumed=False,C4_global_beta_insertion_duplicated=False,global_selfPairs_ledger_proved=False,global_first_sheet_ledger_proved=False,native_new_crossing_oriented_sign_proved=False,model_Euler_sign_identified_with_new_crossing_sign=False,new_prescribed_collar_proved=False,canonical_integer_change_proved=False,DET_or_Poincare_claim=False,raw_targets_frozen_before_core=True,target_freeze=freeze,all_owned_declarations=total,module_counts=counts,private_generated_included=True,private_present=sum(x.split('\t')[2]=='true' for x in audit),generated_present=sum(x.split('\t')[3]=='true' for x in audit),allowed_axioms=['propext','Classical.choice','Quot.sound'],rejected=['owned axiom','unsafe','partial','implementedBy'],selected_warning_count=0,official_compiler=version,official_compiler_sha256=sha(pathlib.Path(config['lean'])),selected_builds=selected,preserved_failed_builds=failed,preserved_other_successes=oldpasses,final_gate=gate,per_build_limits=dict(seconds=240,heartbeats=8000000,RSS_bytes=5*1024**3),bounded_task_seconds=1800,final_gate_finished_at=gr['finished_at'],timing=timing,checkpoint1_sha256=sha(root/'CHECKPOINT1.json'),checkpoint2_sha256=sha(root/'CHECKPOINT2.json'),remaining_dag=str(root/'REMAINING_DAG.json'),remaining_dag_sha256=sha(root/'REMAINING_DAG.json'),HOST_COMMIT_FILES_sha256=sha(root/'HOST_COMMIT_FILES.json'),direct_supplier_sources_objects_receipts_and_resolution_verified=True,direct_supplier_count=len(read(root/'provenance/DIRECT_SUPPLIERS.json')),full_library_hash_sweep=False,dependencies_rebuilt=False,git_used=False,models_dispatched=False,foreign_writes=False,pushed=False)
seal(root/'RECEIPT.json',receipt)
artifacts=[dict(path=str(p),sha256=sha(p),bytes=p.stat().st_size) for p in sorted(root.rglob('*')) if p.is_file() and not local_only(p) and p.name!='MANIFEST.json']
seal(root/'MANIFEST.json',dict(status=receipt['status'],scope=str(root),artifacts=artifacts))
assert set(files)=={str(p.relative_to(root)) for p in root.rglob('*') if p.is_file() and not local_only(p)}
print('PASS all THREE byte-identical actual incidence targets and expanded original consumers; ALL'+str(total)+' std3/safety; '+str(len(selected))+' modules; zero selected warnings; failures preserved: '+str(len(failed)))
print('Remaining: actual global-map ledger composition (root/C4), native new-crossing transversality/oriented sign, NEW prescribed collar and canonical framing/integer comparison. No original global theorem claim.')
