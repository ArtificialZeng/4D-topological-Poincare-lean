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
assert freeze['sha256']==freeze['unchanged_spec_sha256']=='26e59b520a8b86f4e9c4d2f23351e70fe00970749b8020db02d101526c019e79'
assert sha(pathlib.Path(freeze['source']))==freeze['sha256']
assert sha(pathlib.Path(freeze['receipt']))==freeze['receipt_sha256']
fr=read(pathlib.Path(freeze['receipt']))
assert fr['exit_code']==0 and fr['source_sha256']==freeze['sha256']
assert fr['finished_at']<read(root/'build/ModelComplement-001.json')['started_at']
combined_freeze=read(root/'COMBINED_TARGET_FREEZE.json')
assert sha(pathlib.Path(combined_freeze['source']))==combined_freeze['sha256']
assert sha(pathlib.Path(combined_freeze['receipt']))==combined_freeze['receipt_sha256']
cfr=read(pathlib.Path(combined_freeze['receipt']))
assert cfr['exit_code']==0 and cfr['source_sha256']==combined_freeze['sha256']
assert cfr['finished_at']<read(root/'build/CrossingAssembly-001.json')['started_at']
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
gate=next(x for x in selected if x['module']=='AuditNativeSheetCrossing')
gr=read(pathlib.Path(gate['receipt']));log=pathlib.Path(gate['log']).read_text()
for marker in ['BOTH_UNCHANGED_NATIVE_SHEET_CROSSING_TARGETS_AND_SAME_LEDGER_EXPANDED_CONSUMERS_ALL_OWNED_STD3_SAFETY_PASS','ACTUAL_GLOBAL_REPLACEMENT_ORIGINAL_NORMALSLICE_NATIVE_COMPLEMENT_BOTH_SIGNS_PASS','NO_BOUNDARYLESS_X_OR_AMBIENT_ORIENTATION_INTEGER_CLAIM']:assert marker in log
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
        assert x['module']=='SheetCrossingTarget' and x['source_sha256']==freeze['sha256']
cp1=read(root/'CHECKPOINT1.json')
assert cp1['scaled_model_complement_proved'] is True and cp1['actual_open_sheet_germ_original_sphere_range_proved'] is True
for e in cp1['modules']:
    assert sha(root/'checkpoint1_objects'/(e['module']+'.olean'))==e['olean_sha256']
    assert sha(pathlib.Path(e['receipt']))==e['receipt_sha256']
    r=read(pathlib.Path(e['receipt']));assert r['exit_code']==0 and r['source_sha256']==e['source_sha256']
version=(root/'provenance/lean-version.txt').read_text().strip()
assert 'version 4.35.0,' in version and 'Release' in version
start=read(root/'provenance/START.json');timing=read(root/'provenance/DELIVERY_TIME.json')
parse=lambda x:datetime.datetime.fromisoformat(x.replace('Z','+00:00'))
assert parse(gr['finished_at'])<parse(start['deadline']) and parse(timing['prepared_at'])<parse(start['deadline'])
seal(root/'CHECKPOINT2.json',dict(status='BOTH_UNCHANGED_NATIVE_CROSSING_TARGETS_AND_FROZEN_SAME_LEDGER_COMBINED_CONSUMER_ALL_OWNED_STD3_SAFETY_PASS',nativeSheetCrossingTarget_proved=True,originalNativeSheetCrossingTarget_proved=True,combinedLedgerNativeCrossingTarget_proved=True,all_owned_count=total,gate=gate,modules=selected))
local_only=lambda p:any(part.endswith('objects') for part in p.relative_to(root).parts)
future={'HOST_COMMIT_FILES.json','RECEIPT.json','MANIFEST.json'}
files=sorted({str(p.relative_to(root)) for p in root.rglob('*') if p.is_file() and not local_only(p)}|future)
# The receipt binds this hash list; the manifest binds both. No recursive self-hash.
no_self={'HOST_COMMIT_FILES.json','RECEIPT.json','MANIFEST.json'}
payload=[dict(path=f,sha256=sha(root/f),bytes=(root/f).stat().st_size) for f in files if f not in no_self]
seal(root/'HOST_COMMIT_FILES.json',dict(scope=str(root),paths=files,files=payload,excluded=['objects/','checkpoint1_objects/'],host_is_commit_owner=True,author_git_used=False,author_commit_sha=None,hash_self_reference_exclusions=sorted(no_self),exclusion_explanation='RECEIPT pins this list; MANIFEST pins receipt and this list. Objects are local-only.'))
receipt=dict(task='CX-CODEX2-ACTUAL-NATIVE-SHEET-CROSSING',contract=start['contract'],contract_source='user dispatch; no Git queried',status='BOTH_UNCHANGED_NATIVE_ORIGINAL_SHEET_CROSSING_TARGETS_AND_SAME_LEDGER_COMBINED_CONSUMER_KERNEL_STD3_SAFETY_PASS',nativeSheetCrossingTarget_proved=True,originalNativeSheetCrossingTarget_proved=True,combinedLedgerNativeCrossingTarget_proved=True,exact_expanded_literal_original_consumers_proved=True,immutable_spec_byte_identical=True,spec_sha256=freeze['sha256'],actual_original_normalSlice_meeting_equality_both_signs=True,actual_native_mfderiv_range_IsCompl_both_signs=True,explicit_tangentTransport_along_produced_meeting=True,actual_global_C4_replacement_retained=True,actual_complex_IPlane_source_and_original_halfspace_JFour_X_retained=True,local_target_any_actual_supplied_same_eta_open_D=True,existing_model_derivative_and_bijectivity_reused_not_reproved=True,normal_coordinates_2_3_and_tangential_reflection_1_retained=True,actual_open_sheet_germ_differentiated=True,original_whole_sphere_native_tangent_range_identified=True,sphere_chart_inverse_derivative_surjectivity_used=True,actual_room_native_derivative_injective_and_surjective_used=True,actual_inverse_source_derivative_surjectivity_proved_from_inverse_identity=True,actual_replacement_derivative_and_target_fiber_cast_used=True,BoundarylessManifold_X_assumed=False,desired_native_complement_or_arbitrary_sheet_plane_assumed=False,original_conditional_consumer_local_hypothesis_discharged=True,combined_raw_target_frozen_before_proof=True,combined_target_freeze=combined_freeze,very_same_global_ledger_room_tau_epsilon_eta_D_replacement=True,no_independent_existential_selection=True,whole_global_selfPairs_germs_genericity_and_sheet_ledgers_retained=True,new_ProtectedGenericDisk_for_old_collar_constructed=False,full_ambient_oriented_crossing_sign_proved=False,opposite_normal_Euler_indices_interpreted_as_opposite_crossing_signs=False,new_prescribed_whole_collar_or_section_proved=False,canonical_integer_change_or_Euler_excision_proved=False,DET_or_Poincare_claim=False,raw_targets_frozen_before_core=True,target_freeze=freeze,all_owned_declarations=total,module_counts=counts,private_generated_included=True,private_present=sum(x.split('\t')[2]=='true' for x in audit),generated_present=sum(x.split('\t')[3]=='true' for x in audit),allowed_axioms=['propext','Classical.choice','Quot.sound'],rejected=['sorryAx','owned axiom','unsafe','partial','implementedBy'],selected_warning_count=0,official_compiler=version,official_compiler_sha256=sha(pathlib.Path(config['lean'])),selected_builds=selected,preserved_failed_builds=failed,preserved_other_successes=oldpasses,failed_coherent_rebuild_log='environment/archive/rebuild-001-REBUILD.log',failed_coherent_rebuild_result='environment/archive/rebuild-001-REBUILD_RESULT.json',final_gate=gate,per_build_limits=dict(seconds=240,heartbeats=8000000,RSS_bytes=5*1024**3),bounded_task_seconds=1800,final_gate_finished_at=gr['finished_at'],timing=timing,checkpoint1_sha256=sha(root/'CHECKPOINT1.json'),checkpoint2_sha256=sha(root/'CHECKPOINT2.json'),remaining_dag=str(root/'REMAINING_DAG.json'),remaining_dag_sha256=sha(root/'REMAINING_DAG.json'),HOST_COMMIT_FILES_sha256=sha(root/'HOST_COMMIT_FILES.json'),direct_supplier_sources_objects_receipts_and_resolution_verified=True,direct_supplier_count=len(read(root/'provenance/DIRECT_SUPPLIERS.json')),full_library_hash_sweep=False,dependencies_rebuilt=False,git_used=False,models_dispatched=False,UI_used=False,foreign_writes=False,pushed=False,successor_started=False)
seal(root/'RECEIPT.json',receipt)
artifacts=[dict(path=str(p),sha256=sha(p),bytes=p.stat().st_size) for p in sorted(root.rglob('*')) if p.is_file() and not local_only(p) and p.name!='MANIFEST.json']
seal(root/'MANIFEST.json',dict(status=receipt['status'],scope=str(root),artifacts=artifacts))
assert set(files)=={str(p.relative_to(root)) for p in root.rglob('*') if p.is_file() and not local_only(p)}
print('PASS BOTH unchanged native sheet crossing targets and frozen SAME-ledger combined original consumer; ALL'+str(total)+' std3/safety; '+str(len(selected))+' modules; zero selected warnings; preserved failures '+str(len(failed)))
print('Remaining: full ambient orientation-sign comparison, NEW prescribed collar/section, canonical normal/Euler/excision/integer comparison, Whitney/DET and original theorem. No successor started.')
