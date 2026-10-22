#!/usr/bin/env python3
"""Verify frozen original target, actual bounded builds, and immutable host packet."""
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
expected='f6cfde87cef5c6ccce140f45404153ec426de48afd524968f0f3c9ae4ce51c54'
assert freeze['sha256']==freeze['unchanged_spec_sha256']==expected
assert sha(pathlib.Path(freeze['source']))==expected
spec=pathlib.Path('/Users/zeng/Lean4D-worktrees/codex-desk/research/git_codex/actual_integer_global_insertion_spec/source/IntegerGlobalTarget.lean')
assert sha(spec)==expected
assert sha(pathlib.Path(freeze['receipt']))==freeze['receipt_sha256']
fr=read(pathlib.Path(freeze['receipt']))
assert fr['exit_code']==0 and fr['source_sha256']==expected
assert fr['finished_at']<read(root/'build/IntegerFitting-001.json')['started_at']
config=read(root/'environment/environment.json')
assert config['LEAN_PATH'].split(':')[0]==str(root/'objects')
selected=[];selected_paths=set();by_module={}
for source in sorted((root/'source').glob('*.lean')):
    assert not re.search(r'\b(sorry|admit|sorryAx)\b',source.read_text()),source
    attempts=[(p,read(p)) for p in (root/'build').glob(source.stem+'-*.json')]
    p,r=max(((p,r) for p,r in attempts if r['exit_code']==0 and r['source_sha256']==sha(source)),key=lambda x:x[0].name)
    for field,h in [('source_snapshot','source_snapshot_sha256'),('log_path','log_sha256'),('environment_snapshot','environment_sha256'),('olean_path','olean_sha256')]:assert sha(pathlib.Path(r[field]))==r[h],(source,field)
    assert r['source_sha256_after']==sha(source) and r['watchdog_reason'] is None
    assert r['environment_sha256']==r['environment_sha256_after']==sha(root/'environment/environment.json')
    assert ': warning:' not in pathlib.Path(r['log_path']).read_text(),p
    selected_paths.add(p)
    entry=dict(module=source.stem,source=str(source),source_sha256=sha(source),receipt=str(p),receipt_sha256=sha(p),olean=r['olean_path'],olean_sha256=r['olean_sha256'],log=r['log_path'],log_sha256=r['log_sha256'],peak_rss_bytes=r['peak_rss_bytes'])
    selected.append(entry);by_module[source.stem]=(entry,r)
for m,(entry,r) in by_module.items():
    for parent in re.findall(r'^import (\w+)$',pathlib.Path(entry['source']).read_text(),re.M):
        if parent in by_module:assert by_module[parent][1]['finished_at']<=r['started_at'],(m,parent)
gate=by_module['AuditIntegerGlobalInsertion'][0];gr=by_module['AuditIntegerGlobalInsertion'][1]
log=pathlib.Path(gate['log']).read_text()
for marker in ['UNCHANGED_ORIGINAL_ALL_INTEGER_GLOBAL_INSERTION_AND_FULL_LITERAL_CONSUMER_ALL_OWNED_STD3_SAFETY_PASS','TRUE_OPEN_PLATEAU_NATIVE_DERIVATIVE_WHOLE_LENS_REGULARITY_AND_AMBIENT_COMPLEMENT_CORNERS_PASS','INTEGER_POSTINSERTION_LEDGER_NATIVE_SHEET_TRANSVERSALITY_AND_FRAMING_INTEGER_REMAIN_SEPARATE']:assert marker in log
counts={m:int(n) for m,n in re.findall(r'^MODULE\t(\S+)\t(\d+)$',log,re.M)}
audit=re.findall(r'^AUDIT\t[^\n]+$',log,re.M)
total=int(re.search(r'^COUNT\t(\d+)$',log,re.M)[1])
assert total==sum(counts.values())==len(audit) and set(counts)==set(by_module)
for entry,r in by_module.values():assert r['finished_at']<=gr['finished_at']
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
    entry=dict(receipt=str(p),sha256=sha(p),exit_code=r['exit_code'],watchdog_reason=r['watchdog_reason'],source_snapshot=r['source_snapshot'],source_sha256=r['source_sha256'],log=r['log_path'],log_sha256=r['log_sha256'],warnings=pathlib.Path(r['log_path']).read_text().count(': warning:'))
    if r['exit_code']!=0:failed.append(entry)
    elif p not in selected_paths:oldpasses.append(entry)
suppliers=read(root/'provenance/DIRECT_SUPPLIERS.json')
assert len(suppliers)==15
for x in suppliers:
    for k in ['source','receipt','olean']:assert sha(pathlib.Path(x[k]))==x[k+'_sha256'],(x['module'],k)
    rr=read(pathlib.Path(x['receipt']))
    assert rr['exit_code']==0 and rr['source_sha256']==x['source_sha256'] and rr['olean_sha256']==x['olean_sha256']
    resolved=next(pathlib.Path(p)/(x['module']+'.olean') for p in config['LEAN_PATH'].split(':') if (pathlib.Path(p)/(x['module']+'.olean')).is_file())
    assert sha(resolved)==x['olean_sha256'],(x['module'],str(resolved))
for x in read(root/'provenance/SPEC_SOURCE_PINS.json')['sources']:assert sha(pathlib.Path(x['path']))==x['sha256'],x['path']
cp1=read(root/'CHECKPOINT1.json')
assert cp1['original_room_selected_once'] and cp1['original_exterior_isolation_produced'] and cp1['integer_dependent_true_fitting_and_negative_extension_proved'] and cp1['all_owned_count']==31
for e in cp1['modules']:
    assert sha(root/'checkpoint1_objects'/(e['module']+'.olean'))==e['olean_sha256']
    assert sha(pathlib.Path(e['receipt']))==e['receipt_sha256']
    r=read(pathlib.Path(e['receipt']));assert r['exit_code']==0 and r['source_sha256']==e['source_sha256']
version=(root/'provenance/lean-version.txt').read_text().strip();compiler=read(root/'provenance/COMPILER_CHECK.json')
assert 'version 4.35.0,' in version and 'Release' in version
assert compiler['version']==version and compiler['exit_code']==0 and compiler['sha256']==sha(pathlib.Path(config['lean']))
start=read(root/'provenance/START.json');timing=read(root/'provenance/DELIVERY_TIME.json')
parse=lambda x:datetime.datetime.fromisoformat(x.replace('Z','+00:00'))
assert parse(gr['finished_at'])<parse(start['deadline']) and parse(timing['prepared_at'])<parse(start['deadline'])
remaining=read(root/'REMAINING_DAG.json')
assert remaining['local_contract']=='COMPLETE_BOTH_CHECKPOINTS' and remaining['integerPostInsertionLedger_status']=='DEFINITION_ONLY_NOT_PROVED_NOT_AN_INPUT'
seal(root/'CHECKPOINT2.json',dict(status='UNCHANGED_ORIGINAL_ALL_INTEGER_GLOBAL_INSERTION_AND_FULL_LITERAL_CONSUMER_ALL_OWNED_STD3_SAFETY_PASS',integerGlobalInsertionTarget_proved=True,fully_expanded_original_A_E_W_F_N_B_U_m_consumer_proved=True,actual_2D_open_plateau_and_native_derivative_proved=True,whole_lens_native_regularity_and_old_boundary_proved=True,global_support_and_entire_physical_complement_and_corner_germs_proved=True,integerPostInsertionLedger_proved=False,native_disk_sheet_transversality_proved=False,all_owned_count=total,gate=gate,modules=selected))
local_only=lambda p:any(part.endswith('objects') for part in p.relative_to(root).parts)
future={'HOST_COMMIT_FILES.json','RECEIPT.json','MANIFEST.json'}
files=sorted({str(p.relative_to(root)) for p in root.rglob('*') if p.is_file() and not local_only(p)}|future)
no_self={'HOST_COMMIT_FILES.json','RECEIPT.json','MANIFEST.json'}
payload=[dict(path=f,sha256=sha(root/f),bytes=(root/f).stat().st_size) for f in files if f not in no_self]
seal(root/'HOST_COMMIT_FILES.json',dict(scope=str(root),paths=files,files=payload,excluded=['objects/','checkpoint1_objects/'],host_is_commit_owner=True,author_git_used=False,author_commit_sha=None,hash_self_reference_exclusions=sorted(no_self),exclusion_explanation='RECEIPT pins this list; MANIFEST pins receipt and list. Object binaries are local-only.'))
receipt=dict(task='CX-CODEX2-ACTUAL-INTEGER-GLOBAL-INSERTION',contract=start['contract'],contract_source='user dispatch; no Git queried',status='UNCHANGED_ORIGINAL_ALL_INTEGER_GLOBAL_INSERTION_AND_FULL_LITERAL_CONSUMER_KERNEL_STD3_SAFETY_PASS',integerGlobalInsertionTarget_proved=True,exact_raw_and_literal_original_and_fully_expanded_consumers_proved=True,immutable_spec_byte_identical=True,spec_sha256=expected,original_A_E_W_F_N_B_U_then_integer_quantifier_order_retained=True,original_room_selected_once_and_exterior_isolation_produced=True,Ui_open_contains_original_midpoint_and_subset_requested_U=True,true_integer_dependent_fit_and_actual_negative_strip_produced=True,no_common_scale_for_all_integers_asserted=True,literal_multiReplacement_globally_smooth=True,whole_complexLens_native_rank_and_interiority=True,original_full_boundary_values_and_both_ambient_corner_germs=True,global_old_equality_off_compact_source_support=True,entire_physical_complement_ambient_old_germs_including_gluing_sides=True,Vg_exactly_D_intersect_v_gt_negative_eta_half=True,actual_2D_open_plateau_contains_entire_rectangle=True,uncut_equality_and_ambient_germ_on_all_plateau=True,actual_chart_inverse_and_native_derivative_with_target_fiber_cast=True,exact_first_sheet_incidence_on_rectangle_and_finite_sourceMap_addedSource_image=True,zero_frequency_replacement_globally_old=True,completed_integer_model_reused_not_reproved=True,negative_frequency_not_identified_with_old_Bool_plus=True,successful_global_map_fit_isolation_finite_transverse_inputs=False,chart_source_convexity_assumed=False,Boundaryless_X_assumed=False,integerPostInsertionLedger_proved=False,native_disk_sheet_IsCompl_or_self_transversality_new_map_proved=False,second_whole_sheet_avoidance_from_arbitrary_B_U_claim=False,uncut_equality_on_entire_negative_cutoff_D_claim=False,prescribed_Whitney_integer_framing_zero_old_OpenWholeCollar_inheritance_DET_Poincare_claim=False,target_freeze=freeze,all_owned_declarations=total,module_counts=counts,private_generated_included=True,private_present=sum(x.split('\t')[2]=='true' for x in audit),generated_present=sum(x.split('\t')[3]=='true' for x in audit),allowed_axioms=['propext','Classical.choice','Quot.sound'],rejected=['sorryAx','owned axiom','unsafe','partial','implementedBy'],selected_warning_count=0,official_compiler=compiler,selected_builds=selected,preserved_failed_builds=failed,preserved_other_successes=oldpasses,setup_failure='provenance/SETUP_FAILURE_001.json',final_gate=gate,per_build_limits=dict(seconds=240,heartbeats=8000000,RSS_bytes=5*1024**3),bounded_task_seconds=start['bounded_task_seconds'],final_gate_finished_at=gr['finished_at'],timing=timing,checkpoint1_sha256=sha(root/'CHECKPOINT1.json'),checkpoint2_sha256=sha(root/'CHECKPOINT2.json'),remaining_dag=str(root/'REMAINING_DAG.json'),remaining_dag_sha256=sha(root/'REMAINING_DAG.json'),HOST_COMMIT_FILES_sha256=sha(root/'HOST_COMMIT_FILES.json'),direct_supplier_sources_objects_receipts_and_resolution_verified=True,direct_supplier_count=len(suppliers),specification_proof_pattern_pins_unchanged=True,selected_local_dependency_build_order_verified=True,full_library_hash_sweep=False,dependencies_rebuilt=False,git_used=False,models_dispatched=False,UI_used=False,network_or_account_changes=False,foreign_writes=False,pushed=False,successor_started=False)
seal(root/'RECEIPT.json',receipt)
artifacts=[dict(path=str(p),sha256=sha(p),bytes=p.stat().st_size) for p in sorted(root.rglob('*')) if p.is_file() and not local_only(p) and p.name!='MANIFEST.json']
seal(root/'MANIFEST.json',dict(status=receipt['status'],scope=str(root),artifacts=artifacts))
assert set(files)=={str(p.relative_to(root)) for p in root.rglob('*') if p.is_file() and not local_only(p)}
print('PASS unchanged original all-integer global insertion and fully expanded literal consumer; ALL'+str(total)+' std3/safety; '+str(len(selected))+' modules; zero selected warnings; preserved failures '+str(len(failed)))
print('Remaining: exact integer collision/selfpair/whole-sheet ledger, native disk-sheet transversality, prescribed quotient/index and whole-boundary framing comparison, new collar/section and iteration, Whitney/DET and original theorem. No successor started.')
