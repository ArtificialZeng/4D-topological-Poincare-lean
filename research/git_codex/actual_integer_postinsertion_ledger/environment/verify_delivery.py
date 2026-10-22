#!/usr/bin/env python3
"""Verify unchanged exact targets, kernel evidence, and immutable author handoff."""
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
expected='f1429278a1921420b6bc6753155541cecf2a02639c35fb2bedf456a2d8e70207'
assert freeze['sha256']==freeze['unchanged_spec_sha256']==expected
assert sha(pathlib.Path(freeze['source']))==expected
spec=pathlib.Path('/Users/zeng/Lean4D-worktrees/codex-desk/research/git_codex/actual_integer_ledger_next_spec/source/IntegerLedgerTarget.lean')
assert sha(spec)==expected and sha(pathlib.Path(freeze['receipt']))==freeze['receipt_sha256']
fr=read(pathlib.Path(freeze['receipt']))
assert fr['exit_code']==0 and fr['source_sha256']==expected
assert fr['finished_at']<read(root/'build/IntegerCollision-001.json')['started_at']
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
# L1-L4 precede L5, and L5 precedes the original-data final assembly.
assert by_module['IntegerWholeSheets'][1]['finished_at']<by_module['IntegerModelComplement'][1]['started_at']
assert by_module['IntegerNativeCrossings'][1]['finished_at']<by_module['IntegerLedgerAssembly'][1]['started_at']
gate=by_module['AuditIntegerLedger'][0];gr=by_module['AuditIntegerLedger'][1];log=pathlib.Path(gate['log']).read_text()
for marker in ['BOTH_UNCHANGED_INTEGER_LEDGER_CROSSING_TARGETS_AND_FULL_LITERAL_ORIGINAL_CONSUMER_ALL_OWNED_STD3_SAFETY_PASS','ORIGINAL_RETAINED_FAMILY_AVOIDANCE_PRODUCED_SAME_INSERTION_WITNESSES_EVERY_ACTUAL_ADDED_NATIVE_CROSSING_PASS','NO_BOUNDARYLESS_X_BOOL_MIRROR_COMMON_WITNESS_OR_CANONICAL_FRAMING_CLAIM']:assert marker in log
counts={m:int(n) for m,n in re.findall(r'^MODULE\t(\S+)\t(\d+)$',log,re.M)}
audit=re.findall(r'^AUDIT\t[^\n]+$',log,re.M);total=int(re.search(r'^COUNT\t(\d+)$',log,re.M)[1])
assert total==sum(counts.values())==len(audit) and set(counts)==set(by_module)
for entry,r in by_module.values():assert r['finished_at']<=gr['finished_at']
failed=[];oldpasses=[]
for p in sorted((root/'build').glob('*.json')):
    r=read(p)
    for field,h in [('source_snapshot','source_snapshot_sha256'),('log_path','log_sha256'),('environment_snapshot','environment_sha256')]:assert sha(pathlib.Path(r[field]))==r[h],(p,field)
    assert r['source_sha256']==r['source_sha256_after']==r['source_snapshot_sha256']
    assert r['environment_sha256']==r['environment_sha256_after'] and r['wrapper_sha256']==sha(root/'environment/build.py')
    assert r['command'][0]==config['lean'] and '-DmaxHeartbeats=8000000' in r['command']
    cfg=read(pathlib.Path(r['environment_snapshot']))
    assert cfg['watchdog']['timeout_seconds']==240 and cfg['watchdog']['rss_limit_bytes']==5*1024**3
    entry=dict(receipt=str(p),sha256=sha(p),exit_code=r['exit_code'],watchdog_reason=r['watchdog_reason'],source_snapshot=r['source_snapshot'],source_sha256=r['source_sha256'],log=r['log_path'],log_sha256=r['log_sha256'],warnings=pathlib.Path(r['log_path']).read_text().count(': warning:'))
    if r['exit_code']!=0:failed.append(entry)
    elif p not in selected_paths:oldpasses.append(entry)
suppliers=read(root/'provenance/DIRECT_SUPPLIERS.json');assert len(suppliers)==18
for x in suppliers:
    for k in ['source','receipt','olean']:assert sha(pathlib.Path(x[k]))==x[k+'_sha256'],(x['module'],k)
    rr=read(pathlib.Path(x['receipt']))
    assert rr['exit_code']==0 and rr['source_sha256']==x['source_sha256'] and rr['olean_sha256']==x['olean_sha256']
    resolved=next(pathlib.Path(p)/(x['module']+'.olean') for p in config['LEAN_PATH'].split(':') if (pathlib.Path(p)/(x['module']+'.olean')).is_file())
    assert sha(resolved)==x['olean_sha256'],(x['module'],str(resolved))
for x in read(root/'provenance/SPEC_SOURCE_PINS.json')['files']:assert sha(pathlib.Path(x['path']))==x['sha256'],x['path']
for n,count in [(1,28),(2,32)]:
    cp=read(root/f'CHECKPOINT{n}.json');assert cp['all_owned_count']==count
    for e in cp['modules']:
        assert sha(root/f'checkpoint{n}_objects'/(e['module']+'.olean'))==e['olean_sha256']
        assert sha(pathlib.Path(e['receipt']))==e['receipt_sha256']
        r=read(pathlib.Path(e['receipt']));assert r['exit_code']==0 and r['source_sha256']==e['source_sha256']
version=(root/'provenance/lean-version.txt').read_text().strip();compiler=read(root/'provenance/COMPILER_CHECK.json')
assert 'version 4.35.0,' in version and 'Release' in version
assert compiler['version']==version and compiler['exit_code']==0 and compiler['sha256']==sha(pathlib.Path(config['lean']))
start=read(root/'provenance/START.json');timing=read(root/'provenance/DELIVERY_TIME.json')
parse=lambda x:datetime.datetime.fromisoformat(x.replace('Z','+00:00'))
assert parse(gr['finished_at'])<parse(start['deadline']) and parse(timing['prepared_at'])<parse(start['deadline'])
remaining=read(root/'REMAINING_DAG.json');assert remaining['local_contract']=='COMPLETE_L1_L6' and remaining['both_frozen_targets_proved']
seal(root/'CHECKPOINT3.json',dict(status='BOTH_UNCHANGED_INTEGER_LEDGER_CROSSING_TARGETS_AND_FULL_LITERAL_ORIGINAL_CONSUMER_ALL_OWNED_STD3_SAFETY_PASS',nativeIntegerSheetCrossingTarget_proved=True,retainedIntegerLedgerCrossingTarget_proved=True,integerPostInsertionLedger_proved=True,original_retained_family_avoidance_produced=True,original_insertion_supplier_called_once_on_Ukeep=True,very_same_room_Ui_tau_epsilon_eta_V_D_Vg_multiReplacement_retained=True,expanded_original_ledger_and_native_crossing_consumers_proved=True,all_owned_count=total,gate=gate,modules=selected))
local_only=lambda p:any(part.endswith('objects') for part in p.relative_to(root).parts)
future={'HOST_COMMIT_FILES.json','RECEIPT.json','MANIFEST.json'}
files=sorted({str(p.relative_to(root)) for p in root.rglob('*') if p.is_file() and not local_only(p)}|future)
no_self={'HOST_COMMIT_FILES.json','RECEIPT.json','MANIFEST.json'}
payload=[dict(path=f,sha256=sha(root/f),bytes=(root/f).stat().st_size) for f in files if f not in no_self]
seal(root/'HOST_COMMIT_FILES.json',dict(scope=str(root),paths=files,files=payload,excluded=['objects/','checkpoint1_objects/','checkpoint2_objects/'],host_is_commit_owner=True,author_git_used=False,author_commit_sha=None,hash_self_reference_exclusions=sorted(no_self),exclusion_explanation='RECEIPT pins this list; MANIFEST pins receipt and list. Object binaries are local-only.'))
receipt=dict(task='CX-CODEX2-ACTUAL-INTEGER-POSTINSERTION-LEDGER',contract=start['contract'],contract_source='user dispatch; no Git queried',status='BOTH_UNCHANGED_INTEGER_LEDGER_CROSSING_TARGETS_AND_FULL_LITERAL_ORIGINAL_CONSUMER_KERNEL_STD3_SAFETY_PASS',nativeIntegerSheetCrossingTarget_proved=True,retainedIntegerLedgerCrossingTarget_proved=True,integerPostInsertionLedger_proved=True,immutable_spec_byte_identical=True,spec_sha256=expected,L1_literal_all_integer_baseline_classifier=True,L2_actual_original_collar_and_exterior_collision_classifier=True,L3_exact_selfPairs_old_endpoints_and_ambient_pair_germs_native_SELF_genericity=True,L4_whole_both_sheet_ledgers_and_old_added_source_exclusion=True,L5_original_whole_sphere_native_IsCompl_at_EVERY_added_point=True,L6_raw_original_retained_family_assembly=True,explicit_frontier_InjOn_proved=True,original_signed_family_midpoint_and_closed_second_sphere_used_to_produce_avoidance=True,insertion_producer_called_once_on_U_intersect_second_sphere_complement=True,all_previous_literal_multiReplacement_and_fitting_insertion_witnesses_retained=True,actual_sphere_parameter_time_tau_epsilon_q_and_epsilon_half=True,actual_meeting_equality_and_dependent_tangent_transport_retained=True,existing_generic_nativeSelfTransverse_and_no_triples_helpers_reused=True,existing_generic_range_complement_original_sphere_range_and_inverse_source_derivative_helpers_reused=True,open_plateau_native_derivative_consumed_not_full_D_equality=True,source_image_and_ambient_germs_distinguished=True,all_integer_local_model_and_global_fitting_reused_not_reproved=True,negative_m_not_old_Bool_mirror=True,q_first_coordinate_not_assumed_tau=True,raw_desired_ledger_map_room_avoidance_native_complement_inputs=False,Boundaryless_X_assumed=False,oriented_sign_or_canonical_framing_integer_claim=False,common_room_common_epsilon_or_zero_framing_consumer_duplicated=False,old_OpenWholeCollar_inheritance_DET_original_Poincare_claim=False,target_frozen_before_core=True,target_freeze=freeze,all_owned_declarations=total,module_counts=counts,private_generated_included=True,private_present=sum(x.split('\t')[2]=='true' for x in audit),generated_present=sum(x.split('\t')[3]=='true' for x in audit),allowed_axioms=['propext','Classical.choice','Quot.sound'],rejected=['sorryAx','owned axiom','unsafe','partial','implementedBy'],selected_warning_count=0,official_compiler=compiler,selected_builds=selected,preserved_failed_builds=failed,preserved_other_successes=oldpasses,final_gate=gate,per_build_limits=dict(seconds=240,heartbeats=8000000,RSS_bytes=5*1024**3),bounded_task_seconds=start['bounded_task_seconds'],final_gate_finished_at=gr['finished_at'],timing=timing,checkpoint1_sha256=sha(root/'CHECKPOINT1.json'),checkpoint2_sha256=sha(root/'CHECKPOINT2.json'),checkpoint3_sha256=sha(root/'CHECKPOINT3.json'),remaining_dag=str(root/'REMAINING_DAG.json'),remaining_dag_sha256=sha(root/'REMAINING_DAG.json'),HOST_COMMIT_FILES_sha256=sha(root/'HOST_COMMIT_FILES.json'),direct_supplier_sources_objects_receipts_and_resolution_verified=True,direct_supplier_count=len(suppliers),specification_proof_pattern_pins_unchanged=True,selected_local_dependency_and_L1_L6_proof_order_verified=True,full_library_hash_sweep=False,dependencies_rebuilt=False,git_used=False,models_dispatched=False,UI_used=False,network_or_account_changes=False,foreign_writes=False,pushed=False,successor_started=False)
seal(root/'RECEIPT.json',receipt)
artifacts=[dict(path=str(p),sha256=sha(p),bytes=p.stat().st_size) for p in sorted(root.rglob('*')) if p.is_file() and not local_only(p) and p.name!='MANIFEST.json']
seal(root/'MANIFEST.json',dict(status=receipt['status'],scope=str(root),artifacts=artifacts))
assert set(files)=={str(p.relative_to(root)) for p in root.rglob('*') if p.is_file() and not local_only(p)}
print('PASS both unchanged integer ledger/crossing targets and fully expanded original retained consumer; ALL'+str(total)+' std3/safety; '+str(len(selected))+' modules; zero selected warnings; preserved failures '+str(len(failed)))
print('Remaining: new integer collar/prescribed section, canonical quotient/winding/Euler integer and framing comparison, oriented crossing signs, separate common-witness/zero-framing work, Whitney/DET/Casson/product and original theorem. No successor started.')
