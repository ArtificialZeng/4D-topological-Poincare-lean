#!/usr/bin/env python3
"""Verify frozen exact target, actual author builds, and immutable host evidence."""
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
expected='950cde72b30148b01720e278394e8cbf8d751b02ee6c01e70c5ed51f18a87a71'
assert freeze['sha256']==freeze['unchanged_spec_sha256']==expected
assert sha(pathlib.Path(freeze['source']))==expected
spec=pathlib.Path('/Users/zeng/Lean4D-worktrees/codex-desk/research/git_codex/actual_integer_frequency_patch_spec/source/IntegerFrequencyPatchTarget.lean')
assert sha(spec)==expected
assert sha(pathlib.Path(freeze['receipt']))==freeze['receipt_sha256']
fr=read(pathlib.Path(freeze['receipt']))
assert fr['exit_code']==0 and fr['source_sha256']==expected
assert fr['finished_at']<read(root/'build/FrequencyDifferential-001.json')['started_at']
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
gate=by_module['AuditIntegerFrequencyPatch'][0];gr=by_module['AuditIntegerFrequencyPatch'][1]
log=pathlib.Path(gate['log']).read_text()
for marker in ['UNCHANGED_ALL_INTEGER_FREQUENCY_GEOMETRY_INCIDENCE_AND_EXPANDED_RAW_CONSUMER_ALL_OWNED_STD3_SAFETY_PASS','ZERO_AND_NEGATIVE_FREQUENCIES_ACTUAL_FINITE_ADDED_SET_AND_EVERY_CROSSING_BIJECTIVE_PASS','NO_DESIRED_GEOMETRY_FINITE_TRANSVERSE_WINDING_INPUT_OR_FRAMING_INTEGER_CLAIM']:assert marker in log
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
assert len(suppliers)==8
for x in suppliers:
    for k in ['source','receipt','olean']:assert sha(pathlib.Path(x[k]))==x[k+'_sha256'],(x['module'],k)
    rr=read(pathlib.Path(x['receipt']))
    assert rr['exit_code']==0 and rr['source_sha256']==x['source_sha256'] and rr['olean_sha256']==x['olean_sha256']
    resolved=next(pathlib.Path(p)/(x['module']+'.olean') for p in config['LEAN_PATH'].split(':') if (pathlib.Path(p)/(x['module']+'.olean')).is_file())
    assert sha(resolved)==x['olean_sha256'],(x['module'],str(resolved))
trig=read(root/'provenance/TRIG_API_PIN.json')
for k in ['source','olean']:assert sha(pathlib.Path(trig[k]))==trig[k+'_sha256']
resolved=next(pathlib.Path(p)/(trig['module'].replace('.','/')+'.olean') for p in config['LEAN_PATH'].split(':') if (pathlib.Path(p)/(trig['module'].replace('.','/')+'.olean')).is_file())
assert sha(resolved)==trig['olean_sha256']
cp1=read(root/'CHECKPOINT1.json')
assert cp1['integerFrequencyGeometryTarget_proved'] and cp1['all_integers_including_zero_and_negative'] and cp1['all_owned_count']==34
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
seal(root/'CHECKPOINT2.json',dict(status='ALL_INTEGER_GEOMETRY_FINITE_INCIDENCE_AND_EXPANDED_RAW_CONSUMER_ALL_OWNED_STD3_SAFETY_PASS',integerFrequencyGeometryTarget_proved=True,integerFrequencyIncidenceTarget_proved=True,integerFrequencyPatchTarget_proved=True,all_integers_including_zero_and_negative=True,zero_frequency_added_set_empty_proved=True,actual_finite_added_source_derived_not_assumed=True,every_actual_added_crossing_derivative_bijective=True,all_owned_count=total,gate=gate,modules=selected))
local_only=lambda p:any(part.endswith('objects') for part in p.relative_to(root).parts)
future={'HOST_COMMIT_FILES.json','RECEIPT.json','MANIFEST.json'}
files=sorted({str(p.relative_to(root)) for p in root.rglob('*') if p.is_file() and not local_only(p)}|future)
no_self={'HOST_COMMIT_FILES.json','RECEIPT.json','MANIFEST.json'}
payload=[dict(path=f,sha256=sha(root/f),bytes=(root/f).stat().st_size) for f in files if f not in no_self]
seal(root/'HOST_COMMIT_FILES.json',dict(scope=str(root),paths=files,files=payload,excluded=['objects/','checkpoint1_objects/'],host_is_commit_owner=True,author_git_used=False,author_commit_sha=None,hash_self_reference_exclusions=sorted(no_self),exclusion_explanation='RECEIPT pins this list; MANIFEST pins receipt and list. Object binaries are local-only.'))
receipt=dict(task='CX-CODEX2-ACTUAL-INTEGER-FREQUENCY-TWIST-PATCH',contract=start['contract'],contract_source='user dispatch; no Git queried',status='UNCHANGED_ALL_INTEGER_GEOMETRY_FINITE_INCIDENCE_AND_EXPANDED_RAW_CONSUMER_KERNEL_STD3_SAFETY_PASS',integerFrequencyGeometryTarget_proved=True,integerFrequencyIncidenceTarget_proved=True,integerFrequencyPatchTarget_proved=True,all_integers_including_zero_and_negative=True,exact_raw_and_full_expanded_literal_conjunction_consumers_proved=True,immutable_spec_byte_identical=True,spec_sha256=expected,original_amplitude_flat_clock_Plane_Four_coordinates_retained=True,zero_frequency_baseline_and_one_frequency_original_patch_equalities=True,global_smoothness_rank_two_and_nonnegative_vertical_injectivity_proved=True,actual_compact_rectangle_embedding_proved=True,original_support_container_containment_and_fixed_open_germs=True,original_bottom_values_tangent_and_actual_angle_dependent_inward_derivative=True,actual_global_derivative_speed_two_pi_m_flatTime_deriv_proved=True,whole_rectangle_sheet_incidence_iff_proved=True,actual_addedSource_equality_and_finiteness_proved=True,zero_frequency_added_source_empty_proved=True,integer_levels_bounded_and_unique_by_original_strict_flat_clock=True,at_every_actual_added_point_frequency_nonzero_and_clock_derivative_positive=True,actual_sheet_reading_derivative_and_bijectivity_every_added_point=True,successful_geometry_finite_transverse_winding_inputs=False,source_circle_winding_substituted=False,Boundaryless_or_new_manifold_assumption=False,native_normal_quotient_index_original_insertion_global_ledger_proved=False,prescribed_Whitney_integer_or_framing_zero_or_iteration_claim=False,DET_or_Poincare_claim=False,target_frozen_before_core=True,target_freeze=freeze,all_owned_declarations=total,module_counts=counts,private_generated_included=True,private_present=sum(x.split('\t')[2]=='true' for x in audit),generated_present=sum(x.split('\t')[3]=='true' for x in audit),allowed_axioms=['propext','Classical.choice','Quot.sound'],rejected=['sorryAx','owned axiom','unsafe','partial','implementedBy'],selected_warning_count=0,official_compiler=compiler,selected_builds=selected,preserved_failed_builds=failed,preserved_other_successes=oldpasses,final_gate=gate,per_build_limits=dict(seconds=240,heartbeats=8000000,RSS_bytes=5*1024**3),bounded_task_seconds=start['bounded_task_seconds'],final_gate_finished_at=gr['finished_at'],timing=timing,checkpoint1_sha256=sha(root/'CHECKPOINT1.json'),checkpoint2_sha256=sha(root/'CHECKPOINT2.json'),remaining_dag=str(root/'REMAINING_DAG.json'),remaining_dag_sha256=sha(root/'REMAINING_DAG.json'),HOST_COMMIT_FILES_sha256=sha(root/'HOST_COMMIT_FILES.json'),direct_supplier_sources_objects_receipts_and_resolution_verified=True,direct_supplier_count=len(suppliers),existing_mathlib_trig_API_source_object_resolution_verified=True,selected_local_dependency_build_order_verified=True,full_library_hash_sweep=False,dependencies_rebuilt=False,git_used=False,models_dispatched=False,UI_used=False,network_or_account_changes=False,foreign_writes=False,pushed=False,successor_started=False)
seal(root/'RECEIPT.json',receipt)
artifacts=[dict(path=str(p),sha256=sha(p),bytes=p.stat().st_size) for p in sorted(root.rglob('*')) if p.is_file() and not local_only(p) and p.name!='MANIFEST.json']
seal(root/'MANIFEST.json',dict(status=receipt['status'],scope=str(root),artifacts=artifacts))
assert set(files)=={str(p.relative_to(root)) for p in root.rglob('*') if p.is_file() and not local_only(p)}
print('PASS unchanged all-integer geometry/incidence/full target and expanded literal raw consumer; ALL'+str(total)+' std3/safety; '+str(len(selected))+' modules; zero selected warnings; preserved failures '+str(len(failed)))
print('Remaining: actual native quotient/index, original native room fitting/insertion and global ledger, prescribed whole-boundary integer/framing comparison, iteration, Whitney/DET and original theorem. No successor started.')
