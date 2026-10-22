#!/usr/bin/env python3
"""Verify the exact frozen targets, bounded author builds, and immutable handoff."""
import datetime, hashlib, json, pathlib, re
root=pathlib.Path(__file__).resolve().parent.parent
sha=lambda p:hashlib.sha256(p.read_bytes()).hexdigest()
read=lambda p:json.loads(p.read_text())
def seal(p,v):
    b=json.dumps(v,indent=2)+'\n'
    if p.exists(): assert p.read_text()==b,('immutable seal mismatch',str(p))
    else:
        with p.open('x') as f:f.write(b)
freeze=read(root/'provenance/TARGET_FREEZE.json')
expected='fc3ff8b9eac5014bf975a915c1e16b1aa251a721cc0fea828127f6046a042322'
assert freeze['target_sha256']==expected==sha(root/'source/InsertedCollarTarget.lean')
spec=pathlib.Path('/Users/zeng/Lean4D-worktrees/codex-desk/research/git_codex/actual_inserted_collar_next_spec/source/InsertedCollarTarget.lean')
assert sha(spec)==expected
frp=root/freeze['receipt'];fr=read(frp)
assert sha(frp)==freeze['receipt_sha256'] and fr['exit_code']==0 and fr['source_sha256']==expected
assert fr['finished_at']<read(root/'build/CornerGerms-001.json')['started_at']
combined=read(root/'provenance/COMBINED_TARGET_FREEZE.json')
assert sha(pathlib.Path(combined['source']))==combined['sha256']
assert sha(pathlib.Path(combined['receipt']))==combined['receipt_sha256']
cfr=read(pathlib.Path(combined['receipt']))
assert cfr['exit_code']==0 and cfr['source_sha256']==combined['sha256']
assert cfr['finished_at']<read(root/'build/InsertedCollarAssembly-001.json')['started_at']
config=read(root/'environment/environment.json')
assert config['LEAN_PATH'].split(':')[0]==str(root/'objects')
selected=[];selected_paths=set();by_module={}
for source in sorted((root/'source').glob('*.lean')):
    assert not re.search(r'\b(sorry|admit|sorryAx)\b',source.read_text()),source
    attempts=[(p,read(p)) for p in (root/'build').glob(source.stem+'-*.json')]
    p,r=max(((p,r) for p,r in attempts if r['exit_code']==0 and r['source_sha256']==sha(source)),key=lambda x:x[0].name)
    for field,h in [('source_snapshot','source_snapshot_sha256'),('log_path','log_sha256'),('environment_snapshot','environment_sha256'),('olean_path','olean_sha256')]:
        assert sha(pathlib.Path(r[field]))==r[h],(source,field)
    assert r['source_sha256_after']==sha(source) and r['watchdog_reason'] is None
    assert r['environment_sha256']==r['environment_sha256_after']==sha(root/'environment/environment.json')
    assert ': warning:' not in pathlib.Path(r['log_path']).read_text(),p
    selected_paths.add(p)
    entry=dict(module=source.stem,source=str(source),source_sha256=sha(source),receipt=str(p),receipt_sha256=sha(p),olean=r['olean_path'],olean_sha256=r['olean_sha256'],log=r['log_path'],log_sha256=r['log_sha256'],peak_rss_bytes=r['peak_rss_bytes'])
    selected.append(entry);by_module[source.stem]=(entry,r)
# Each selected child was built after the selected actual local imports.
for m,(entry,r) in by_module.items():
    for parent in re.findall(r'^import (\w+)$',pathlib.Path(entry['source']).read_text(),re.M):
        if parent in by_module:assert by_module[parent][1]['finished_at']<=r['started_at'],(m,parent)
gate=by_module['AuditInsertedWholeCollar'][0]
gr=by_module['AuditInsertedWholeCollar'][1];log=pathlib.Path(gate['log']).read_text()
for marker in ['UNCHANGED_RAW_INSERTED_WHOLE_COLLAR_AND_SAME_WITNESS_RETAINED_CONSUMER_ALL_OWNED_STD3_SAFETY_PASS','LITERAL_GLOBAL_MAP_OPEN_WHOLE_FRONTIER_REGULAR_ROOM_ORIGINAL_ARCS_PRESCRIBED_CORNERS_BOTH_SIGNS_PASS','NO_BOUNDARYLESS_X_OLD_OPEN_RIBBON_OR_ITERATION_CLAIM']:assert marker in log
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
    entry=dict(receipt=str(p),sha256=sha(p),exit_code=r['exit_code'],watchdog_reason=r['watchdog_reason'],source_snapshot=r['source_snapshot'],source_sha256=r['source_sha256'],log=r['log_path'],log_sha256=r['log_sha256'])
    if r['exit_code']!=0:failed.append(entry)
    elif p not in selected_paths:oldpasses.append(entry)
suppliers=read(root/'provenance/DIRECT_SUPPLIERS.json')
for x in suppliers:
    for k in ['source','receipt','olean']:assert sha(pathlib.Path(x[k]))==x[k+'_sha256'],(x['module'],k)
    rr=read(pathlib.Path(x['receipt']))
    assert rr['exit_code']==0 and rr['source_sha256']==x['source_sha256'] and rr['olean_sha256']==x['olean_sha256']
    resolved=next(pathlib.Path(p)/(x['module']+'.olean') for p in config['LEAN_PATH'].split(':') if (pathlib.Path(p)/(x['module']+'.olean')).is_file())
    assert sha(resolved)==x['olean_sha256'],(x['module'],str(resolved))
cp1=read(root/'CHECKPOINT1.json')
assert cp1['original_corners_excluded'] and cp1['ambient_old_corner_germs_both_signs']
for e in cp1['modules']:
    assert sha(root/'checkpoint1_objects'/(e['module']+'.olean'))==e['olean_sha256']
    assert sha(pathlib.Path(e['receipt']))==e['receipt_sha256']
    r=read(pathlib.Path(e['receipt']));assert r['exit_code']==0 and r['source_sha256']==e['source_sha256']
version=(root/'provenance/lean-version.txt').read_text().strip()
compiler=read(root/'provenance/COMPILER_CHECK.json')
assert 'version 4.35.0,' in version and 'Release' in version
assert compiler['version']==version and compiler['exit_code']==0 and compiler['sha256']==sha(pathlib.Path(config['lean']))
start=read(root/'provenance/START.json');timing=read(root/'provenance/DELIVERY_TIME.json')
parse=lambda x:datetime.datetime.fromisoformat(x.replace('Z','+00:00'))
assert parse(gr['finished_at'])<parse(start['deadline']) and parse(timing['prepared_at'])<parse(start['deadline'])
seal(root/'CHECKPOINT2.json',dict(status='UNCHANGED_RAW_INSERTED_WHOLE_COLLAR_AND_FROZEN_SAME_WITNESS_RETAINED_CONSUMER_ALL_OWNED_STD3_SAFETY_PASS',insertedWholeCollarTarget_proved=True,combinedInsertedWholeCollarTarget_proved=True,original_prescribed_patches_retained=True,actual_open_regular_frontier_neighborhood=True,all_owned_count=total,gate=gate,modules=selected))
local_only=lambda p:any(part.endswith('objects') for part in p.relative_to(root).parts)
future={'HOST_COMMIT_FILES.json','RECEIPT.json','MANIFEST.json'}
files=sorted({str(p.relative_to(root)) for p in root.rglob('*') if p.is_file() and not local_only(p)}|future)
no_self={'HOST_COMMIT_FILES.json','RECEIPT.json','MANIFEST.json'}
payload=[dict(path=f,sha256=sha(root/f),bytes=(root/f).stat().st_size) for f in files if f not in no_self]
seal(root/'HOST_COMMIT_FILES.json',dict(scope=str(root),paths=files,files=payload,excluded=['objects/','checkpoint1_objects/'],host_is_commit_owner=True,author_git_used=False,author_commit_sha=None,hash_self_reference_exclusions=sorted(no_self),exclusion_explanation='RECEIPT pins this list; MANIFEST pins receipt and list. Object binaries remain local-only.'))
receipt=dict(task='CX-CODEX2-ACTUAL-INSERTED-WHOLE-COLLAR',contract=start['contract'],contract_source='user dispatch; no Git queried',status='UNCHANGED_RAW_INSERTED_WHOLE_COLLAR_AND_SAME_WITNESS_RETAINED_CONSUMER_KERNEL_STD3_SAFETY_PASS',insertedWholeCollarTarget_proved=True,combinedInsertedWholeCollarTarget_proved=True,exact_raw_and_expanded_literal_consumers_proved=True,immutable_spec_byte_identical=True,spec_sha256=expected,new_genuine_WholeCollar_original_A=True,global_map_exactly_literal_replacement_in_original_plane_coordinates=True,open_entire_frontier_regular_neighborhood_and_native_interior=True,original_entire_arc_parameters_retained=True,actual_original_prescribed_corner_chart_epsilon_patch_witnesses_retained=True,only_corner_square_delta_shrunk=True,ambient_old_corner_germs_both_signs=True,actual_positive_original_ribbon_width_used=True,existing_regularRoom_and_coordinate_derivative_APIs_reused=True,very_same_global_ledger_room_U_tau_epsilon_eta_V_D_replacement=True,no_independent_existential_selection=True,all_previous_ledger_and_native_crossing_outputs_retained=True,BoundarylessManifold_X_assumed=False,successful_new_collar_or_corner_germ_assumed=False,old_OpenWholeCollar_or_ProtectedGenericDisk_rebuilt=False,iteration_or_canonical_prescribed_section_correspondence_proved=False,framing_Euler_integer_Whitney_DET_or_Poincare_claim=False,raw_targets_frozen_before_proofs=True,target_freeze=freeze,combined_target_freeze=combined,all_owned_declarations=total,module_counts=counts,private_generated_included=True,private_present=sum(x.split('\t')[2]=='true' for x in audit),generated_present=sum(x.split('\t')[3]=='true' for x in audit),allowed_axioms=['propext','Classical.choice','Quot.sound'],rejected=['sorryAx','owned axiom','unsafe','partial','implementedBy'],selected_warning_count=0,official_compiler=compiler,selected_builds=selected,preserved_failed_builds=failed,preserved_other_successes=oldpasses,final_gate=gate,per_build_limits=dict(seconds=240,heartbeats=8000000,RSS_bytes=5*1024**3),bounded_task_seconds=1800,final_gate_finished_at=gr['finished_at'],timing=timing,checkpoint1_sha256=sha(root/'CHECKPOINT1.json'),checkpoint2_sha256=sha(root/'CHECKPOINT2.json'),remaining_dag=str(root/'REMAINING_DAG.json'),remaining_dag_sha256=sha(root/'REMAINING_DAG.json'),HOST_COMMIT_FILES_sha256=sha(root/'HOST_COMMIT_FILES.json'),direct_supplier_sources_objects_receipts_and_resolution_verified=True,direct_supplier_count=len(suppliers),selected_local_dependency_build_order_verified=True,full_library_hash_sweep=False,dependencies_rebuilt=False,git_used=False,models_dispatched=False,UI_used=False,foreign_writes=False,pushed=False,successor_started=False)
seal(root/'RECEIPT.json',receipt)
artifacts=[dict(path=str(p),sha256=sha(p),bytes=p.stat().st_size) for p in sorted(root.rglob('*')) if p.is_file() and not local_only(p) and p.name!='MANIFEST.json']
seal(root/'MANIFEST.json',dict(status=receipt['status'],scope=str(root),artifacts=artifacts))
assert set(files)=={str(p.relative_to(root)) for p in root.rglob('*') if p.is_file() and not local_only(p)}
print('PASS unchanged inserted whole collar target and frozen SAME-witness retained consumer; ALL'+str(total)+' std3/safety; '+str(len(selected))+' modules; zero selected warnings; preserved failures '+str(len(failed)))
print('Remaining: general changed-collar iteration state, canonical prescribed section correspondence/nonvanishing and Euler/framing comparison, Whitney/DET and original theorem. No successor started.')
