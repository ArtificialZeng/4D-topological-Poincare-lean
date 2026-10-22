#!/usr/bin/env python3
"""Check exact frozen contracts, all real attempts, kernel gates and immutable handoff."""
import datetime,hashlib,json,pathlib,re
root=pathlib.Path(__file__).resolve().parent.parent
sha=lambda p:hashlib.sha256(p.read_bytes()).hexdigest()
read=lambda p:json.loads(p.read_text())
def seal(p,v):
    b=json.dumps(v,indent=2)+'\n'
    if p.exists():assert p.read_text()==b,('immutable seal mismatch',str(p))
    else:
        with p.open('x') as f:f.write(b)
expected='e218822927d40f113a12e41bb0ecfb164e1d70e33847fd53b2d4c5a1351945cf'
target=root/'source/PrescribedThickeningTarget.lean'
spec=pathlib.Path('/Users/zeng/Lean4D-worktrees/codex-desk/research/git_codex/actual_prescribed_thickening_next_spec/source/PrescribedThickeningTarget.lean')
freeze=read(root/'TARGET_FREEZE.json');fr=read(pathlib.Path(freeze['receipt']))
assert sha(target)==sha(spec)==freeze['source_sha256']==expected
assert sha(pathlib.Path(freeze['receipt']))==freeze['receipt_sha256']
assert fr['exit_code']==0 and fr['source_sha256']==expected
first=read(root/'build/PrescribedThickeningCore-001.json')
assert fr['finished_at']<freeze['frozen_at']<first['started_at']
config=read(root/'environment/environment.json');assert config['LEAN_PATH'].split(':')[0]==str(root/'objects')
selected=[];selected_paths=set();by_module={};all_attempts=[]
for p in sorted((root/'build').glob('*.json')):
    r=read(p)
    for k,h in [('source_snapshot','source_snapshot_sha256'),('log_path','log_sha256'),('environment_snapshot','environment_sha256')]:assert sha(pathlib.Path(r[k]))==r[h],(p,k)
    assert r['source_sha256']==r['source_sha256_after']==r['source_snapshot_sha256']
    assert r['environment_sha256']==r['environment_sha256_after'] and r['wrapper_sha256']==sha(root/'environment/build.py')
    assert r['command'][0]==config['lean'] and '-DmaxHeartbeats=8000000' in r['command']
    cfg=read(pathlib.Path(r['environment_snapshot']))
    assert cfg['watchdog']['timeout_seconds']==240 and cfg['watchdog']['rss_limit_bytes']==5*1024**3
    assert r['cwd']==str(root) and cfg['scope']==str(root)
    log=pathlib.Path(r['log_path'])
    all_attempts.append(dict(receipt=str(p),sha256=sha(p),module=r['module'],exit_code=r['exit_code'],watchdog_reason=r['watchdog_reason'],source_sha256=r['source_sha256'],log_sha256=r['log_sha256'],warnings=log.read_text().count(': warning:'),peak_rss_bytes=r['peak_rss_bytes']))
for source in sorted((root/'source').glob('*.lean')):
    assert not re.search(r'\b(sorry|admit|sorryAx)\b',source.read_text()),source
    attempts=[(p,read(p)) for p in (root/'build').glob(source.stem+'-*.json')]
    p,r=max(((p,r) for p,r in attempts if r['exit_code']==0 and r['source_sha256']==sha(source)),key=lambda x:x[0].name)
    assert sha(pathlib.Path(r['olean_path']))==r['olean_sha256'] and r['watchdog_reason'] is None
    assert ': warning:' not in pathlib.Path(r['log_path']).read_text(),p
    selected_paths.add(str(p))
    entry=dict(module=source.stem,source=str(source),source_sha256=sha(source),receipt=str(p),receipt_sha256=sha(p),olean=r['olean_path'],olean_sha256=r['olean_sha256'],log=r['log_path'],log_sha256=r['log_sha256'],environment_snapshot=r['environment_snapshot'],environment_sha256=r['environment_sha256'])
    selected.append(entry);by_module[source.stem]=(entry,r)
for m,(entry,r) in by_module.items():
    for parent in re.findall(r'^import (\w+)$',pathlib.Path(entry['source']).read_text(),re.M):
        if parent in by_module:assert by_module[parent][1]['finished_at']<=r['started_at'],(m,parent)
# The raw consumers explicitly repeat the complete original contracts.
t=target.read_text()
for definition,module,theorem,nextmarker in [
 ('prescribedNativeThickeningTarget','PrescribedThickeningConsumer','exact_raw_prescribed_native_thickening','\n/-- Original consumer'),
 ('originalSelectedPrescribedThickeningTarget','PrescribedSelectedConsumer','exact_raw_original_selected_prescribed_thickening','\n#print axioms')]:
    raw=t.split('def '+definition+' : Prop :=\n',1)[1].split(nextmarker,1)[0].split('\nend Poincare4D.',1)[0].rstrip()
    actual=(root/'source'/(module+'.lean')).read_text().split('theorem '+theorem+' :\n',1)[1].split(' :=\n',1)[0]
    assert raw==actual,(module,'not expanded byte-faithfully')
core=(root/'source/PrescribedThickeningCore.lean').read_text()
assert core.count('uniform_native_full_rank_room ')==1
assert 'let v : Fin 2' in core and ':= ![u,second]' in core
final=(root/'source/PrescribedThickeningFinal.lean').read_text()
assert 'Z.winding_zero' in final and 'Z.integer' in final and 'Z.disk.beta' in final
assert 'originalImmersedNormalThickeningTarget_holds' not in final
for m in ['PrescribedThickeningCore','PrescribedThickeningFinal']:
    assert 'Boundaryless' not in (root/'source'/(m+'.lean')).read_text()
# Count declarations by module origin, including all generated/private declarations.
gate,gr=by_module['AuditPrescribedThickening'];log=pathlib.Path(gate['log']).read_text()
marker='BOTH_UNCHANGED_PRESCRIBED_THICKENING_TARGETS_EXPANDED_RAW_CONSUMERS_ALL_OWNED_STD3_SAFETY_PASS'
assert marker in log
counts={m:int(n) for m,n in re.findall(r'^MODULE\t(\S+)\t(\d+)$',log,re.M)}
audit=re.findall(r'^AUDIT\t[^\n]+$',log,re.M);total=int(re.search(r'^COUNT\t(\d+)$',log,re.M)[1])
assert total==sum(counts.values())==len(audit) and set(counts)==set(by_module)
for entry,r in by_module.values():assert r['finished_at']<=gr['finished_at']
cp=read(root/'CHECKPOINT1.json');assert cp['all_owned_count']==37
for e in cp['modules']:
    assert sha(root/'checkpoint1_objects'/(e['module']+'.olean'))==e['olean_sha256']
    assert sha(pathlib.Path(e['receipt']))==e['receipt_sha256']
    rr=read(pathlib.Path(e['receipt']));assert rr['exit_code']==0 and rr['source_sha256']==e['source_sha256']
assert 'P1_SAME_MAP_LITERAL_FIRST_NATIVE_VECTOR_EXPANDED_CONSUMER_ALL_OWNED_STD3_SAFETY_PASS' in (root/'build/AuditPrescribedThickeningCP1-001.log').read_text()
assert read(root/'build/AuditPrescribedThickeningCP1-001.json')['finished_at']<read(root/'build/PrescribedThickeningFinal-001.json')['started_at']
# Only the named direct APIs and current supplier gates are checked, no bank sweep.
suppliers=read(root/'provenance/DIRECT_SUPPLIERS.json');assert len(suppliers)==13
for x in suppliers+read(root/'provenance/SUPPLIER_GATES.json'):
    for k in ['source','receipt','olean','log']:assert sha(pathlib.Path(x[k]))==x[k+'_sha256'],(x['module'],k)
    rr=read(pathlib.Path(x['receipt']));assert rr['exit_code']==0 and rr['source_sha256']==x['source_sha256'] and rr['olean_sha256']==x['olean_sha256']
    for k,suffix in [('source','.source.lean.txt'),('receipt','.receipt.json'),('log','.log')]:assert sha(root/'provenance'/(x['module']+suffix))==x[k+'_sha256']
for x in suppliers:
    resolved=next(pathlib.Path(d)/(x['module']+'.olean') for d in config['LEAN_PATH'].split(':') if (pathlib.Path(d)/(x['module']+'.olean')).exists())
    assert sha(resolved)==x['olean_sha256'],x['module']
for x in read(root/'provenance/SPEC_SOURCE_PINS.json')['suppliers'].values():assert sha(pathlib.Path(x['path']))==x['sha256'],x['path']
compiler=read(root/'provenance/COMPILER_CHECK.json');version=(root/'provenance/lean-version.txt').read_text().strip()
assert 'version 4.35.0,' in version and 'Release' in version
assert compiler['version']==version and compiler['exit_code']==0 and compiler['sha256']==sha(pathlib.Path(config['lean']))
start=read(root/'provenance/START.json');timing=read(root/'provenance/DELIVERY_TIME.json')
assert gr['finished_at']<start['deadline'] and timing['prepared_at']<start['deadline']
remaining=read(root/'REMAINING_DAG.json');assert remaining['both_frozen_targets_proved'] and remaining['local_contract']=='COMPLETE'
seal(root/'CHECKPOINT2.json',dict(status=marker,all_owned_count=total,module_counts=counts,modules=selected,gate=gate,both_targets_proved=True,expanded_original_raw_consumers_proved=True))
failed=[x for x in all_attempts if x['exit_code']!=0]
seal(root/'BUILD_ACCOUNTING.json',dict(attempts=all_attempts,attempt_count=len(all_attempts),successful_attempts=len(all_attempts)-len(failed),failed_attempts=len(failed),watchdog_kills=[x for x in all_attempts if x['watchdog_reason']],peak_rss_bytes=max(x['peak_rss_bytes'] for x in all_attempts),selected_warning_count=0))
local_only=lambda p:any(part.endswith('objects') for part in p.relative_to(root).parts)
future={'HOST_COMMIT_FILES.json','RECEIPT.json','MANIFEST.json'}
files=sorted({str(p.relative_to(root)) for p in root.rglob('*') if p.is_file() and not local_only(p)}|future)
payload=[dict(path=f,sha256=sha(root/f),bytes=(root/f).stat().st_size) for f in files if f not in future]
seal(root/'HOST_COMMIT_FILES.json',dict(scope=str(root),paths=files,files=payload,excluded=['objects/','checkpoint1_objects/'],host_is_commit_owner=True,author_git_used=False,author_commit_sha=None,hash_self_reference_exclusions=sorted(future),explanation='Receipt pins host file list; manifest pins receipt and host list. Local object binaries are bound separately.'))
receipt=dict(task='CX-CODEX2-ACTUAL-PRESCRIBED-NORMAL-THICKENING',contract=start['contract'],status=marker,both_frozen_targets_proved=True,prescribedNativeThickeningTarget_proved=True,originalSelectedPrescribedThickeningTarget_proved=True,exact_raw_original_consumers_proved=True,same_map_and_literal_supplied_first_native_vector=True,same_Z_disk_and_integer_and_winding_zero=True,old_theta_same_frequency_physical_anchors_preserved=True,actual_open_whole_frontier_quotient_germ_preserved=True,successful_frame_or_H_or_jet_inputs_added=False,free_original_disk_supplier_called=False,uniform_product_rank_shrink_calls=1,native_total_bundle_smoothness_used=True,global_injectivity_or_embedding_claim=False,Boundaryless_ambient_assumed=False,full_attaching_parameters_or_finite_plumbing_DET_Poincare_claim=False,target_freeze=freeze,all_owned_declarations=total,module_counts=counts,private_generated_included=True,private_present=sum(x.split('\t')[2]=='true' for x in audit),generated_present=sum(x.split('\t')[3]=='true' for x in audit),allowed_axioms=['propext','Classical.choice','Quot.sound'],rejected=['sorryAx','owned axiom','unsafe','partial','implementedBy'],selected_warning_count=0,compiler=compiler,selected_builds=selected,preserved_failed_builds=failed,gate=gate,checkpoint1_sha256=sha(root/'CHECKPOINT1.json'),checkpoint2_sha256=sha(root/'CHECKPOINT2.json'),direct_supplier_count=len(suppliers),supplier_existing_warning_counts={x['module']:x['supplier_warning_count'] for x in suppliers if x['supplier_warning_count']},direct_sources_objects_receipts_resolution_verified=True,per_build_limits=dict(seconds=240,heartbeats=8000000,RSS_bytes=5*1024**3),bounded_task_seconds=start['bounded_task_seconds'],final_gate_finished_at=gr['finished_at'],timing=timing,remaining_dag=str(root/'REMAINING_DAG.json'),remaining_dag_sha256=sha(root/'REMAINING_DAG.json'),host_commit_files_sha256=sha(root/'HOST_COMMIT_FILES.json'),git_used=False,models_dispatched=False,foreign_writes=False,previous_scopes_rewritten=False,dependencies_rebuilt=False,full_bank_scan=False,UI_used=False,pushed=False,network_account_billing_changes=False)
seal(root/'RECEIPT.json',receipt)
artifacts=[dict(path=str(p),sha256=sha(p),bytes=p.stat().st_size) for p in sorted(root.rglob('*')) if p.is_file() and not local_only(p) and p.name!='MANIFEST.json']
seal(root/'MANIFEST.json',dict(status=marker,scope=str(root),artifacts=artifacts))
assert set(files)=={str(p.relative_to(root)) for p in root.rglob('*') if p.is_file() and not local_only(p)}
print('PASS both unchanged targets, both expanded raw consumers, ALL'+str(total)+' std3/safety; '+str(len(selected))+' modules; zero selected warnings; preserved failed builds '+str(len(failed)))
print('Remaining: embedding/global injectivity, literal tangent germ, full attaching parameters/physical tube matching, finite plumbing, Whitney moves, DET and Poincare.')
