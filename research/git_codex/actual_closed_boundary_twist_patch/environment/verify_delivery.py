#!/usr/bin/env python3
"""Check exact frozen targets, final kernel builds, std3/safety and immutable delivery."""
import datetime,hashlib,json,pathlib,re
root=pathlib.Path(__file__).resolve().parent.parent
sha=lambda p:hashlib.sha256(p.read_bytes()).hexdigest()
read=lambda p:json.loads(p.read_text())
def seal(p,v):
    b=json.dumps(v,indent=2)+'\n'
    if p.exists(): assert p.read_text()==b,('immutable seal mismatch',str(p))
    else:
        with p.open('x') as f:f.write(b)
freeze=read(root/'TARGET_FREEZE.json');assert sha(pathlib.Path(freeze['target']))==freeze['sha256']
fr=read(pathlib.Path(freeze['receipt']));assert fr['exit_code']==0 and fr['source_sha256']==freeze['sha256']
first_proof=read(root/'build/PatchCutoff-001.json');assert fr['finished_at']<first_proof['started_at']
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
gate=next(x for x in selected if x['module']=='AuditClosedPatch');gr=read(pathlib.Path(gate['receipt']));log=pathlib.Path(gate['log']).read_text()
for marker in ['CLOSED_PATCH_FULL_CP1_CP2_ALL_OWNED_STD3_SAFETY_PASS','SHARED_PARAMETER_EXACT_RAW_CONSUMER_PASS','NO_LOCAL_DEGREE_GLOBAL_INTEGER_OR_ORIGINAL_DISK_INSERTION_CLAIM']:assert marker in log
counts={m:int(n) for m,n in re.findall(r'^MODULE\t(\S+)\t(\d+)$',log,re.M)}
audit=re.findall(r'^AUDIT\t[^\n]+$',log,re.M);total=int(re.search(r'^COUNT\t(\d+)$',log,re.M)[1])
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
for pin in read(root/'provenance/SUPPLIERS.json'):
    for k in ['source','object','receipt']:assert sha(pathlib.Path(pin[k]))==pin[k+'_sha256'],(pin['module'],k)
    rr=read(pathlib.Path(pin['receipt']));assert rr['exit_code']==0 and rr['source_sha256']==pin['source_sha256'] and rr['olean_sha256']==pin['object_sha256']
    resolved=next(pathlib.Path(p)/(pin['module']+'.olean') for p in config['LEAN_PATH'].split(':') if (pathlib.Path(p)/(pin['module']+'.olean')).is_file())
    assert resolved.resolve()==pathlib.Path(pin['object']).resolve()
for e in read(root/'provenance/PRESERVED_INPUTS.json'):assert sha(pathlib.Path(e['path']))==e['sha256']
previous=root.parent/'actual_boundary_twist_strip'
for e in read(previous/'MANIFEST.json')['artifacts']:assert sha(pathlib.Path(e['path']))==e['sha256']
cp1=read(root/'CHECKPOINT1.json');assert cp1['all_owned_count']==82
for m,e in cp1['modules'].items():assert sha(root/'checkpoint1_objects'/(m+'.olean'))==e['olean_sha256']
version=(root/'provenance/lean-version.txt').read_text().strip();assert 'version 4.35.0,' in version and 'Release' in version
start=read(root/'provenance/START.json');timing=read(root/'provenance/DELIVERY_TIME.json')
parse=lambda x:datetime.datetime.fromisoformat(x.replace('Z','+00:00'))
assert parse(gr['finished_at'])<parse(start['deadline']) and parse(timing['prepared_at'])<parse(start['deadline'])
seal(root/'CHECKPOINT2.json',dict(status='FULL_CP2_AND_SHARED_PARAMETER_RAW_CONSUMER_PASS',all_owned_count=total,gate=gate,modules=selected))
local_only=lambda p:any(part.endswith('objects') for part in p.relative_to(root).parts)
files=sorted({str(p.relative_to(root)) for p in root.rglob('*') if p.is_file() and not local_only(p)}|{'host_commit_files.json','RECEIPT.json','MANIFEST.json'})
seal(root/'host_commit_files.json',dict(scope=str(root),files=files,excluded=['objects/','checkpoint1_objects/'],host_is_commit_owner=True,author_git_used=False,author_commit_sha=None))
receipt=dict(task='CX-CODEX2-ACTUAL-CLOSED-BOUNDARY-TWIST-PATCH',contract=start['contract'],contract_source='user dispatch; no Git queried',status='FULL_FROZEN_CP1_CP2_SHARED_PARAMETER_AUTHOR_KERNEL_STD3_SAFETY_PASS',CP1=True,CP2=True,shared_parameter=True,raw_targets_frozen_before_proofs=True,target_freeze=freeze,straight_baseline=True,source_rectangle='[0,1] x [0,2]',global_smoothness=True,global_injective_differential=True,injective_on_upper_half_plane=True,global_injective_claim=False,open_three_side_germs=True,relative_support_container_compact=True,globally_compact_support_claim=False,compact_rectangle_embedding=True,unique_new_sheet_crossing='(tau,1/2)',actual_quotient='Four / range(fderiv Real completePatch q)',unique_actual_section_zero='(tau,1/4)',quotient_coordinates_genuine_and_jointly_smooth=True,positive_local_quotient_orientation=True,section_derivative='(2*pi*hprime*A,-pi*hprime*A-2*B)',determinant='-4*pi*hprime < 0',local_topological_index_proved=False,original_disk_insertion_proved=False,canonical_whitney_integer_change_proved=False,full_freedman_theorem_claim=False,all_owned_declarations=total,module_counts=counts,private_generated_included=True,private_present=sum(x.split('\t')[2]=='true' for x in audit),generated_present=sum(x.split('\t')[3]=='true' for x in audit),allowed_axioms=['propext','Classical.choice','Quot.sound'],rejected=['owned axiom','unsafe','partial','implementedBy'],selected_warning_count=0,official_compiler=version,official_compiler_sha256=sha(pathlib.Path(config['lean'])),selected_builds=selected,preserved_failed_builds=failed,preserved_other_successes=oldpasses,final_gate=gate,per_build_limits=dict(seconds=240,heartbeats=8000000,RSS_bytes=5*1024**3),bounded_task_seconds=1800,final_gate_finished_at=gr['finished_at'],timing=timing,remaining_dag=str(root/'REMAINING_DAG.json'),remaining_dag_sha256=sha(root/'REMAINING_DAG.json'),host_commit_files_sha256=sha(root/'host_commit_files.json'),supplier_pins_exact=True,previous_sealed_manifest_verified_unchanged=True,dependencies_rebuilt=False,git_used=False,models_dispatched=False,foreign_writes=False,pushed=False)
seal(root/'RECEIPT.json',receipt)
artifacts=[dict(path=str(p),sha256=sha(p),bytes=p.stat().st_size) for p in sorted(root.rglob('*')) if p.is_file() and not local_only(p) and p.name!='MANIFEST.json']
seal(root/'MANIFEST.json',dict(status=receipt['status'],scope=str(root),artifacts=artifacts))
print('PASS full frozen CP1 + CP2 + exact shared-parameter consumer; ALL'+str(total)+' std3/safety; '+str(len(selected))+' modules; zero selected warnings; failures preserved: '+str(len(failed)))
print('Original native insertion, new collar, degree/excision and actualFrontierLift integer comparison remain OPEN.')
