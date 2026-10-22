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
assert freeze['sha256']==freeze['unchanged_spec_sha256']=='fd8b9b166b6ebc19f0ae29b3302c780807727b105914b568190fadb14e09d17e'
assert sha(pathlib.Path(freeze['source']))==freeze['sha256']
assert sha(pathlib.Path(freeze['receipt']))==freeze['receipt_sha256']
fr=read(pathlib.Path(freeze['receipt']))
assert fr['exit_code']==0 and fr['source_sha256']==freeze['sha256']
assert fr['finished_at']<read(root/'build/OldRectangle-001.json')['started_at']
assert read(root/'environment/REBUILD_RESULT.json')['all_pass']
config=read(root/'environment/environment.json')
selected=[];selected_paths=set();warnings={}
for source in sorted((root/'source').glob('*.lean')):
    attempts=[(p,read(p)) for p in (root/'build').glob(source.stem+'-*.json')]
    p,r=max(((p,r) for p,r in attempts if r['exit_code']==0 and r['source_sha256']==sha(source)),key=lambda x:x[0].name)
    for field,h in [('source_snapshot','source_snapshot_sha256'),('log_path','log_sha256'),('environment_snapshot','environment_sha256'),('olean_path','olean_sha256')]:assert sha(pathlib.Path(r[field]))==r[h],(source,field)
    assert r['source_sha256_after']==sha(source) and r['watchdog_reason'] is None
    assert r['environment_sha256']==r['environment_sha256_after']==sha(root/'environment/environment.json')
    logtext=pathlib.Path(r['log_path']).read_text()
    nw=logtext.count(': warning:');warnings[source.stem]=nw
    if source.stem=='PostInsertionSelfpairTarget':
        assert nw==1 and 'Variable name `room` is not explicitly referenced.' in logtext
        assert sha(source)==freeze['unchanged_spec_sha256']
    else:assert nw==0,p
    selected_paths.add(p)
    selected.append(dict(module=source.stem,source=str(source),source_sha256=sha(source),receipt=str(p),receipt_sha256=sha(p),olean=r['olean_path'],olean_sha256=r['olean_sha256'],log=r['log_path'],log_sha256=r['log_sha256'],peak_rss_bytes=r['peak_rss_bytes'],warning_count=nw))
gate=next(x for x in selected if x['module']=='AuditGlobalPostInsertion')
gr=read(pathlib.Path(gate['receipt']));log=pathlib.Path(gate['log']).read_text()
for marker in ['BOTH_UNCHANGED_POSTINSERTION_TARGETS_AND_EXPANDED_ORIGINAL_CONSUMERS_ALL_OWNED_STD3_SAFETY_PASS','SAME_FITTING_LITERAL_REPLACEMENT_SELFPAIRS_GERMS_NATIVE_GENERICITY_BOTH_WHOLE_SHEET_LEDGERS_PASS','NO_NEW_CROSSING_SIGN_OR_PRESCRIBED_INTEGER_CLAIM']:assert marker in log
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
        assert x['module']=='PostInsertionSelfpairTarget' and x['source_sha256']==freeze['sha256']
cp1=read(root/'CHECKPOINT1.json')
assert cp1['old_rectangle_unique_preimage_proved'] is True and cp1['selfPairs_equality_proved'] is True and cp1['ambient_open_pair_germs_proved'] is True
for e in cp1['modules']:
    assert sha(root/'checkpoint1_objects'/(e['module']+'.olean'))==e['olean_sha256']
    assert sha(pathlib.Path(e['receipt']))==e['receipt_sha256']
    r=read(pathlib.Path(e['receipt']));assert r['exit_code']==0 and r['source_sha256']==e['source_sha256']
version=(root/'provenance/lean-version.txt').read_text().strip()
assert 'version 4.35.0,' in version and 'Release' in version
start=read(root/'provenance/START.json');timing=read(root/'provenance/DELIVERY_TIME.json')
parse=lambda x:datetime.datetime.fromisoformat(x.replace('Z','+00:00'))
assert parse(gr['finished_at'])<parse(start['deadline']) and parse(timing['prepared_at'])<parse(start['deadline'])
seal(root/'CHECKPOINT2.json',dict(status='BOTH_UNCHANGED_GLOBAL_POSTINSERTION_TARGETS_EXPANDED_CONSUMERS_ALL_OWNED_STD3_SAFETY_PASS',sameFittingPostInsertionTarget_proved=True,retainedSignedPostInsertionTarget_proved=True,full_native_genericity_and_both_whole_sheet_ledgers_proved=True,all_owned_count=total,gate=gate,modules=selected))
local_only=lambda p:any(part.endswith('objects') for part in p.relative_to(root).parts)
future={'HOST_COMMIT_FILES.json','RECEIPT.json','MANIFEST.json'}
files=sorted({str(p.relative_to(root)) for p in root.rglob('*') if p.is_file() and not local_only(p)}|future)
# The receipt binds this hash list; the manifest binds both. No recursive self-hash.
no_self={'HOST_COMMIT_FILES.json','RECEIPT.json','MANIFEST.json'}
payload=[dict(path=f,sha256=sha(root/f),bytes=(root/f).stat().st_size) for f in files if f not in no_self]
seal(root/'HOST_COMMIT_FILES.json',dict(scope=str(root),paths=files,files=payload,excluded=['objects/','checkpoint1_objects/'],host_is_commit_owner=True,author_git_used=False,author_commit_sha=None,hash_self_reference_exclusions=sorted(no_self),exclusion_explanation='RECEIPT pins this list; MANIFEST pins receipt and this list. Objects are local-only.'))
receipt=dict(task='CX-CODEX2-ACTUAL-GLOBAL-POSTINSERTION-LEDGER',contract=start['contract'],contract_source='user dispatch; no Git queried',status='BOTH_UNCHANGED_GLOBAL_POSTINSERTION_TARGETS_KERNEL_STD3_SAFETY_PASS',sameFittingPostInsertionTarget_proved=True,retainedSignedPostInsertionTarget_proved=True,exact_expanded_literal_original_consumers_proved=True,immutable_spec_byte_identical=True,spec_sha256=freeze['sha256'],same_actual_C2_fitting_extended_by_C4_constructors=True,independent_existential_witnesses_equated=False,exact_map='ActualGlobalBoundaryTwistInsertion.replacement room tau epsilon eta D',old_rectangle_global_unique_preimage_proved=True,old_pair_endpoints_outside_closed_rectangle_and_full_support=True,actual_selfPairs_set_equality_proved=True,ambient_open_germs_both_old_endpoints_proved=True,native_mfderiv_transport_from_actual_open_germs=True,native_self_transversality_preserved=True,no_triples_preserved=True,finite_selfPairs_preserved=True,boundary_clean_preserved=True,first_whole_sheet_old_membership_or_exact_added_source=True,added_source_old_beta_off_first_sheet=True,other_whole_sheet_source_membership_unchanged=True,global_smooth_rank_interior_boundary_derivative_insertionLaws_retained=True,new_ProtectedGenericDisk_for_old_collar_constructed=False,old_collar_eq_open_or_section_reused=False,new_global_ledger_or_germ_or_sheet_success_assumed=False,whole_beta_injectivity_assumed=False,C4_pasting_duplicated=False,native_new_crossing_oriented_sign_or_transversality_proved=False,model_Euler_sign_identified_with_new_crossing_sign=False,new_prescribed_collar_proved=False,canonical_integer_change_proved=False,DET_or_Poincare_claim=False,raw_targets_frozen_before_core=True,target_freeze=freeze,all_owned_declarations=total,module_counts=counts,private_generated_included=True,private_present=sum(x.split('\t')[2]=='true' for x in audit),generated_present=sum(x.split('\t')[3]=='true' for x in audit),allowed_axioms=['propext','Classical.choice','Quot.sound'],rejected=['owned axiom','unsafe','partial','implementedBy'],selected_warning_count=sum(warnings.values()),selected_warnings_by_module=warnings,proof_consumer_gate_warning_count=sum(v for k,v in warnings.items() if k!='PostInsertionSelfpairTarget'),immutable_target_known_warning='one unused room binder; exact source preserved',official_compiler=version,official_compiler_sha256=sha(pathlib.Path(config['lean'])),selected_builds=selected,preserved_failed_builds=failed,preserved_other_successes=oldpasses,final_gate=gate,per_build_limits=dict(seconds=240,heartbeats=8000000,RSS_bytes=5*1024**3),bounded_task_seconds=1800,final_gate_finished_at=gr['finished_at'],timing=timing,checkpoint1_sha256=sha(root/'CHECKPOINT1.json'),checkpoint2_sha256=sha(root/'CHECKPOINT2.json'),remaining_dag=str(root/'REMAINING_DAG.json'),remaining_dag_sha256=sha(root/'REMAINING_DAG.json'),HOST_COMMIT_FILES_sha256=sha(root/'HOST_COMMIT_FILES.json'),direct_supplier_sources_objects_receipts_and_resolution_verified=True,direct_supplier_count=len(read(root/'provenance/DIRECT_SUPPLIERS.json')),full_library_hash_sweep=False,dependencies_rebuilt=False,git_used=False,models_dispatched=False,foreign_writes=False,pushed=False)
seal(root/'RECEIPT.json',receipt)
artifacts=[dict(path=str(p),sha256=sha(p),bytes=p.stat().st_size) for p in sorted(root.rglob('*')) if p.is_file() and not local_only(p) and p.name!='MANIFEST.json']
seal(root/'MANIFEST.json',dict(status=receipt['status'],scope=str(root),artifacts=artifacts))
assert set(files)=={str(p.relative_to(root)) for p in root.rglob('*') if p.is_file() and not local_only(p)}
print('PASS BOTH unchanged global postinsertion targets and expanded original consumers; ALL'+str(total)+' std3/safety; '+str(len(selected))+' modules; selected warnings '+str(sum(warnings.values()))+' (one immutable target unused room binder only); preserved failures '+str(len(failed)))
print('Remaining: native new crossing transversality/oriented sign, NEW prescribed whole collar/section and canonical framing/Euler/integer comparison. Original theorem remains incomplete.')
