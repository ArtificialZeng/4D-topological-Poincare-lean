#!/usr/bin/env python3
"""Check the exact two frozen round/lens targets and seal source-bound handoff."""
import datetime,hashlib,json,pathlib,re
root=pathlib.Path(__file__).resolve().parent.parent
sha=lambda p:hashlib.sha256(p.read_bytes()).hexdigest()
read=lambda p:json.loads(p.read_text())
def seal(p,v):
    b=json.dumps(v,indent=2)+'\n'
    if p.exists(): assert p.read_text()==b,('immutable seal mismatch',str(p))
    else:
        with p.open('x') as f:f.write(b)
start=read(root/'provenance/START.json');cfg=read(root/'environment/environment.json');prep=read(root/'provenance/PREPARATION.json')
assert cfg['scope']==str(root) and cfg['LEAN_PATH'].split(':')[0]==str(root/'objects')
assert cfg['watchdog']==dict(timeout_seconds=240,rss_limit_bytes=5*1024**3,poll_seconds=0.25)
assert cfg['max_seconds']==240 and cfg['max_rss_gb']==5
assert sha(root/'environment/environment.json')==prep['author_environment_sha256']
assert sha(root/'environment/build.py')==prep['wrapper_sha256']
assert sha(root/'provenance/ROOT_PREPARED_ENVIRONMENT.json')==prep['prepared_environment_sha256']
assert cfg['LEAN_PATH']==read(root/'provenance/ROOT_PREPARED_ENVIRONMENT.json')['LEAN_PATH']
compiler=read(root/'provenance/COMPILER_CHECK.json')
assert compiler['exit_code']==0 and 'version 4.35.0,' in compiler['version'] and 'Release' in compiler['version']
assert cfg['lean']==compiler['compiler'] and sha(pathlib.Path(cfg['lean']))==compiler['sha256']
freeze=read(root/'TARGET_FREEZE.json');target=root/'source/RoundLensSourceTarget.lean'
spec=pathlib.Path('/Users/zeng/Lean4D-worktrees/codex-desk/research/git_codex/actual_round_lens_source_next_spec/source/RoundLensSourceTarget.lean')
assert sha(target)==sha(spec)==freeze['source_sha256']=='c1250a867cd912a6756c814edf8d95f5f85ac3a20bfa778c8e64a1f8b7b831d9'
assert read(root/'provenance/SPEC_FREEZE.json')['source_sha256']==sha(target)
assert sha(pathlib.Path(freeze['receipt']))==freeze['receipt_sha256']
fr=read(pathlib.Path(freeze['receipt']));assert fr['exit_code']==0 and fr['finished_at']<freeze['frozen_at']
sr=read(root/'provenance/SPEC_RoundLensSourceTarget-001.json')
assert sr['exit_code']==0 and sr['source_sha256']==sha(target)
assert sha(root/'provenance/SPEC_RoundLensSourceTarget-001.log')==sr['log_sha256']
assert sha(root/'provenance/SPEC_RoundLensSourceTarget-001.source.lean.txt')==sha(target)
attempts=[];selected=[];by_module={}
for p in sorted((root/'build').glob('*.json')):
    r=read(p)
    for k,h in [('source_snapshot','source_snapshot_sha256'),('log_path','log_sha256'),('environment_snapshot','environment_sha256'),('wrapper_snapshot','wrapper_sha256')]:assert sha(pathlib.Path(r[k]))==r[h],(p,k)
    assert r['source_sha256']==r['source_sha256_after']==r['source_snapshot_sha256']
    assert r['environment_sha256']==r['environment_sha256_after']==sha(root/'environment/environment.json')
    assert r['wrapper_sha256']==r['wrapper_sha256_after']==sha(root/'environment/build.py')
    assert r['command'][0]==cfg['lean'] and '-DmaxHeartbeats=8000000' in r['command'] and r['cwd']==str(root)
    if r['module']!='RoundLensSourceTarget':assert freeze['frozen_at']<r['started_at']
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
assert set(by_module)=={'RoundLensSourceTarget','RoundLensGeometry','RoundLensHomeomorph','RoundLensGlobalAlpha','RoundLensNativeRank','RoundLensRawConsumers','AuditRoundLensSource'}
for m,(x,r) in by_module.items():
    for parent in re.findall(r'^import (\w+)$',pathlib.Path(x['source']).read_text(),re.M):
        if parent in by_module:assert by_module[parent][1]['finished_at']<r['started_at'],(m,parent)
t=target.read_text();consumer=(root/'source/RoundLensRawConsumers.lean').read_text()
hraw=t.split('def roundLensHomeomorphTarget : Prop :=\n',1)[1].split('\n/-- A genuine global source map',1)[0].rstrip()
sraw=t.split('def roundLensSmoothSourceTarget : Prop :=\n',1)[1].split('\nend Poincare4D.ActualRoundLensSource',1)[0].rstrip()
assert hraw==consumer.split('theorem exact_raw_round_lens_homeomorph :\n',1)[1].split(' :=\n',1)[0]
assert sraw==consumer.split('theorem exact_raw_round_lens_smooth_source :\n',1)[1].split(' :=\n',1)[0]
assert 'theorem roundLensHomeomorphTarget_holds : roundLensHomeomorphTarget := by' in (root/'source/RoundLensHomeomorph.lean').read_text()
assert 'theorem roundLensSmoothSourceTarget_holds : roundLensSmoothSourceTarget := by' in (root/'source/RoundLensNativeRank.lean').read_text()
for cpfile,objdir in [('CHECKPOINT1_LITERAL_HOMEOMORPHISM.json','checkpoint1_objects'),('CHECKPOINT2_GLOBAL_SOURCE_AND_RANK.json','checkpoint2_objects')]:
    for x in read(root/cpfile)['modules']:
        assert sha(pathlib.Path(x['receipt']))==x['receipt_sha256']
        assert sha(root/objdir/(x['module']+'.olean'))==x['olean_sha256']
assert read(root/'CHECKPOINT1_LITERAL_HOMEOMORPHISM.json')['roundLensHomeomorphTarget_proved']
assert read(root/'CHECKPOINT2_GLOBAL_SOURCE_AND_RANK.json')['roundLensSmoothSourceTarget_proved']
gate,gr=by_module['AuditRoundLensSource'];log=pathlib.Path(gate['log']).read_text()
marker='ACTUAL_ROUND_LENS_SOURCE_BOTH_FULL_TARGETS_ALL_OWNED_STD3_SAFETY_PASS'
assert marker in log and 'ORIGINAL_UNIT_DISK_POLYNOMIAL_LENS_GLOBAL_ALPHA_ONLY_TWO_CORNERS_OPEN_GERMS_ACTUAL_FDERIV_RANK' in log
counts={m:int(n) for m,n in re.findall(r'^MODULE\t(\S+)\t(\d+)$',log,re.M)}
rows=re.findall(r'^AUDIT\t[^\n]+$',log,re.M);total=int(re.search(r'^COUNT\t(\d+)$',log,re.M)[1])
assert total==sum(counts.values())==len(rows) and set(counts)==set(by_module)
for x,r in by_module.values():assert r['finished_at']<=gr['finished_at']
suppliers=read(root/'provenance/DIRECT_SUPPLIERS.json');assert len(suppliers)==8
for x in suppliers:
    for k in ['source','olean']:assert sha(pathlib.Path(x[k]))==x[k+'_sha256']
    assert sha(pathlib.Path(x['source_snapshot']))==x['source_sha256']
    if 'receipt' in x:
        for k in ['receipt','log']:
            assert sha(pathlib.Path(x[k]))==x[k+'_sha256']
            assert sha(pathlib.Path(x[k+'_snapshot']))==x[k+'_sha256']
        rr=read(pathlib.Path(x['receipt_snapshot']));assert rr['exit_code']==0 and rr['source_sha256']==x['source_sha256'] and rr['olean_sha256']==x['olean_sha256']
    else:assert x['module'].startswith('Mathlib.') and 'receipt_status' in x
    rel=pathlib.Path(x['module'].replace('.','/')).with_suffix('.olean')
    resolved=next(pathlib.Path(d)/rel for d in cfg['LEAN_PATH'].split(':') if (pathlib.Path(d)/rel).exists())
    assert sha(resolved)==x['olean_sha256']
consumers=read(root/'provenance/CONSUMER_SIGNATURES.json');assert len(consumers)==2
for x in consumers:assert sha(pathlib.Path(x['source']))==sha(pathlib.Path(x['source_snapshot']))==x['source_sha256']
remaining=read(root/'REMAINING_DAG.json')
assert remaining['both_assigned_targets_proved'] and remaining['pending_in_assigned_targets']==[]
assert not remaining['raw_sqrt_formula_claimed_smooth_off_two_corners'] and not remaining['finite_clearing_consumer_applied'] and not remaining['Casson_DET_proved']
timing=read(root/'provenance/DELIVERY_TIME.json');deadline=datetime.datetime.fromisoformat(start['deadline'].replace('Z','+00:00'))
assert datetime.datetime.fromisoformat(gr['finished_at'])<deadline and datetime.datetime.fromisoformat(timing['prepared_at'])<deadline
assert str(total) in (root/'REPORT.md').read_text()
failed=[a for a in attempts if a['exit_code']!=0]
seal(root/'FINAL_VERIFICATION.json',dict(status='PASS',both_exact_frozen_targets=True,two_literal_expanded_raw_consumers=True,current_sources_and_oleans_match_receipts=True,all_attempt_snapshots_and_logs_verified=True,all_owned_count=total,all_owned_std3_and_safety=True,named_supplier_resolution_and_consumer_source_bindings_verified=True,legacy_Mathlib_module_receipts_not_invented=True,before_deadline=True,verification_time=timing['prepared_at'],verifier_sha256=sha(pathlib.Path(__file__))))
seal(root/'BUILD_ACCOUNTING.json',dict(attempts=attempts,attempt_count=len(attempts),successful_attempts=len(attempts)-len(failed),failed_attempts=len(failed),warning_attempts_preserved=[a for a in attempts if a['warnings']],watchdog_kills=[a for a in attempts if a['watchdog_reason']],peak_rss_bytes=max(a['peak_rss_bytes'] for a in attempts),current_warning_count=0))
seal(root/'CHECKPOINT3_BOTH_RAW_TARGETS_AND_SAFETY.json',dict(status=marker,both_unchanged_full_targets_proved=True,two_expanded_raw_consumers_proved=True,all_owned_count=total,module_counts=counts,modules=selected,gate=gate))
local_only=lambda p:any(part.endswith('objects') for part in p.relative_to(root).parts)
future={'HOST_COMMIT_FILES.json','RECEIPT.json','MANIFEST.json'}
files=sorted({str(p.relative_to(root)) for p in root.rglob('*') if p.is_file() and not local_only(p)}|future)
seal(root/'HOST_COMMIT_FILES.json',dict(scope=str(root),paths=files,files=[dict(path=f,sha256=sha(root/f),bytes=(root/f).stat().st_size) for f in files if f not in future],excluded=['objects/','checkpoint1_objects/','checkpoint2_objects/'],host_is_commit_owner=True,author_git_used=False,author_commit_sha=None,hash_self_reference_exclusions=sorted(future)))
receipt=dict(task=start['task'],contract=start['contract'],spec_commit_supplied=start['spec_commit_supplied'],predecessor_host_commit_supplied=start['predecessor_host_commit_supplied'],status=marker,both_unchanged_full_targets_proved=True,two_expanded_frozen_raw_consumers_proved=True,literal_original_polynomial_lens_and_closed_unit_disk_retained=True,actual_open_disk_iff_lens_interior_proved=True,globally_defined_continuous_alpha_produced=True,global_smoothness_outside_only_two_permitted_corners_proved=True,whole_disk_formula_and_actual_open_germs_proved=True,actual_fderiv_injectivity_proved=True,smooth_cutoff_correction_essential=True,raw_formula_global_off_corner_smoothness_claimed=False,additional_success_assumptions_added=False,original_mixed_position_or_family_geometry_duplicated=False,finite_clearing_consumer_applied=False,full_original_assembly_claimed=False,Casson_DET_proved=False,project_theorem_proved=False,target_freeze=freeze,all_owned_declarations=total,module_counts=counts,private_generated_included=True,private_present=sum(x.split('\t')[2]=='true' for x in rows),generated_present=sum(x.split('\t')[3]=='true' for x in rows),allowed_axioms=['propext','Classical.choice','Quot.sound'],rejected=['sorryAx','owned axiom','unsafe','partial','implementedBy'],current_warning_count=0,compiler=compiler,selected_builds=selected,preserved_failed_builds=failed,gate=gate,suppliers=suppliers,consumer_signature_context=consumers,per_build_limits=dict(seconds=240,wrapper_heartbeats=8000000,RSS_bytes=5*1024**3),bounded_task_seconds=start['bounded_task_seconds'],timing=timing,remaining_dag_sha256=sha(root/'REMAINING_DAG.json'),host_commit_files_sha256=sha(root/'HOST_COMMIT_FILES.json'),git_used=False,models_dispatched=False,foreign_writes=False,previous_scope_sources_rewritten=False,dependencies_rebuilt=False,full_bank_scan=False,UI_used=False,pushed=False,network_account_billing_changes=False)
seal(root/'RECEIPT.json',receipt)
seal(root/'MANIFEST.json',dict(status=marker,scope=str(root),artifacts=[dict(path=str(p),sha256=sha(p),bytes=p.stat().st_size) for p in sorted(root.rglob('*')) if p.is_file() and not local_only(p) and p!=root/'MANIFEST.json']))
assert set(files)=={str(p.relative_to(root)) for p in root.rglob('*') if p.is_file() and not local_only(p)}
print('PASS both unchanged round/lens targets, literal consumers, actual global finite-exception source and rank; ALL'+str(total)+' std3/safety; '+str(len(selected))+' modules; '+str(len(attempts))+' attempts, '+str(len(failed))+' failures preserved')
print('Assigned source targets complete. Original beta composition, clearing-family geometry and full original assembly remain separately owned; Casson/DET not claimed.')
