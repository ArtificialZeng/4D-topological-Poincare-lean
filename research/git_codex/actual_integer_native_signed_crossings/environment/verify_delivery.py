#!/usr/bin/env python3
"""Verify exact frozen native contracts, real kernel evidence, and scoped immutable handoff."""
import datetime,hashlib,json,pathlib,re
root=pathlib.Path(__file__).resolve().parent.parent
sha=lambda p:hashlib.sha256(p.read_bytes()).hexdigest()
read=lambda p:json.loads(p.read_text())
def seal(p,value):
    b=json.dumps(value,indent=2)+'\n'
    if p.exists():assert p.read_text()==b,('immutable seal mismatch',str(p))
    else:
        with p.open('x') as f:f.write(b)
expected='79fb5fb306278fb1ffe1ce7979eee4b1d9abd2e3a786fabc5988f1d2296a27c1'
freeze=read(root/'TARGET_FREEZE.json');fr=read(pathlib.Path(freeze['receipt']))
target=root/'source/IntegerSignedCrossingTarget.lean'
spec=pathlib.Path('/Users/zeng/Lean4D-worktrees/codex-desk/research/git_codex/actual_integer_signed_crossing_next_spec/source/IntegerSignedCrossingTarget.lean')
assert sha(target)==sha(spec)==freeze['source_sha256']==expected
assert sha(pathlib.Path(freeze['receipt']))==freeze['receipt_sha256'] and fr['exit_code']==0
assert fr['finished_at']<freeze['frozen_at']<read(root/'build/NativeNormalJet-001.json')['started_at']
config=read(root/'environment/environment.json');assert config['scope']==str(root)
assert config['LEAN_PATH'].split(':')[0]==str(root/'objects')
all_attempts=[]
for p in sorted((root/'build').glob('*.json')):
    r=read(p)
    for k,h in [('source_snapshot','source_snapshot_sha256'),('log_path','log_sha256'),('environment_snapshot','environment_sha256')]:assert sha(pathlib.Path(r[k]))==r[h],(p,k)
    assert r['source_sha256']==r['source_sha256_after']==r['source_snapshot_sha256']
    assert r['environment_sha256']==r['environment_sha256_after']==sha(root/'environment/environment.json')
    assert r['wrapper_sha256']==sha(root/'environment/build.py') and r['cwd']==str(root)
    assert r['command'][0]==config['lean'] and '-DmaxHeartbeats=8000000' in r['command']
    cfg=read(pathlib.Path(r['environment_snapshot']))
    assert cfg['watchdog']['timeout_seconds']==240 and cfg['watchdog']['rss_limit_bytes']==5*1024**3
    all_attempts.append(dict(receipt=str(p),sha256=sha(p),module=r['module'],exit_code=r['exit_code'],watchdog_reason=r['watchdog_reason'],source_sha256=r['source_sha256'],log_sha256=r['log_sha256'],warnings=pathlib.Path(r['log_path']).read_text().count(': warning:'),peak_rss_bytes=r['peak_rss_bytes']))
selected=[];by_module={}
for s in sorted((root/'source').glob('*.lean')):
    assert not re.search(r'\b(sorry|admit|sorryAx)\b',s.read_text()),s
    attempts=[(p,read(p)) for p in (root/'build').glob(s.stem+'-*.json')]
    p,r=max(((p,r) for p,r in attempts if r['exit_code']==0 and r['source_sha256']==sha(s)),key=lambda x:x[0].name)
    assert sha(pathlib.Path(r['olean_path']))==r['olean_sha256'] and r['watchdog_reason'] is None
    assert ': warning:' not in pathlib.Path(r['log_path']).read_text(),p
    x=dict(module=s.stem,source=str(s),source_sha256=sha(s),receipt=str(p),receipt_sha256=sha(p),olean=r['olean_path'],olean_sha256=r['olean_sha256'],log=r['log_path'],log_sha256=r['log_sha256'])
    selected.append(x);by_module[s.stem]=(x,r)
for m,(x,r) in by_module.items():
    for parent in re.findall(r'^import (\w+)$',pathlib.Path(x['source']).read_text(),re.M):
        if parent in by_module:assert by_module[parent][1]['finished_at']<r['started_at'],(m,parent)
# Actual raw consumers repeat the entire frozen original source/sphere telescope.
t=target.read_text();rawcons=(root/'source/NativeSignedConsumers.lean').read_text()
for d,n,mark in [('nativeSignedIntegerSheetCrossingTarget','exact_raw_native_signed_integer_sheet_crossings','\n/-- The actual finite'),('nativeSignedIntegerLedgerTarget','exact_raw_native_signed_integer_ledger','\n#print axioms')]:
    raw=t.split('def '+d+' : Prop :=\n',1)[1].split(mark,1)[0].rstrip()
    actual=rawcons.split('theorem '+n+' :\n',1)[1].split(' :=\n',1)[0]
    assert actual==raw,n
literal=t.split('def nativeSignedIntegerSheetCrossingTarget : Prop :=\n',1)[1].split('\n/-- The actual finite',1)[0].rstrip()
literal=literal.replace('InjOn (actualAddedPair room τ ε)', 'InjOn (fun q => (sourceMap τ ε q, room.sphere.chart (time τ ε q, ε/2)))').replace('(actualAddedPair room τ ε q).1','(sourceMap τ ε q)').replace('(actualAddedPair room τ ε q).2','(room.sphere.chart (time τ ε q, ε/2))')
assert literal==rawcons.split('theorem literal_original_native_signed_crossing_consumer :\n',1)[1].split(' :=\n',1)[0]
cp=read(root/'CHECKPOINT1.json');assert cp['all_owned_count']==16
for x in cp['modules']:
    assert sha(root/'checkpoint1_objects'/(x['module']+'.olean'))==x['olean_sha256']
    assert sha(pathlib.Path(x['receipt']))==x['receipt_sha256']
    r=read(pathlib.Path(x['receipt']));assert r['exit_code']==0 and r['source_sha256']==x['source_sha256']
assert read(root/'build/AuditNativeSignedCP1-001.json')['finished_at']<read(root/'build/NativeSignedCrossingCore-001.json')['started_at']
gate,gr=by_module['AuditNativeSigned'];log=pathlib.Path(gate['log']).read_text()
marker='BOTH_UNCHANGED_NATIVE_SIGNED_INTEGER_CROSSING_LEDGER_TARGETS_EXPANDED_ORIGINAL_CONSUMERS_ALL_OWNED_STD3_SAFETY_PASS'
assert marker in log
counts={m:int(n) for m,n in re.findall(r'^MODULE\t(\S+)\t(\d+)$',log,re.M)}
audit=re.findall(r'^AUDIT\t[^\n]+$',log,re.M);total=int(re.search(r'^COUNT\t(\d+)$',log,re.M)[1])
assert total==sum(counts.values())==len(audit) and set(counts)==set(by_module)
for x,r in by_module.values():assert r['finished_at']<=gr['finished_at']
# Pin only named necessary direct APIs, never a whole dependency-bank census.
suppliers=read(root/'provenance/DIRECT_SUPPLIERS.json');assert len(suppliers)==12
for x in suppliers:
    for k in ['source','receipt','olean','log']:assert sha(pathlib.Path(x[k]))==x[k+'_sha256'],(x['module'],k)
    rr=read(pathlib.Path(x['receipt']));assert rr['exit_code']==0 and rr['source_sha256']==x['source_sha256']
    if x['binding_mode']=='receipt_source_and_object_bound':assert rr['olean_sha256']==x['olean_sha256']
    else:assert x['binding_mode']=='legacy_success_receipt_source_bound_current_resolved_object_pinned_here'
    resolved=next(pathlib.Path(d)/(x['module']+'.olean') for d in config['LEAN_PATH'].split(':') if (pathlib.Path(d)/(x['module']+'.olean')).exists())
    assert sha(resolved)==x['olean_sha256']
    for k,suf in [('source','.source.lean.txt'),('receipt','.receipt.json'),('log','.log')]:assert sha(root/'provenance'/(x['module']+suf))==x[k+'_sha256']
for x in read(root/'provenance/SPEC_SOURCE_PINS.json')['read_sources']:assert sha(pathlib.Path(x['path']))==x['sha256'],x['path']
compiler=read(root/'provenance/COMPILER_CHECK.json');version=(root/'provenance/lean-version.txt').read_text().strip()
assert 'version 4.35.0,' in version and 'Release' in version
assert compiler['version']==version and compiler['exit_code']==0 and compiler['sha256']==sha(pathlib.Path(config['lean']))
start=read(root/'provenance/START.json');timing=read(root/'provenance/DELIVERY_TIME.json')
assert gr['finished_at']<start['deadline'] and timing['prepared_at']<start['deadline']
remaining=read(root/'REMAINING_DAG.json');assert remaining['local_contract']=='COMPLETE' and remaining['both_frozen_targets_proved']
seal(root/'CHECKPOINT2.json',dict(status=marker,both_targets_proved=True,expanded_original_consumers_proved=True,all_owned_count=total,module_counts=counts,modules=selected,gate=gate))
failed=[x for x in all_attempts if x['exit_code']!=0]
seal(root/'BUILD_ACCOUNTING.json',dict(attempts=all_attempts,attempt_count=len(all_attempts),successful_attempts=len(all_attempts)-len(failed),failed_attempts=len(failed),watchdog_kills=[x for x in all_attempts if x['watchdog_reason']],peak_rss_bytes=max(x['peak_rss_bytes'] for x in all_attempts),selected_warning_count=0))
local_only=lambda p:any(part.endswith('objects') for part in p.relative_to(root).parts)
future={'HOST_COMMIT_FILES.json','RECEIPT.json','MANIFEST.json'}
files=sorted({str(p.relative_to(root)) for p in root.rglob('*') if p.is_file() and not local_only(p)}|future)
payload=[dict(path=f,sha256=sha(root/f),bytes=(root/f).stat().st_size) for f in files if f not in future]
seal(root/'HOST_COMMIT_FILES.json',dict(scope=str(root),paths=files,files=payload,excluded=['objects/','checkpoint1_objects/'],host_is_commit_owner=True,author_git_used=False,author_commit_sha=None,hash_self_reference_exclusions=sorted(future),explanation='Receipt binds host file list; manifest binds receipt and list. Objects are local-only with actual hashes.'))
receipt=dict(task='CX-CODEX2-NATIVE-SIGNED-INTEGER-CROSSINGS',contract=start['contract'],status=marker,both_frozen_targets_proved=True,nativeSignedIntegerSheetCrossingTarget_proved=True,nativeSignedIntegerLedgerTarget_proved=True,exact_expanded_original_beta_source_sphere_consumers=True,same_given_room_Ui_tau_epsilon_eta_m_V_D_Vg=True,every_integer_frequency_retained=True,literal_native_ambientNormal_projection_and_original_complex_source=True,actual_original_source_and_sphere_parameters_injective=True,native_full_first_jet_and_exact_determinant_proved=True,DS212_actual_source_orientation_applied=True,coefficient='-sign(m)',finite_signed_sum='-Finset.card(addedSource m) * sign(m)',no_new_opposite_sign_pairs_proved=True,actual_zero_frequency_added_source_empty=True,successful_sign_or_orientation_premise_added=False,ambient_orientability_assumed=False,cardinality_abs_m_or_sum_minus_m_claim=False,global_oriented_intersection_group_ring_Whitney_DET_Poincare_claim=False,target_freeze=freeze,all_owned_declarations=total,module_counts=counts,private_generated_included=True,private_present=sum(x.split('\t')[2]=='true' for x in audit),generated_present=sum(x.split('\t')[3]=='true' for x in audit),allowed_axioms=['propext','Classical.choice','Quot.sound'],rejected=['sorryAx','owned axiom','unsafe','partial','implementedBy'],selected_warning_count=0,official_compiler=compiler,selected_builds=selected,preserved_failed_builds=failed,gate=gate,checkpoint1_sha256=sha(root/'CHECKPOINT1.json'),checkpoint2_sha256=sha(root/'CHECKPOINT2.json'),direct_supplier_count=len(suppliers),legacy_supplier_receipts_without_historical_object_hash=[x['module'] for x in suppliers if x['binding_mode'].startswith('legacy')],supplier_existing_warning_counts={x['module']:x['supplier_warning_count'] for x in suppliers if x['supplier_warning_count']},direct_supplier_current_sources_objects_receipts_and_resolution_verified=True,per_build_limits=dict(seconds=240,heartbeats=8000000,RSS_bytes=5*1024**3),bounded_task_seconds=start['bounded_task_seconds'],timing=timing,remaining_dag=str(root/'REMAINING_DAG.json'),remaining_dag_sha256=sha(root/'REMAINING_DAG.json'),host_commit_files_sha256=sha(root/'HOST_COMMIT_FILES.json'),git_used=False,models_dispatched=False,foreign_writes=False,previous_scopes_rewritten=False,dependencies_rebuilt=False,full_bank_scan=False,UI_used=False,pushed=False,network_account_billing_changes=False)
seal(root/'RECEIPT.json',receipt)
artifacts=[dict(path=str(p),sha256=sha(p),bytes=p.stat().st_size) for p in sorted(root.rglob('*')) if p.is_file() and not local_only(p) and p.name!='MANIFEST.json']
seal(root/'MANIFEST.json',dict(status=marker,scope=str(root),artifacts=artifacts))
assert set(files)=={str(p.relative_to(root)) for p in root.rglob('*') if p.is_file() and not local_only(p)}
print('PASS both exact native signed integer targets, expanded original consumers, ALL'+str(total)+' std3/safety; '+str(len(selected))+' modules, zero current warnings; preserved failures '+str(len(failed)))
print('Remaining: |m| count, ambient-oriented comparison, pi1/group-ring labels, new Whitney disks, algebraic removal/towers, DET and Poincare. No cancellation-pair or full-theorem claim.')
