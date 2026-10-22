#!/usr/bin/env python3
"""Verify/seal actual local geometry and SHEET-normal winding, with honest limits."""
import datetime, hashlib, json, pathlib, re
root = pathlib.Path(__file__).resolve().parent.parent
sha = lambda p: hashlib.sha256(p.read_bytes()).hexdigest()
read = lambda p: json.loads(p.read_text())
freeze = read(root / 'TARGET_FREEZE.json')
assert sha(pathlib.Path(freeze['source'])) == freeze['sha256']
assert sha(pathlib.Path(freeze['passing_receipt'])) == freeze['receipt_sha256']
assert sha(pathlib.Path(freeze['initial_freeze'])) == freeze['initial_freeze_sha256']
oldfreeze = read(pathlib.Path(freeze['initial_freeze']))
assert sha(pathlib.Path(oldfreeze['passing_receipt'])) == oldfreeze['receipt_sha256']
oldtarget = read(pathlib.Path(oldfreeze['passing_receipt']))
assert sha(pathlib.Path(oldtarget['source_snapshot'])) == oldfreeze['sha256']
assert freeze['component_proofs_predate_corrected_freeze'] is True
newtarget = read(pathlib.Path(freeze['passing_receipt']))
assert newtarget['exit_code'] == 0
assert read(root / 'build/StripBoundaryGeometry-001.json')['exit_code'] != 0
assert newtarget['finished_at'] < read(root / 'build/StripBoundaryGeometry-002.json')['started_at']
assert newtarget['finished_at'] < read(root / 'build/SheetNormalWinding-001.json')['started_at']

gate_source = root / 'source/AuditBoundaryTwistStrip.lean'
gates = [(p,read(p)) for p in (root/'build').glob('AuditBoundaryTwistStrip-*.json')]
gate_path, gate = max(((p,r) for p,r in gates if r['exit_code']==0
    and r['source_sha256']==sha(gate_source)),key=lambda a:a[0].name)
log = pathlib.Path(gate['log_path']).read_text()
for marker in ['BOUNDARY_TWIST_STRIP_CP1_CP2_ALL_OWNED_STD3_SAFETY_PASS',
    'ACTUAL_GLOBAL_STRIP_CLOSED_SQUARE_UNIQUE_TRANSVERSE_RAW_CONSUMER_PASS',
    'ACTUAL_SHEET_NORMAL_ELLIPSE_HOMOTOPY_WINDING_MINUS_ONE_PASS',
    'NO_ORIGINAL_DISK_FRAMING_CHANGE_OR_FULL_BOUNDARY_TWIST_CLAIM']:
    assert marker in log
counts = {m:int(n) for m,n in re.findall(r'^MODULE\t(\S+)\t(\d+)$',log,re.M)}
audit = re.findall(r'^AUDIT\t[^\n]+$',log,re.M)
total = int(re.search(r'^COUNT\t(\d+)$',log,re.M)[1])
assert total == sum(counts.values()) == len(audit) == 84
assert set(counts) == {p.stem for p in (root/'source').glob('*.lean')}
private = sum(x.split('\t')[2]=='true' for x in audit)
generated = sum(x.split('\t')[3]=='true' for x in audit)
assert private==0 and generated==31
cfg = read(root/'environment/environment.json')
selected, selected_paths, failed, older_passes = [], set(), [], []
for source in sorted((root/'source').glob('*.lean')):
    attempts = [(p,read(p)) for p in (root/'build').glob(source.stem+'-*.json')]
    p,r = max(((p,r) for p,r in attempts if r['exit_code']==0
        and r['source_sha256']==sha(source)),key=lambda a:a[0].name)
    assert r['source_sha256_after']==sha(source)
    assert r['finished_at']<=gate['finished_at']
    assert r['watchdog_reason'] is None
    for field,digest in [('source_snapshot','source_snapshot_sha256'),('log_path','log_sha256'),
        ('environment_snapshot','environment_sha256'),('olean_path','olean_sha256')]:
        assert sha(pathlib.Path(r[field]))==r[digest]
    warnings = pathlib.Path(r['log_path']).read_text().count(': warning:')
    assert warnings==0
    selected_paths.add(p)
    selected.append(dict(module=source.stem,source=str(source),source_sha256=sha(source),
        receipt=str(p),receipt_sha256=sha(p),source_snapshot=r['source_snapshot'],
        log=r['log_path'],log_sha256=r['log_sha256'],olean=r['olean_path'],
        olean_sha256=r['olean_sha256'],environment_snapshot=r['environment_snapshot'],
        environment_sha256=r['environment_sha256'],peak_rss_bytes=r['peak_rss_bytes'],warnings=warnings))
for p in sorted((root/'build').glob('*.json')):
    r=read(p)
    for field,digest in [('source_snapshot','source_snapshot_sha256'),('log_path','log_sha256'),
        ('environment_snapshot','environment_sha256')]:
        assert sha(pathlib.Path(r[field]))==r[digest]
    assert r['source_sha256']==r['source_snapshot_sha256']==r['source_sha256_after']
    assert r['environment_sha256']==r['environment_sha256_after']
    assert r['wrapper_sha256']==sha(root/'environment/build.py')
    assert r['command'][0]==cfg['lean'] and '-DmaxHeartbeats=8000000' in r['command']
    assert r['cwd']==str(root) and r['watchdog_reason'] is None
    env=read(pathlib.Path(r['environment_snapshot']))
    assert env['watchdog']['timeout_seconds']==240 and env['watchdog']['rss_limit_bytes']==5*1024**3
    entry=dict(receipt=str(p),receipt_sha256=sha(p),exit_code=r['exit_code'],
        source_snapshot=r['source_snapshot'],source_snapshot_sha256=r['source_snapshot_sha256'],
        log=r['log_path'],log_sha256=r['log_sha256'],
        warnings=pathlib.Path(r['log_path']).read_text().count(': warning:'))
    if r['exit_code']!=0: failed.append(entry)
    elif p not in selected_paths: older_passes.append(entry)
assert len(selected)==9 and len(failed)==9
for e in read(root/'provenance/READ_ONLY_INPUTS.json')['read_only_inputs']:
    assert sha(pathlib.Path(e['path']))==e['sha256']
for e in read(root/'provenance/WINDING_SUPPLIERS.json')['suppliers']:
    for k in ['source','object','receipt','source_snapshot','log']:
        assert sha(pathlib.Path(e[k]))==e[k+'_sha256']
    r=read(pathlib.Path(e['receipt']))
    assert r['exit_code']==0 and r['source_sha256']==e['source_sha256'] and r['olean_sha256']==e['object_sha256']
    rel=pathlib.Path(e['module']+'.olean')
    resolved=next(pathlib.Path(p)/rel for p in cfg['LEAN_PATH'].split(':') if (pathlib.Path(p)/rel).is_file())
    assert resolved.resolve()==pathlib.Path(e['object']).resolve()
prior=read(root/'provenance/PRESERVED_PREDECESSORS.json')
for k in ['manifest','receipt','interrupted_source','interrupted_receipt']:
    assert sha(pathlib.Path(prior[k]))==prior[k+'_sha256']
for e in read(pathlib.Path(prior['manifest']))['artifacts']:
    assert sha(pathlib.Path(e['path']))==e['sha256']
for e in read(pathlib.Path(prior['receipt']))['selected_builds']:
    for k in ['source','olean']: assert sha(pathlib.Path(e[k]))==e[k+'_sha256']
checkpoints=[]
for n in [1,2]:
    p=root/f'CHECKPOINT{n}.json';j=read(p)
    assert sha(pathlib.Path(j['gate']))==j['gate_sha256'] and read(pathlib.Path(j['gate']))['exit_code']==0
    checkpoints.append(dict(checkpoint=n,record=str(p),record_sha256=sha(p),status=j['status']))
assert 'BOUNDARY_TWIST_STRIP_CP1_ALL_OWNED_STD3_SAFETY_PASS' in (root/'build/AuditStripCP1-001.log').read_text()
dag=read(root/'REMAINING_DAG.json');assert dag['full_boundary_twist']=='OPEN'
timing=read(root/'provenance/DELIVERY_TIME.json')
parse=datetime.datetime.fromisoformat
assert parse(gate['finished_at'])<parse(timing['deadline'])
assert parse(timing['delivery_artifacts_prepared_at'])<parse(timing['deadline'])
version=(root/'provenance/lean-version.txt').read_text().strip()
assert 'version 4.35.0,' in version and 'Release' in version

def seal(p,value):
    content=json.dumps(value,indent=2)+'\n'
    if p.exists(): assert p.read_text()==content,'Refusing immutable seal overwrite: '+str(p)
    else:
        with p.open('x') as h:h.write(content)

host_files=sorted({str(p.relative_to(root)) for p in root.rglob('*') if p.is_file()
    and 'objects' not in p.relative_to(root).parts}|{'host_commit_files.json','RECEIPT.json','MANIFEST.json'})
seal(root/'host_commit_files.json',dict(scope=str(root),task='CX-CODEX2-ACTUAL-BOUNDARY-TWIST-STRIP',
    status='CP1_AND_SHEET_NORMAL_CP2_AUTHOR_KERNEL_STD3_SAFE',files=host_files,
    excluded=['objects/'],host_is_commit_owner=True,author_git_used=False,author_commit_sha=None))
receipt=dict(task='CX-CODEX2-ACTUAL-BOUNDARY-TWIST-STRIP',
    dispatch_commit='46457c2427257316f7f7465bb23033ffafd1f2c4',commit_source='User; no Git queried',
    status='ACTUAL_GLOBAL_STRIP_AND_SHEET_NORMAL_WINDING_MINUS_ONE_AUTHOR_KERNEL_STD3_SAFETY_PASS',
    CP1_proved=True,CP2_sheet_normal_winding_proved=True,
    stripRawTarget_proved=True,sheetNormalWindingTarget_proved=True,
    literal_root_formula=True,ordered_coordinates='Fin 4 -> Real; source Real x Real',
    global_smoothness=True,global_actual_differential=True,global_injective=True,
    global_injective_differential=True,exact_CLOSED_square_incidence=True,
    incidence='v=0 OR (u=1/4 AND v=1/2)',crossing_image='(1/4,1/2,0,0)',
    actual_normal_derivative='(-pi*a,b/2)',normal_derivative_bijective=True,
    actual_boundary_normal_loop_identified=True,actual_nonzero_homotopy=True,integer_winding=-1,
    actual_winding_supplier='Existing C3 WindingTwists integerWinding_homotopy and negative_standard_twist',
    no_successful_geometry_or_winding_certificate_input=True,exact_expanded_consumers=True,
    vertical_edge_VALUES_agree=True,vertical_edge_germs_proved_NOT_equal_for_nonzero_v=True,
    top_edge_proved_NOT_fixed=True,compact_support_proved=False,original_disk_modified=False,
    original_whole_boundary_eq_open_preserved=False,canonical_Whitney_DISK_integer_change_proved=False,
    full_boundary_twist_proved=False,framing_zero_proved=False,DET_or_cancellation_proved=False,
    optional_Psi_and_reflection_implemented=False,formula_not_claimed_verbatim_literature=True,
    initial_preproof_freeze_had_precedence_error=True,corrected_faithful_target_freeze=freeze,
    corrected_before_successful_composite_raw_proof=True,
    component_proofs_predate_corrected_freeze=True,procedural_deviation_explicit_in_REPORT=True,
    official_compiler=version,official_compiler_binary_sha256=sha(pathlib.Path(cfg['lean'])),
    sealed_proof_finished_at=gate['finished_at'],selected_builds=selected,checkpoints=checkpoints,
    all_owned_declarations=total,module_counts=counts,private_generated_included=True,
    private_declarations_present=private,generated_declarations_present=generated,
    allowed_axioms=['propext','Classical.choice','Quot.sound'],rejects=['owned axiom','unsafe','partial','implementedBy'],
    selected_warning_count=0,final_gate=str(gate_path),final_gate_sha256=sha(gate_path),
    preserved_failed_builds=failed,preserved_nonselected_successful_builds=older_passes,
    per_build_limits=dict(seconds=240,heartbeats=8000000,RSS_bytes=5*1024**3),bounded_task_seconds=1800,
    timing=timing,host_commit_files=str(root/'host_commit_files.json'),host_commit_files_sha256=sha(root/'host_commit_files.json'),
    remaining_dag=str(root/'REMAINING_DAG.json'),remaining_dag_sha256=sha(root/'REMAINING_DAG.json'),
    dependencies_rebuilt=False,all_previous_sealed_work_verified_unchanged=True,
    interrupted_self_pair_WIP_preserved_and_NOT_claimed_complete=True,
    writer_check=read(root/'provenance/WRITER_CHECK.json'),git_used=False,models_dispatched=False,
    foreign_writes=False,integration_written=False,pushed=False)
seal(root/'RECEIPT.json',receipt)
files=sorted(p for p in root.rglob('*') if p.is_file() and 'objects' not in p.relative_to(root).parts and p.name!='MANIFEST.json')
seal(root/'MANIFEST.json',dict(task=receipt['task'],scope=str(root),status=receipt['status'],
    full_boundary_twist_proved=False,canonical_Whitney_integer_change_proved=False,
    artifacts=[dict(path=str(p),sha256=sha(p),bytes=p.stat().st_size) for p in files]))
print('PASS: actual CP1 global strip/closed-square geometry AND actual SHEET-normal winding -1;')
print('ALL84 std3/safety; nine modules; selected warnings 0; preserved failures',len(failed))
print('Freeze precedence correction explicitly recorded. Full original boundary twist/DISK-framing comparison remains OPEN.')
print('Seals:',root/'RECEIPT.json',root/'MANIFEST.json',root/'host_commit_files.json')
