#!/usr/bin/env python3
"""Check actual compiler receipts and all-owned audit coverage; never create build receipts."""
import datetime, hashlib, json, pathlib, re, subprocess
root=pathlib.Path(__file__).resolve().parent.parent
sha=lambda p:hashlib.sha256(p.read_bytes()).hexdigest()
freeze=json.loads((root/'TARGET_FREEZE.json').read_text())
assert sha(root/'source/NativeLocalRateTarget.lean')==freeze['source_sha256']
assert sha(pathlib.Path(freeze['target_receipt']))==freeze['target_receipt_sha256']
flow_freeze=json.loads((root/'FLOW_TARGET_FREEZE.json').read_text())
assert sha(root/'source/NativeLocalRateFlowTarget.lean')==flow_freeze['source_sha256']
assert sha(pathlib.Path(flow_freeze['target_receipt']))==flow_freeze['target_receipt_sha256']
port=json.loads((root/'environment/timechange_port.json').read_text())
assert sha(pathlib.Path(port['read_only_source']))==port['source_sha256']
assert sha(pathlib.Path(port['owned_generalization']))==port['owned_generalization_sha256']
assert sha(pathlib.Path(port['exact_diff']['path']))==port['exact_diff']['sha256']
config=json.loads((root/'environment/environment.json').read_text())
compiler=pathlib.Path(config['lean'])
version_command=[str(compiler),'--version']
version=subprocess.run(version_command,stdout=subprocess.PIPE,stderr=subprocess.STDOUT,text=True,check=True,timeout=15)
assert '4.35.0' in version.stdout,version.stdout
all_receipts=[]
for path in sorted((root/'build').glob('*.json')):
    r=json.loads(path.read_text())
    if 'command' not in r:continue
    assert r['source_snapshot_sha256']==sha(pathlib.Path(r['source_snapshot'])),path
    assert r['source_sha256']==r['source_snapshot_sha256'],path
    assert r['log_sha256']==sha(pathlib.Path(r['log_path'])),path
    assert r['environment_sha256']==sha(pathlib.Path(r['environment'])),path
    assert r['command'][0]==config['lean'],path
    assert '-DautoImplicit=false' in r['command'],path
    assert r['source_sha256_after']==r['source_sha256'],path
    assert r['cwd']==str(root),path
    all_receipts.append((path,r))
target_receipt=json.loads(pathlib.Path(freeze['target_receipt']).read_text())
flow_target_receipt=json.loads(pathlib.Path(flow_freeze['target_receipt']).read_text())
assert target_receipt['exit_code']==0 and flow_target_receipt['exit_code']==0
for path,r in all_receipts:
    if r['module']!='NativeLocalRateTarget':assert target_receipt['finished_at']<=r['started_at'],path
    if r['module'] in ['NativeLocalRateTimeChange','NativeLocalRateFlow','NativeLocalRateCancel','NativeLocalRateConsumers','AuditLocalRate']:
        assert flow_target_receipt['finished_at']<=r['started_at'],path
latest={}
for source in sorted((root/'source').glob('*.lean')):
    rs=[(p,r) for p,r in all_receipts if r['module']==source.stem and r['exit_code']==0 and r['source_sha256']==sha(source)]
    assert rs,source
    path,r=max(rs,key=lambda pr:int(pr[0].stem.rsplit('-',1)[1]))
    assert r['source_sha256_after']==sha(source),path
    assert r['olean_sha256']==sha(pathlib.Path(r['olean_path'])),path
    latest[source.stem]={'receipt':str(path),'receipt_sha256':sha(path),'source_sha256':sha(source),'olean_sha256':r['olean_sha256']}
audit=json.loads(pathlib.Path(latest['AuditLocalRate']['receipt']).read_text())
log=pathlib.Path(audit['log_path']).read_text()
for marker in ['LOCAL_RATE_ALL_OWNED_PRIVATE_GENERATED_STD3_SAFETY_PASS','LOCAL_RATE_EXACT_RAW_SCALAR_FLOW_CANCEL_AND_EXPANDED_CONSUMERS_PASS']:
    assert marker in log,marker
module_counts={n:int(c) for n,c in re.findall(r'^MODULE\t(\w+)\t(\d+)$',log,re.M)}
assert set(module_counts)==set(latest),(set(module_counts),set(latest))
assert all(v>0 for v in module_counts.values())
count=int(re.search(r'^COUNT\t(\d+)$',log,re.M).group(1))
assert sum(module_counts.values())==count
for suffix in ['exact_raw_scalar_target','exact_raw_flow_target','exact_raw_cancel_original_target','expanded_scalar_field_consumer','expanded_timechanged_flow_consumer','expanded_original_cancellation_consumer']:
    module='NativeLocalRateConsumers'
    assert re.search(r'^AUDIT\t'+module+r'\tPoincare4D\.NativeRelativeCriticalSwap\.'+module+r'\.'+suffix+r'\t',log,re.M),suffix

entries=[l.split('\t') for l in log.splitlines() if l.startswith(('AUDIT\t','AUDIT_CURRENT\t'))]
assert len(entries)==count
private=sum(e[-3]=='true' for e in entries)
generated=sum(e[-2]=='true' for e in entries)
bindings_path=root/'environment/supplier_bindings.json'
bindings=json.loads(bindings_path.read_text())
banks=[pathlib.Path(p) for p in config['LEAN_PATH'].split(':')]
for item in bindings['suppliers']:
    rel=pathlib.Path(item['module'].replace('.','/')).with_suffix('.olean')
    selected=next(p/rel for p in banks if (p/rel).is_file())
    assert str(selected)==item['object'],item['module']
    assert sha(pathlib.Path(item['source']))==item['source_sha256'],item['module']
    assert sha(pathlib.Path(item['object']))==item['object_sha256'],item['module']
    assert sha(pathlib.Path(item['receipt']))==item['receipt_sha256'],item['module']
    r=json.loads(pathlib.Path(item['receipt']).read_text())
    assert r['exit_code']==0 and r['source_sha256']==item['source_sha256'] and r['olean_sha256']==item['object_sha256']
    assert sha(pathlib.Path(r['log_path']))==r['log_sha256']
    if 'source_snapshot_sha256' in r:assert sha(pathlib.Path(r['source_snapshot']))==r['source_snapshot_sha256']
result={'kind':'receipt_integrity_and_audit_coverage_verification','verified_at':datetime.datetime.now(datetime.timezone.utc).isoformat(),'status':'PASS','target_sha256':freeze['source_sha256'],'flow_target_sha256':flow_freeze['source_sha256'],'target_before_proof_build_chronology':'PASS','compiler_attempts_checked':len(all_receipts),'owned_module_count':len(latest),'owned_declaration_count':count,'private_declaration_count':private,'internal_detail_declaration_count':generated,'module_counts':module_counts,'current_successful_receipts':latest,'verifier_sha256':sha(pathlib.Path(__file__)),'supplier_binding_verification':{'path':str(bindings_path),'sha256':sha(bindings_path),'supplier_count':len(bindings['suppliers']),'status':'PASS'},'official_compiler':{'path':str(compiler),'sha256':sha(compiler),'version_command':version_command,'version_output':version.stdout.strip()},'failure_receipts':[str(p) for p,r in all_receipts if r['exit_code']!=0],'remaining_gap':'None for frozen CP1/CP2/CP3 beyond explicit raw inputs: full selected-chart fit, other-CENTRE exclusion, cut, original goodpair/numeric bounds. No other-small-ball clearance, flow-success Core, global sigma compactness, or Boundaryless W. All-pair selection/scheduling, same-index avoidance, DET/product/Poincare remain outside scope. No Git used; coordinator commits.'}
(root/'build/verification.json').write_text(json.dumps(result,indent=2)+'\n')
print(json.dumps({k:result[k] for k in ['status','compiler_attempts_checked','owned_module_count','owned_declaration_count','private_declaration_count','internal_detail_declaration_count']},indent=2))
