#!/usr/bin/env python3
"""Check actual compiler receipts and all-owned audit coverage; never create build receipts."""
import datetime, hashlib, json, pathlib, re, subprocess
root=pathlib.Path(__file__).resolve().parent.parent
sha=lambda p:hashlib.sha256(p.read_bytes()).hexdigest()
freeze=json.loads((root/'TARGET_FREEZE.json').read_text())
assert sha(root/'source/NativeHighPairTarget.lean')==freeze['source_sha256']
assert sha(pathlib.Path(freeze['target_receipt']))==freeze['target_receipt_sha256']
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
latest={}
for source in sorted((root/'source').glob('*.lean')):
    rs=[(p,r) for p,r in all_receipts if r['module']==source.stem and r['exit_code']==0 and r['source_sha256']==sha(source)]
    assert rs,source
    path,r=max(rs,key=lambda pr:int(pr[0].stem.rsplit('-',1)[1]))
    assert r['source_sha256_after']==sha(source),path
    assert r['olean_sha256']==sha(pathlib.Path(r['olean_path'])),path
    latest[source.stem]={'receipt':str(path),'receipt_sha256':sha(path),'source_sha256':sha(source),'olean_sha256':r['olean_sha256']}
audit=json.loads(pathlib.Path(latest['AuditHighPair']['receipt']).read_text())
log=pathlib.Path(audit['log_path']).read_text()
for marker in ['HIGH_PAIR_ALL_OWNED_PRIVATE_GENERATED_STD3_SAFETY_PASS','HIGH_PAIR_EXACT_RAW_WINDOW_SURVIVOR_ORIGINAL_MORSE_AND_EXPANDED_CONSUMERS_PASS']:
    assert marker in log,marker
module_counts={n:int(c) for n,c in re.findall(r'^MODULE\t(\w+)\t(\d+)$',log,re.M)}
assert set(module_counts)==set(latest),(set(module_counts),set(latest))
assert all(v>0 for v in module_counts.values())
count=int(re.search(r'^COUNT\t(\d+)$',log,re.M).group(1))
assert sum(module_counts.values())==count
for module,suffix in [('NativeHighPairWindowConsumers','exact_raw_window_target'),('NativeHighPairWindowConsumers','expanded_original_window_consumer'),('NativeHighPairConsumers','exact_raw_survivor_target'),('NativeHighPairConsumers','exact_raw_original_morse_target'),('NativeHighPairConsumers','expanded_original_morse_consumer')]:
    assert re.search(r'^AUDIT\t'+module+r'\tPoincare4D\.NativeRelativeCriticalSwap\.'+module+r'\.'+suffix+r'\t',log,re.M),(module,suffix)

entries=[l.split('\t') for l in log.splitlines() if l.startswith(('AUDIT\t','AUDIT_CURRENT\t'))]
assert len(entries)==count
private=sum(e[-3]=='true' for e in entries)
generated=sum(e[-2]=='true' for e in entries)
bindings_path=root/'environment/supplier_bindings.json'
bindings=json.loads(bindings_path.read_text())
for item in bindings['suppliers']:
    assert sha(pathlib.Path(item['source']))==item['source_sha256'],item['module']
    assert sha(pathlib.Path(item['object']))==item['object_sha256'],item['module']
    assert sha(pathlib.Path(item['receipt']))==item['receipt_sha256'],item['module']
    r=json.loads(pathlib.Path(item['receipt']).read_text())
    assert r['exit_code']==0 and r['source_sha256']==item['source_sha256'] and r['olean_sha256']==item['object_sha256']
    assert sha(pathlib.Path(r['log_path']))==r['log_sha256']
    assert sha(pathlib.Path(r['source_snapshot']))==r['source_snapshot_sha256']
result={'kind':'receipt_integrity_and_audit_coverage_verification','verified_at':datetime.datetime.now(datetime.timezone.utc).isoformat(),'status':'PASS','target_sha256':freeze['source_sha256'],'compiler_attempts_checked':len(all_receipts),'owned_module_count':len(latest),'owned_declaration_count':count,'private_declaration_count':private,'internal_detail_declaration_count':generated,'module_counts':module_counts,'current_successful_receipts':latest,'verifier_sha256':sha(pathlib.Path(__file__)),'supplier_binding_verification':{'path':str(bindings_path),'sha256':sha(bindings_path),'supplier_count':len(bindings['suppliers']),'status':'PASS'},'official_compiler':{'path':str(compiler),'sha256':sha(compiler),'version_command':version_command,'version_output':version.stdout.strip()},'failure_receipts':[str(p) for p,r in all_receipts if r['exit_code']!=0],'remaining_gap':'None beyond the stated selected-high-pair geometric inputs of the frozen targets. Global pair selection, window scheduling, all-pair removal, normalization N, DET/W11/product and Poincare remain outside this task. Coordinator commits pending; no Git used.'}
(root/'build/verification.json').write_text(json.dumps(result,indent=2)+'\n')
print(json.dumps({k:result[k] for k in ['status','compiler_attempts_checked','owned_module_count','owned_declaration_count','private_declaration_count','internal_detail_declaration_count']},indent=2))
