#!/usr/bin/env python3
"""Check actual compiler receipts and all-owned audit coverage; never create build receipts."""
import datetime, hashlib, json, pathlib, re
root=pathlib.Path(__file__).resolve().parent.parent
sha=lambda p:hashlib.sha256(p.read_bytes()).hexdigest()
freeze=json.loads((root/'TARGET_FREEZE.json').read_text())
assert sha(root/'source/NativeCrossingRegionTarget.lean')==freeze['target_source_sha256']
assert sha(pathlib.Path(freeze['target_receipt']))==freeze['target_receipt_sha256']
all_receipts=[]
for path in sorted((root/'build').glob('*.json')):
    r=json.loads(path.read_text())
    if 'command' not in r:continue
    assert r['source_snapshot_sha256']==sha(pathlib.Path(r['source_snapshot'])),path
    assert r['source_sha256']==r['source_snapshot_sha256'],path
    assert r['log_sha256']==sha(pathlib.Path(r['log_path'])),path
    assert r['environment_sha256']==sha(pathlib.Path(r['environment'])),path
    assert r['command'][0]==json.loads(pathlib.Path(r['environment']).read_text())['lean'],path
    all_receipts.append((path,r))
latest={}
for source in sorted((root/'source').glob('*.lean')):
    rs=[(p,r) for p,r in all_receipts if r['module']==source.stem and r['exit_code']==0 and r['source_sha256']==sha(source)]
    assert rs,source
    path,r=max(rs,key=lambda pr:int(pr[0].stem.rsplit('-',1)[1]))
    assert r['source_sha256_after']==sha(source),path
    assert r['olean_sha256']==sha(pathlib.Path(r['olean_path'])),path
    latest[source.stem]={'receipt':str(path),'receipt_sha256':sha(path),'source_sha256':sha(source),'olean_sha256':r['olean_sha256']}
audit=json.loads(pathlib.Path(latest['AuditCrossingRegion']['receipt']).read_text())
log=pathlib.Path(audit['log_path']).read_text()
for marker in ['CROSSING_REGION_ALL_OWNED_PRIVATE_GENERATED_STD3_SAFETY_PASS','CROSSING_REGION_EXACT_RAW_CONSUMERS_WITH_SOLE_DS203_PROP_PASS']:
    assert marker in log,marker
module_counts={n:int(c) for n,c in re.findall(r'^MODULE\t(\w+)\t(\d+)$',log,re.M)}
assert set(module_counts)==set(latest),(set(module_counts),set(latest))
assert all(v>0 for v in module_counts.values())
count=int(re.search(r'^COUNT\t(\d+)$',log,re.M).group(1))
assert sum(module_counts.values())==count
for suffix in ['exact_raw_antitone_consumer','exact_raw_hit_consumer','actual_chart_annulus_hit_consumer']:
    assert re.search(r'^AUDIT(?:_CURRENT)?\t(?:NativeCrossingRawConsumers\t)?Poincare4D\.NativeRelativeCriticalSwap\.CrossingRegionExamples\.'+suffix+r'\t',log,re.M)
entries=[l.split('\t') for l in log.splitlines() if l.startswith(('AUDIT\t','AUDIT_CURRENT\t'))]
assert len(entries)==count
private=sum(e[-3]=='true' for e in entries)
generated=sum(e[-2]=='true' for e in entries)
result={'kind':'receipt_integrity_and_audit_coverage_verification','verified_at':datetime.datetime.now(datetime.timezone.utc).isoformat(),'status':'PASS','target_sha256':freeze['target_source_sha256'],'compiler_attempts_checked':len(all_receipts),'owned_module_count':len(latest),'owned_declaration_count':count,'private_declaration_count':private,'internal_detail_declaration_count':generated,'module_counts':module_counts,'current_successful_receipts':latest,'verifier_sha256':sha(pathlib.Path(__file__)),'remaining_gap':'Both exact raw targets remain conditional only on DS-203 frozen high-face Prop; no unconditional Final is claimed until its committed real proof is consumed. Leader commits this scope; no Git was used.'}
(root/'build/verification.json').write_text(json.dumps(result,indent=2)+'\n')
print(json.dumps({k:result[k] for k in ['status','compiler_attempts_checked','owned_module_count','owned_declaration_count','private_declaration_count','internal_detail_declaration_count']},indent=2))
