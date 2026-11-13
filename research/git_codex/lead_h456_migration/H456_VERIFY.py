from pathlib import Path
import hashlib,json,re
root=Path(__file__).resolve().parent
sha=lambda p:hashlib.sha256(p.read_bytes()).hexdigest()
result={'original_theorem_complete':False,'modules':[]}
for module in ['H456H4H5','H456H6','H456Gate','H456Audit']:
    receipts=sorted((root/'build').glob(module+'-*.json'))
    assert len(receipts)<=3
    receipt=receipts[-1];r=json.loads(receipt.read_text())
    source=root/'source'/(module+'.lean')
    assert r['exit_code']==0 and r['watchdog_kill'] is None
    assert r['source_sha256']==r['source_sha256_after']==sha(source)
    assert r['source_snapshot_sha256']==sha(Path(r['source_snapshot']))
    assert r['olean_sha256']==sha(Path(r['olean_path']))
    assert r['log_sha256']==sha(Path(r['log_path']))
    assert r['environment_sha256']==sha(Path(r['environment']))
    result['modules'].append({'module':module,'official_attempts':len(receipts),
       'exit_code':r['exit_code'],'receipt':str(receipt),'source_sha256':sha(source),
       'olean_sha256':r['olean_sha256'],'peak_rss_kb':r['peak_rss_kb']})
for freeze in ['STATEMENT_FREEZE_H45R4.sha256','STATEMENT_FREEZE_H6R4.sha256']:
    digest,path=(root/freeze).read_text().split()
    assert digest==sha(root/path)
inputs=json.loads((root/'H456_INPUTS.json').read_text())['read_only_inputs']
for x in inputs:
    assert sha(Path(x['path']))==x['sha256'],x['path']
result['read_only_inputs_unchanged']=True
regression=root/'dev/probe/H456Regression.lean'
old=Path('/Users/zeng/Lean4D-worktrees/claude-q/research/git_claude/lead_h3_design/dev/probe/H3OwnerH45CheckR4.lean')
assert regression.read_bytes()==old.read_bytes()
assert old.read_text() in (root/'source/H456Gate.lean').read_text()
result['exact_deferred_R3_gate_unchanged']=True
log=(root/'build/H456Audit-001.log').read_text()
assert 'H456_ALL_OWNED_SAFE_STD3_KNOWN_CLOSURE PASS' in log
m=re.search(r'CLOSURE_CONSTANTS (\d+); ROOTS (\d+); AXIOMS (.+)',log)
assert m
result['audit']={'reachable_constants':int(m[1]),'roots':int(m[2]),'axioms':m[3]}
result['audit']['throwing_gate_passed']=True
(root/'H456_VERIFICATION.json').write_text(json.dumps(result,indent=2)+'\n')
print('PASS: all four official receipts, source/object/environment/log hashes, both freezes, unchanged inputs and exact regression; '+str(result['audit']))
