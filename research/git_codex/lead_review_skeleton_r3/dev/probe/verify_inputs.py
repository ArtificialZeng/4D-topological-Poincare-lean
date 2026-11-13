from pathlib import Path
import hashlib,json
ROOT=Path(__file__).resolve().parents[2]
S=ROOT.parent/'lead_section10_skeleton'
sha=lambda p:hashlib.sha256(p.read_bytes()).hexdigest()
pres=json.loads((S/'revision3/PRESERVATION.json').read_text())
errors=[]
for n,h in pres['files'].items():
 if sha(S/n)!=h:errors.append(n)
rows=[]
for m in ['Section10CanonicalR3','Section10PhasesR3','Section10ActionR3','Section10SkeletonTargetR3','Section10SkeletonR3','Section10SupplierImportsR3','Section10SkeletonAuditR3']:
 p=sorted((S/'build').glob(m+'-*.json'))[-1];d=json.loads(p.read_text())
 checks={'exit_zero':d['exit_code']==0,'not_killed':d['watchdog_kill'] is None,
 'source':sha(S/'source'/(m+'.lean'))==d['source_sha256']==d['source_sha256_after'],
 'snapshot':sha(Path(d['source_snapshot']))==d['source_snapshot_sha256']==d['source_sha256'],
 'object':sha(Path(d['olean_path']))==d['olean_sha256'],
 'log':sha(Path(d['log_path']))==d['log_sha256'],
 'environment':sha(S/'environment/environment.json')==d['environment_sha256']}
 rows.append({'module':m,'receipt':str(p),'checks':checks,'source_sha256':d['source_sha256']})
sup=[]
for x in json.loads((S/'revision3/SUPPLIERS.json').read_text())['staged']:
 d=json.loads(Path(x['receipt']).read_text())
 sup.append({'module':x['module'],'snapshot_match':sha(Path(d['source_snapshot']))==x['source_sha256']==d['source_sha256'],
 'staged_object_match':sha(Path(x['local_object']))==x['olean_sha256']==d['olean_sha256'],
 'current_source_match':sha(Path(x['source']))==x['source_sha256']})
placement=Path('/Users/zeng/Lean4D-worktrees/codex-3/research/git_codex/lead_placement_contract_r2')
freeze=[]
for line in (placement/'TARGET_FREEZE.sha256').read_text().splitlines():
 h,n=line.split(maxsplit=1);freeze.append({'file':n,'sha256':h,'match':sha(placement/n)==h})
frozen_suppliers=[]
for scope in ['lead_threading_contract','lead_collar_endpoint','lead_placement_contract_r2']:
 root=Path('/Users/zeng/Lean4D-worktrees/codex-3/research/git_codex')/scope
 for line in (root/'TARGET_FREEZE.sha256').read_text().splitlines():
  h,n=line.split(maxsplit=1);frozen_suppliers.append({'scope':scope,'file':n,'sha256':h,'match':sha(root/n)==h})
assert all(x['match'] for x in frozen_suppliers)
result={'frozen_supplier_targets':frozen_suppliers,'preservation_entries':len(pres['files']),'preservation_mismatches':errors,'R3':rows,'suppliers':sup,'placement_r2_freeze':freeze}
(ROOT/'dev/probe/INPUT_CHECKS.json').write_text(json.dumps(result,indent=2)+'\n')
print('Preservation',len(pres['files']),'mismatches',errors)
print('R3 receipts',len(rows),'all match',all(all(x['checks'].values()) for x in rows))
print('Supplier staged/snapshot match',len(sup),all(x['staged_object_match'] and x['snapshot_match'] for x in sup))
print('Supplier current-source mismatches',[x['module'] for x in sup if not x['current_source_match']])
print('Placement R2 freeze',all(x['match'] for x in freeze))
assert not errors and all(all(x['checks'].values()) for x in rows)
assert all(x['staged_object_match'] and x['snapshot_match'] for x in sup)
assert all(x['match'] for x in freeze)
