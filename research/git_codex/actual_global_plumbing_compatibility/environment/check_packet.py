#!/usr/bin/env python3
"""Verify exact manifest coverage and every source-bound checkpoint reference."""
import datetime,pathlib,json,hashlib
root=pathlib.Path(__file__).resolve().parent.parent;worktree=root.parents[2]
sha=lambda p:hashlib.sha256(p.read_bytes()).hexdigest()
read=lambda p:json.loads(p.read_text())
verify=lambda d:sha(pathlib.Path(d['path']))==d['sha256']
m=read(root/'ARTIFACTS.json');assert m['scope']==str(root) and m['commit_sha'] is None and m['no_git_used']
files=set()
for d in m['files']:
 p=worktree/d['path'];assert p.is_relative_to(root) and sha(p)==d['sha256'];files.add(p)
excluded={root/'ARTIFACTS.json',root/'build/PACKET_CHECK.json'}
actual={p for p in root.rglob('*') if p.is_file() and p not in excluded and 'objects' not in p.relative_to(root).parts and '__pycache__' not in p.parts}
assert files==actual
assert set(m['commit_paths'])=={str(p.relative_to(worktree)) for p in files|excluded}
assert {pathlib.Path(x['path']) for x in m['objects_not_requested_for_commit']}==set((root/'objects').glob('*.olean'))
for d in m['objects_not_requested_for_commit']:assert verify(d)
v=read(root/'build/verification.json');assert v['status']=='PASS' and v['owned_module_count']==8
assert v['owned_declaration_count']==sum(v['module_counts'].values())
assert set(v['current_successful_receipts'])=={p.stem for p in (root/'source').glob('*.lean')}
f=read(root/'TARGET_FREEZE.json');assert f['source_sha256']==sha(root/'source/GlobalPlumbingTarget.lean')
assert sha(pathlib.Path(f['target_receipt']))==f['target_receipt_sha256']
for fn in ['PROVENANCE.json','HANDOFF_FINAL.json']:
 d=read(root/fn);assert d['commit_sha'] is None and d['remaining_gap_for_frozen_target'] is not None and d['remaining_gap_for_CP1'] is None and d['full_nonempty_target_status']=='OPEN' and d['temporary_core_hypotheses']==[]
 assert d['owned_receipts']==v['current_successful_receipts']
 for key in ['target_freeze','verification','report','supplier_bindings']:assert verify(d[key])
 for key in ['checkpoints','owned_sources','named_original_apis','failed_compiler_receipts','metadata_failure_receipts']:
  for item in d[key]:assert verify(item)
h=read(root/'HANDOFF_FINAL.json');assert verify(h['provenance'])
for module,item in v['current_successful_receipts'].items():
 p=pathlib.Path(item['receipt']);d=read(p);assert sha(p)==item['receipt_sha256'] and d['exit_code']==0
 assert sha(root/'source'/(module+'.lean'))==d['source_sha256']==item['source_sha256']
 assert sha(pathlib.Path(d['olean_path']))==d['olean_sha256']==item['olean_sha256']
result={'kind':'final_manifest_check_not_a_compiler_receipt','status':'PASS','checked_at':datetime.datetime.now(datetime.timezone.utc).isoformat(),'checker_sha256':sha(pathlib.Path(__file__)),'manifest_sha256':sha(root/'ARTIFACTS.json'),'files_checked':len(files),'all_scope_bytes_and_receipt_bindings':'PASS','owned_declaration_count':v['owned_declaration_count'],'remaining_gap_for_CP1':None,'remaining_gap_for_frozen_target':v['remaining_gap_for_frozen_target'],'full_nonempty_target_status':'OPEN','remaining_DAG':v['remaining_DAG'],'commit_sha':None}
(root/'build/PACKET_CHECK.json').write_text(json.dumps(result,indent=2)+'\n')
print(json.dumps(result,indent=2))
