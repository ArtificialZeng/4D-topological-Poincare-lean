#!/usr/bin/env python3
"""Check final source-bound packet and complete exclusive-scope coverage."""
import datetime,hashlib,json,pathlib
root=pathlib.Path(__file__).resolve().parent.parent
worktree=root.parents[2]
sha=lambda p:hashlib.sha256(p.read_bytes()).hexdigest()
read=lambda p:json.loads(p.read_text())
m=read(root/'ARTIFACTS.json');assert m['scope']==str(root) and m['commit_sha'] is None and m['no_git_used']
expected=set()
for item in m['files']:
 p=worktree/item['path'];assert p.is_relative_to(root) and p.is_file() and sha(p)==item['sha256'];expected.add(p)
excluded={root/'ARTIFACTS.json',root/'build/PACKET_CHECK.json'}
actual={p for p in root.rglob('*') if p.is_file() and p not in excluded and 'objects' not in p.relative_to(root).parts and '__pycache__' not in p.parts}
assert actual==expected,{'extra':[str(p) for p in actual-expected],'missing':[str(p) for p in expected-actual]}
assert set(m['commit_paths'])=={str(p.relative_to(worktree)) for p in expected|excluded}
objects={p for p in (root/'objects').glob('*.olean')}
assert {pathlib.Path(d['path']) for d in m['objects_not_requested_for_commit']}==objects
for item in m['objects_not_requested_for_commit']:
 p=pathlib.Path(item['path']);assert not p.is_symlink() and sha(p)==item['sha256']
v=read(root/'build/verification.json');assert v['status']=='PASS' and v['owned_module_count']==6
assert set(v['current_successful_receipts'])=={p.stem for p in (root/'source').glob('*.lean')}
assert v['owned_declaration_count']==sum(v['module_counts'].values())>0
f=read(root/'TARGET_FREEZE.json');assert f['source_sha256']==sha(root/'source/PrescribedBandTarget.lean')
assert sha(pathlib.Path(f['target_receipt']))==f['target_receipt_sha256']
for name in ['PROVENANCE.json','HANDOFF_FINAL.json']:
 d=read(root/name);assert d['commit_sha'] is None and d['remaining_gap_for_frozen_targets'] is None
 assert not d['temporary_core_hypotheses'] and d['remaining_application_gap']['status']=='OPEN'
 assert d['owned_receipts']==v['current_successful_receipts']
 for key in ['verification','report','target_freeze']:
  item=d[key];assert sha(pathlib.Path(item['path']))==item['sha256']
 for item in d['checkpoints']:assert sha(pathlib.Path(item['path']))==item['sha256']
p=read(root/'PROVENANCE.json');h=read(root/'HANDOFF_FINAL.json')
assert sha(root/'PROVENANCE.json')==h['provenance']['sha256']
for item in p['named_original_apis']+p['owned_sources']+p['failed_compiler_receipts']+p['metadata_failure_receipts']:
 assert sha(pathlib.Path(item['path']))==item['sha256']
for module,item in v['current_successful_receipts'].items():
 rec=pathlib.Path(item['receipt']);d=read(rec)
 assert sha(rec)==item['receipt_sha256'] and d['exit_code']==0
 assert sha(root/'source'/(module+'.lean'))==d['source_sha256']==item['source_sha256']
 assert sha(pathlib.Path(d['olean_path']))==d['olean_sha256']==item['olean_sha256']
result={'kind':'final_packet_metadata_verification_not_compiler_receipt','status':'PASS',
 'checked_at':datetime.datetime.now(datetime.timezone.utc).isoformat(),'checker_sha256':sha(pathlib.Path(__file__)),
 'manifest_sha256':sha(root/'ARTIFACTS.json'),'files_checked':len(expected),
 'owned_declaration_count':v['owned_declaration_count'],'all_receipts_and_scope_coverage':'PASS',
 'remaining_gap_for_frozen_targets':None,'remaining_application_gap':p['remaining_application_gap'],
 'commit_sha':None}
(root/'build/PACKET_CHECK.json').write_text(json.dumps(result,indent=2)+'\n')
print(json.dumps(result,indent=2))
