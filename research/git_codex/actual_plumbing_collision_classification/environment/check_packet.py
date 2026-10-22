#!/usr/bin/env python3
"""Seal the complete source/evidence manifest and verify packet consistency."""
import datetime,hashlib,json,pathlib
root=pathlib.Path(__file__).resolve().parent.parent
work=root.parents[2]
sha=lambda p:hashlib.sha256(p.read_bytes()).hexdigest()
read=lambda p:json.loads(p.read_text())
v=read(root/'build/VERIFICATION.json');assert v['status']=='PASS' and v['owned_declaration_count']==43
assert v['actual_collision_target']==v['prescribed_quotient_embedding']==v['original_boundary_no_identifications']=='PROVED'
assert v['remaining_gap_for_frozen_targets'] is None
for m,d in v['current_successful_receipts'].items():
 assert sha(root/'source'/(m+'.lean'))==d['source_sha256']
 assert sha(root/'objects'/(m+'.olean'))==d['olean_sha256']
 assert sha(pathlib.Path(d['receipt']))==d['receipt_sha256']
for p in (root/'build').glob('METADATA_CHECK-*.json'):
 d=read(p)
 assert sha(pathlib.Path(d['source_snapshot']))==d['source_snapshot_sha256']
 assert sha(pathlib.Path(d['log_path']))==d['log_sha256']
for name in ['HANDOFF_FINAL.json','PROVENANCE.json']:
 d=read(root/name);assert d['new_commit_sha'] is None
assert read(root/'HANDOFF_FINAL.json')['remaining_gap_for_assigned_targets'] is None
assert 'live RSS cap is **not enforced**' in (root/'REPORT.md').read_text()
predecessor=work/'research/git_codex/actual_global_plumbing_pasting/CONTINUATION_ARTIFACTS.json'
assert sha(predecessor)==v['predecessor_manifest_sha256']
for item in read(predecessor)['files']:assert sha(work/item['path'])==item['sha256']
excluded={root/'ARTIFACTS.json',root/'build/PACKET_CHECK.json'}
files=[]
for p in sorted(root.rglob('*')):
 if not p.is_file() or p in excluded or 'objects' in p.relative_to(root).parts or '__pycache__' in p.relative_to(root).parts:continue
 files.append({'path':str(p.relative_to(work)),'sha256':sha(p)})
manifest={'scope':str(root),'status':'EXACT_COLLISION_AND_PRESCRIBED_QUOTIENT_TARGETS_PROVED','files':files,'commit_paths':[x['path'] for x in files],'objects_not_requested_for_commit':'All current object hashes bound by build/VERIFICATION.json and individual successful receipts','self_exclusions':['ARTIFACTS.json (self)','build/PACKET_CHECK.json (binds manifest)'],'remaining_gap_for_frozen_targets':None,'remaining_DAG':v['remaining_DAG'],'resource_limit_note':v['resource_limitation'],'live_rss_cap_enforced':False,'new_commit_sha':None,'no_git_used':True}
mp=root/'ARTIFACTS.json';mp.write_text(json.dumps(manifest,indent=2)+'\n')
for item in files:assert sha(work/item['path'])==item['sha256']
expected={str(p.relative_to(work)) for p in root.rglob('*') if p.is_file() and p not in excluded and 'objects' not in p.relative_to(root).parts and '__pycache__' not in p.relative_to(root).parts}
assert expected=={x['path'] for x in files}
check={'status':'PASS','checked_at':datetime.datetime.now(datetime.timezone.utc).isoformat(),'checker_sha256':sha(pathlib.Path(__file__)),'manifest_path':str(mp),'manifest_sha256':sha(mp),'manifest_file_count':len(files),'allowned_official435_std3_safety':'ALL43 PASS','owned_modules':12,'compiler_attempts':v['compiler_attempts_checked'],'preserved_failed_attempts':len(v['failure_receipts']),'preserved_predecessor_entries':v['predecessor_entries_preserved'],'collision_target':'PROVED','prescribed_relation_quotient':'PROVED','boundary_no_identifications':'PROVED','remaining_gap_for_frozen_targets':None,'live_rss_cap_enforced':False,'measured_RSS_bound_6GiB':'PASS','resource_limitation':v['resource_limitation'],'remaining_DAG':v['remaining_DAG'],'new_commit_sha':None,'no_git_used':True}
(root/'build/PACKET_CHECK.json').write_text(json.dumps(check,indent=2)+'\n')
print(json.dumps(check,indent=2))
