#!/usr/bin/env python3
"""Seal and verify complete current packet; predecessor bytes remain immutable."""
import datetime,hashlib,json,pathlib
root=pathlib.Path(__file__).resolve().parent.parent
work=root.parents[2]
sha=lambda p:hashlib.sha256(p.read_bytes()).hexdigest()
read=lambda p:json.loads(p.read_text())
verify=read(root/'build/CONTINUATION_VERIFICATION.json')
assert verify['status']=='PASS' and verify['owned_declaration_count']==193
assert verify['exact_old_full_raw_target']=='PROVED' and verify['expanded_original_AD_consumer']=='PROVED'
old=read(root/'ARTIFACTS.json');oldpaths={x['path'] for x in old['files']}
for item in old['files']:assert sha(work/item['path'])==item['sha256']
for m,d in verify['current_successful_receipts'].items():
 assert sha(root/'source'/(m+'.lean'))==d['source_sha256']
 assert sha(root/'objects'/(m+'.olean'))==d['olean_sha256']
 assert sha(pathlib.Path(d['receipt']))==d['receipt_sha256']
for p in (root/'build').glob('CONTINUATION_METADATA-*.json'):
 d=read(p)
 assert sha(pathlib.Path(d['source_snapshot']))==d['source_snapshot_sha256']
 assert sha(pathlib.Path(d['log_path']))==d['log_sha256']
for name in ['HANDOFF_CONTINUATION.json','PROVENANCE_CONTINUATION.json']:
 d=read(root/name);assert d.get('new_commit_sha') is None
assert read(root/'HANDOFF_CONTINUATION.json')['remaining_gap_for_assigned_raw_target'] is None
assert '**The exact old full raw target is PROVED**' in (root/'CONTINUATION_REPORT.md').read_text()
excluded={root/'CONTINUATION_ARTIFACTS.json',root/'build/CONTINUATION_PACKET_CHECK.json'}
files=[]
for p in sorted(root.rglob('*')):
 if not p.is_file() or p in excluded or 'objects' in p.relative_to(root).parts or '__pycache__' in p.relative_to(root).parts:continue
 files.append({'path':str(p.relative_to(work)),'sha256':sha(p)})
new=[x['path'] for x in files if x['path'] not in oldpaths]
manifest={'scope':str(root),'status':'EXACT_OLD_FULL_RAW_TARGET_AND_ORIGINAL_AD_CONSUMER_PROVED','predecessor_manifest':{'path':str(root/'ARTIFACTS.json'),'sha256':sha(root/'ARTIFACTS.json'),'all_entries_preserved':True},'files':files,'new_or_previously_unlisted_commit_paths':new,'object_hashes_bound_by':'build/CONTINUATION_VERIFICATION.json plus individual compiler receipts','exclusions':['objects (compiler receipts bind all hashes)','CONTINUATION_ARTIFACTS.json (self)','build/CONTINUATION_PACKET_CHECK.json (binds this manifest)'],'new_commit_sha':None,'no_git_used':True}
p=root/'CONTINUATION_ARTIFACTS.json';p.write_text(json.dumps(manifest,indent=2)+'\n')
for item in manifest['files']:assert sha(work/item['path'])==item['sha256']
expected={str(p.relative_to(work)) for p in root.rglob('*') if p.is_file() and p not in excluded and 'objects' not in p.relative_to(root).parts and '__pycache__' not in p.relative_to(root).parts}
assert expected=={x['path'] for x in files}
check={'status':'PASS','checked_at':datetime.datetime.now(datetime.timezone.utc).isoformat(),'checker_sha256':sha(pathlib.Path(__file__)),'manifest_path':str(p),'manifest_sha256':sha(p),'manifest_file_count':len(files),'predecessor_entries_preserved':len(old['files']),'official435_all193_std3_safety':'PASS','exact_old_full_raw_target':'PROVED','expanded_original_AD_consumer':'PROVED','remaining_gap_for_assigned_target':None,'all_compiler_failures_preserved':len(verify['failure_receipts']),'remaining_geometric_DAG':verify['remaining_geometric_DAG'],'no_git_used':True,'new_commit_sha':None}
(root/'build/CONTINUATION_PACKET_CHECK.json').write_text(json.dumps(check,indent=2)+'\n')
print(json.dumps(check,indent=2))
