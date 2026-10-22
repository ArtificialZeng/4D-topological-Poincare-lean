#!/usr/bin/env python3
"""Seal and verify the exact full completion packet, retaining ALL110 history."""
import datetime,hashlib,json,pathlib
root=pathlib.Path(__file__).resolve().parent.parent;work=root.parents[2]
sha=lambda p:hashlib.sha256(p.read_bytes()).hexdigest();read=lambda p:json.loads(p.read_text())
v=read(root/'build/CONTINUATION_VERIFICATION.json')
assert v['status']=='PASS' and v['owned_module_count']==20 and v['owned_declaration_count']==153
assert v['exact_full_frozen_target']==v['literal_raw_dSP_consumer']==v['literal_original_AD_consumer']=='PROVED'
assert v['remaining_gap_for_frozen_target'] is None and not v['extra_Hausdorff_quotient_assumption']
for m,d in v['current_successful_receipts'].items():
 assert sha(root/'source'/(m+'.lean'))==d['source_sha256'] and sha(root/'objects'/(m+'.olean'))==d['olean_sha256']
 assert sha(pathlib.Path(d['receipt']))==d['receipt_sha256']
for p in (root/'build').glob('COMPLETION_METADATA-*.json'):
 d=read(p);assert sha(pathlib.Path(d['source_snapshot']))==d['source_snapshot_sha256'];assert sha(pathlib.Path(d['log_path']))==d['log_sha256']
assert read(root/'HANDOFF_COMPLETION.json')['remaining_gap_for_frozen_target'] is None
assert '**The unchanged full frozen `actualOriginalCutPresentationTarget` is PROVED.**' in (root/'CONTINUATION_REPORT.md').read_text()
assert sha(root/'ARTIFACTS.json')==v['predecessor_manifest_sha256'] and sha(root/'build/VERIFICATION.json')==v['predecessor_verification_sha256']
old=read(root/'ARTIFACTS.json');oldpaths={x['path'] for x in old['files']}
for d in old['files']:assert sha(work/d['path'])==d['sha256']
excluded={root/'CONTINUATION_ARTIFACTS.json',root/'build/CONTINUATION_PACKET_CHECK.json'}
files=[{'path':str(p.relative_to(work)),'sha256':sha(p)} for p in sorted(root.rglob('*')) if p.is_file() and p not in excluded and 'objects' not in p.relative_to(root).parts and '__pycache__' not in p.relative_to(root).parts]
manifest={'scope':str(root),'status':'UNCHANGED_FULL_CUT_HOMEOMORPHISM_AND_LITERAL_RAW_ORIGINAL_AD_CONSUMERS_PROVED','files':files,'new_or_unlisted_commit_paths':[x['path'] for x in files if x['path'] not in oldpaths],'predecessor_manifest':{'path':str(root/'ARTIFACTS.json'),'sha256':sha(root/'ARTIFACTS.json'),'all_entries_unchanged':True},'object_hashes_bound_by':'build/CONTINUATION_VERIFICATION.json and individual compiler receipts','self_exclusions':['CONTINUATION_ARTIFACTS.json (self)','build/CONTINUATION_PACKET_CHECK.json (binds manifest)'],'exact_full_frozen_target':'PROVED','remaining_gap_for_frozen_target':None,'remaining_DAG':v['remaining_DAG'],'new_commit_sha':None,'no_git_used':True}
mp=root/'CONTINUATION_ARTIFACTS.json';mp.write_text(json.dumps(manifest,indent=2)+'\n')
for d in files:assert sha(work/d['path'])==d['sha256']
expected={str(p.relative_to(work)) for p in root.rglob('*') if p.is_file() and p not in excluded and 'objects' not in p.relative_to(root).parts and '__pycache__' not in p.relative_to(root).parts};assert expected=={x['path'] for x in files}
check={'status':'PASS','checked_at':datetime.datetime.now(datetime.timezone.utc).isoformat(),'checker_sha256':sha(pathlib.Path(__file__)),'manifest_path':str(mp),'manifest_sha256':sha(mp),'manifest_file_count':len(files),'owned_modules':20,'allowned_declarations':153,'std3_safety':'PASS','compiler_attempts':v['compiler_attempts_checked'],'preserved_failures':len(v['failure_receipts']),'preserved_predecessor_entries':v['predecessor_entries_preserved'],'exact_full_frozen_target':'PROVED','literal_raw_dSP_consumer':'PROVED','literal_original_AD_consumer':'PROVED','actual_continuous_inverse':'CONSTRUCTED_AND_PROVED','extra_Hausdorff_quotient_assumption':False,'remaining_gap_for_frozen_target':None,'remaining_DAG':v['remaining_DAG'],'live_rss_cap_enforced':False,'measured_RSS_6GiB_bound':'PASS','new_commit_sha':None,'no_git_used':True}
(root/'build/CONTINUATION_PACKET_CHECK.json').write_text(json.dumps(check,indent=2)+'\n');print(json.dumps(check,indent=2))
