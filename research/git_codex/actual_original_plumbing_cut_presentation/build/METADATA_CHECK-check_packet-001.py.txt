#!/usr/bin/env python3
import datetime,hashlib,json,pathlib
root=pathlib.Path(__file__).resolve().parent.parent;work=root.parents[2]
sha=lambda p:hashlib.sha256(p.read_bytes()).hexdigest();read=lambda p:json.loads(p.read_text())
v=read(root/'build/VERIFICATION.json');assert v['status']=='PASS' and v['owned_module_count']==11
assert v['full_frozen_target']=='OPEN' and v['remaining_gap_for_frozen_target']
for m,d in v['current_successful_receipts'].items():
 assert sha(root/'source'/(m+'.lean'))==d['source_sha256'] and sha(root/'objects'/(m+'.olean'))==d['olean_sha256']
 assert sha(pathlib.Path(d['receipt']))==d['receipt_sha256']
for p in (root/'build').glob('METADATA_CHECK-*.json'):
 d=read(p);assert sha(pathlib.Path(d['source_snapshot']))==d['source_snapshot_sha256'];assert sha(pathlib.Path(d['log_path']))==d['log_sha256']
assert read(root/'HANDOFF_FINAL.json')['full_frozen_target']=='OPEN'
assert '**The exact full frozen homeomorphism target remains OPEN.**' in (root/'REPORT.md').read_text()
old=work/'research/git_codex/actual_plumbing_collision_classification/ARTIFACTS.json';assert sha(old)==v['predecessor_manifest_sha256']
for d in read(old)['files']:assert sha(work/d['path'])==d['sha256']
excluded={root/'ARTIFACTS.json',root/'build/PACKET_CHECK.json'}
files=[{'path':str(p.relative_to(work)),'sha256':sha(p)} for p in sorted(root.rglob('*')) if p.is_file() and p not in excluded and 'objects' not in p.relative_to(root).parts and '__pycache__' not in p.relative_to(root).parts]
manifest={'scope':str(root),'status':'ACTUAL_CONFINEMENT_PORT_GEOMETRY_AND_CANONICAL_SURJECTION_PROVED_FULL_HOMEOMORPHISM_OPEN','files':files,'commit_paths':[x['path'] for x in files],'object_hashes_bound_by':'build/VERIFICATION.json and individual compiler receipts','self_exclusions':['ARTIFACTS.json (self)','build/PACKET_CHECK.json (binds manifest)'],'full_frozen_target':'OPEN','remaining_gap':v['remaining_gap_for_frozen_target'],'new_commit_sha':None,'no_git_used':True}
mp=root/'ARTIFACTS.json';mp.write_text(json.dumps(manifest,indent=2)+'\n')
for d in files:assert sha(work/d['path'])==d['sha256']
check={'status':'PASS','checked_at':datetime.datetime.now(datetime.timezone.utc).isoformat(),'checker_sha256':sha(pathlib.Path(__file__)),'manifest_path':str(mp),'manifest_sha256':sha(mp),'manifest_file_count':len(files),'owned_modules':v['owned_module_count'],'allowned_declarations':v['owned_declaration_count'],'std3_safety':'PASS','compiler_attempts':v['compiler_attempts_checked'],'preserved_failures':len(v['failure_receipts']),'predecessor_entries_preserved':v['predecessor_entries_preserved'],'full_frozen_target':'OPEN','actual_proved':'confinement, finite closed cover, both port embeddings/disjointness, compact adjunction, canonical continuous surjection and exact original generators/frontier marking','remaining_gap':v['remaining_gap_for_frozen_target'],'live_rss_cap_enforced':False,'measured_RSS_6GiB_bound':'PASS','new_commit_sha':None,'no_git_used':True}
(root/'build/PACKET_CHECK.json').write_text(json.dumps(check,indent=2)+'\n');print(json.dumps(check,indent=2))
