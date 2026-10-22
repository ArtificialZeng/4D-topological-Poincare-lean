#!/usr/bin/env python3
import datetime, hashlib, json, pathlib, re, subprocess
r=pathlib.Path(__file__).resolve().parent
sha=lambda p: hashlib.sha256(pathlib.Path(p).read_bytes()).hexdigest()
mods=['NativeStartTarget','NativeStartCore','NativeStartMain','NativeStartRaw','AuditNativeStart']
current=[]
for m in mods:
 src=r/'source'/f'{m}.lean'; matches=[]
 for p in sorted((r/'build').glob(f'{m}-*.json')):
  j=json.loads(p.read_text())
  if j['exit_code']==0 and j['source_sha256']==sha(src): matches.append((p,j))
 assert matches, f'No successful current receipt: {m}'
 p,j=matches[-1]
 assert j['source_sha256_after']==j['source_snapshot_sha256']==sha(j['source_snapshot'])==sha(src)
 assert j['environment_sha256']==j['environment_sha256_after']==sha(j['environment_snapshot'])==sha(r/'environment/environment.json')
 assert j['wrapper_sha256']==sha(r/'environment/build.py')
 assert j['log_sha256']==sha(j['log_path'])
 assert j['olean_sha256']==sha(j['olean_path'])
 assert not j['watchdog_reason'] and not j['timed_out'] and not j['error']
 log=pathlib.Path(j['log_path']).read_text()
 assert not re.search(r'\b(?:error|warning):',log)
 assert not re.search(r'\b(?:sorry|admit|sorryAx)\b',src.read_text())
 current.append({'module':m,'source_sha256':sha(src),'object_sha256':sha(j['olean_path']),'receipt':str(p.relative_to(r)),'receipt_sha256':sha(p)})
audit=(r/'build'/'AuditNativeStart-001.log').read_text()
counts=dict((m,int(n)) for m,n in re.findall(r'^MODULE\t(\S+)\t(\d+)$',audit,re.M))
total=int(re.search(r'^ALL\t(\d+)$',audit,re.M)[1])
assert sum(counts.values())==total and set(counts)==set(mods)
assert 'ACTUAL_NATIVE_START_EXACT_TARGET_STD3_SAFETY_PASS' in audit
freeze=json.loads((r/'TARGET_FREEZE.json').read_text()); assert freeze['sha256']==sha(r/'source/NativeStartTarget.lean')
mainroot=pathlib.Path('/Users/zeng/.codex/.chatgpt-projects/g-p-6ad1415d97d4819196422fe58fd19182')
cd=r.parents[2]
provenance=[]
for rel in ['research/manifold_arc_realization/ManifoldOrdinaryEndpoint','research/manifold_arc_realization/ManifoldDiskPosition','research/ordinary_endpoint_source/OrdinaryEndpointSource','research/core_normal_immersion_atlas/DifferentialNormalComplement']:
 src=mainroot/(rel+'.lean'); obj=mainroot/(rel+'.olean')
 assert sha(src)==sha(cd/(rel+'.lean'))
 provenance.append({'source':str(src),'source_sha256':sha(src),'object':str(obj),'object_sha256':sha(obj),'cd_source_same_bytes':True,'usage':'existing dependency object, no rebuild claimed'})
failures=[]
for p in sorted((r/'build').glob('*.json')):
 j=json.loads(p.read_text())
 if j.get('exit_code')!=0: failures.append({'receipt':str(p.relative_to(r)),'exit_code':j.get('exit_code'),'snapshot_sha256':j.get('source_snapshot_sha256')})
j={'schema':'freedman4d/actual-native-start-data/v1','status':'AUTHOR_VERIFIED','recorded_at':datetime.datetime.now(datetime.timezone.utc).isoformat(),'lean_version':subprocess.check_output([json.loads((r/'environment/environment.json').read_text())['lean'],'--version'],text=True).strip(),'current_modules':current,'owned_declaration_counts':counts,'owned_declarations_total':total,'target_unchanged':True,'std3_and_safety':True,'zero_warnings_final_builds':True,'old_consumer_provenance':provenance,'upstream_mixed_assembly_commit':'843bb868336bdd108da35d9d1eb4fa8a6de5f597','failed_attempts_retained':failures,'limits':['Author verification; independent review pending','No fresh rebuild of old dependency objects','Actual disk value and derivative range correspondence are explicit inputs to the pointwise consumer','Raw theorem discharges originalInteriorSheetPosition using actual_original_relative_mixed_position','ExitData, actual finite clearing and full Freedman theorem are not claimed']}
(r/'VERIFICATION.json').write_text(json.dumps(j,indent=2)+'\n')
print('PASS',total,'owned declarations; current sources, receipts, std3/safety, frozen target, old consumer provenance')
