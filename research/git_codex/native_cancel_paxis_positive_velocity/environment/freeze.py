#!/usr/bin/env python3
from pathlib import Path
import datetime,hashlib,json,re
root=Path(__file__).resolve().parents[1]
worktree=root.parents[2]
sha=lambda p:hashlib.sha256(Path(p).read_bytes()).hexdigest()
mods=['NativePAxisPositiveVelocityTarget','NativePAxisPositiveVelocity','AuditPAxisPositiveVelocity']
names=['NativePAxisPositiveVelocityTarget-001','NativePAxisPositiveVelocity-003','AuditPAxisPositiveVelocity-001']
compiles=[]
for mod,name in zip(mods,names):
 p=root/'build'/(name+'.json');r=json.loads(p.read_text());s=root/'source'/(mod+'.lean')
 assert r['exit_code']==0 and not r['timed_out'] and r['error'] is None
 assert r['source_sha256']==r['source_sha256_after']==sha(s)==r['source_snapshot_sha256']
 for k,h in [('source_snapshot','source_snapshot_sha256'),('log_path','log_sha256'),('environment','environment_sha256'),('olean_path','olean_sha256')]:assert sha(r[k])==r[h],(mod,k)
 compiles.append({'module':mod,'receipt':str(p),'source':str(s),'source_sha256':sha(s),'olean':r['olean_path'],'olean_sha256':r['olean_sha256']})
assert compiles[0]['source_sha256']=='3f5e411e4fe40a58b44561d54025e47d8337a25dd68e127cfacb2c97d32dd1d3'
log=(root/'build/AuditPAxisPositiveVelocity-001.log').read_text()
assert 'PAXIS_ALL_OWNED_PRIVATE_GENERATED_STD3_SAFETY_PASS' in log
assert 'PAXIS_EXACT_TARGET_AND_ORIGIN_EXAMPLES_PASS' in log
assert log.count('EXAMPLE_STD3_SAFETY\t')==2
counts=dict((m,int(n)) for m,n in re.findall(r'^MODULE\t(\S+)\t(\d+)$',log,re.M))
count=int(re.search(r'^COUNT\t(\d+)$',log,re.M)[1]);assert count==sum(counts.values())
for n in ['NativePAxisPositiveVelocity-001','NativePAxisPositiveVelocity-002']:
 r=json.loads((root/'build'/(n+'.json')).read_text());assert r['exit_code']!=0
 assert sha(r['source_snapshot'])==r['source_snapshot_sha256'] and sha(r['log_path'])==r['log_sha256']
(root/'exact-types.txt').write_text((root/'build/NativePAxisPositiveVelocityTarget-001.log').read_text()+'\n\n'+log)
files=sorted(p for p in root.rglob('*') if p.is_file() and 'objects' not in p.relative_to(root).parts and '__pycache__' not in p.relative_to(root).parts and p.name!='READY_FOR_ROOT.json')
r={'task':'NATIVE-CANCEL-PAXIS-POSITIVE-VELOCITY','status':'AUTHOR_EXACT_RAW_TARGET_PROVED_ACTUAL435_ALL_OWNED_STD3_SAFETY_PASS','scope':str(root),'target':'Poincare4D.NativeRelativeCriticalSwap.NativePAxisPositiveVelocityTargets.nativePAxisPositiveVelocityTarget','public_producers':['Poincare4D.NativeRelativeCriticalSwap.PAxisPositiveVelocity.'+x for x in ['axis_of_radialDefect_zero','axial_velocity_positive_of_axis','nativePAxisPositiveVelocityTarget_holds']],'full_targets_proved':True,'origin_included':True,'desired_positive_or_zero_Z_or_nonzero_premise':False,'Boundaryless_premise':False,'strong_axis_helper_requires_Good':False,'source_bound_compiles':compiles,'owned_declaration_counts':counts,'owned_declarations_total':count,'exact_target_and_origin_examples':2,'standard_axioms':['propext','Classical.choice','Quot.sound'],'safety':'PASS_ALL_NEW_OWNED_PRIVATE_GENERATED_AND_BOTH_EXACT_EXAMPLES','reference':'Cancellation/Flow/CancelFlow.lean:1697-1774; zero-defect axis:1529-1548','reused_suppliers':['Claude PBallNonzero.pb_axis_vec and pb_pi_of_axis_band','CancelModel.axis_ineq_p and existing scalar/model geometry','DS184 nativeCancellationBuffers','PChartFlowRates actual same-field p velocity9567a6022334d8b8b0d34137e0d7e964025c43c3','NativePChartRadialDefect6faf20e7278b78c169b91989adb19ff28c22a7f7'],'source_files':{str(p.relative_to(worktree)):sha(p) for p in sorted((root/'source').glob('*.lean'))},'files':[str(p.relative_to(worktree)) for p in files]+[str((root/'READY_FOR_ROOT.json').relative_to(worktree))],'file_sha256':{str(p.relative_to(worktree)):sha(p) for p in files},'owned_objects':[{'path':x['olean'],'sha256':x['olean_sha256']} for x in compiles],'failed_attempts_preserved':['NativePAxisPositiveVelocity-001','NativePAxisPositiveVelocity-002'],'finite_exit_or_tube_entry_proved':False,'cancellation_DET_or_product_proved':False,'independent_review':'PENDING','human_expert':'NOT_REVIEWED','no_git_state_ui_new_model_or_old_bank_build':True,'created_at':datetime.datetime.now(datetime.timezone.utc).isoformat()}
(root/'READY_FOR_ROOT.json').write_text(json.dumps(r,ensure_ascii=False,indent=2)+'\n')
print(json.dumps({'status':r['status'],'ready_sha256':sha(root/'READY_FOR_ROOT.json'),'all_owned':count,'source_hashes':r['source_files'],'files':len(r['files'])},ensure_ascii=False))
