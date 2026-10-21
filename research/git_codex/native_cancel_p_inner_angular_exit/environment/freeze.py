#!/usr/bin/env python3
from pathlib import Path
import datetime,hashlib,json,re
root=Path(__file__).resolve().parents[1];worktree=root.parents[2]
sha=lambda p:hashlib.sha256(Path(p).read_bytes()).hexdigest()
mods=['NativePInnerAngularExitTarget','NativePInnerAngularExit','NativePInnerAngularExitFinal','AuditPInnerAngularExit']
names=['NativePInnerAngularExitTarget-002','NativePInnerAngularExit-005','NativePInnerAngularExitFinal-001','AuditPInnerAngularExit-001']
envs={sha(root/'environment'/n):str(root/'environment'/n) for n in ['environment-pre-overlay.json','environment-core.json','environment.json']}
compiles=[]
for mod,name in zip(mods,names):
 p=root/'build'/(name+'.json');r=json.loads(p.read_text());s=root/'source'/(mod+'.lean')
 assert r['exit_code']==0 and not r['timed_out'] and r['error'] is None
 assert r['source_sha256']==r['source_sha256_after']==sha(s)==r['source_snapshot_sha256']
 for k,h in [('source_snapshot','source_snapshot_sha256'),('log_path','log_sha256'),('olean_path','olean_sha256')]:assert sha(r[k])==r[h],(mod,k)
 assert r['environment_sha256'] in envs,(mod,'missing exact environment snapshot')
 compiles.append({'module':mod,'receipt':str(p),'source':str(s),'source_sha256':sha(s),'olean':r['olean_path'],'olean_sha256':r['olean_sha256'],'exact_environment_snapshot':envs[r['environment_sha256']]})
assert compiles[0]['source_sha256']=='214ec4ccd39ca84c83bb5d115deb6b4b51161ae2430df5da1f21771de52c1655'
log=(root/'build/AuditPInnerAngularExit-001.log').read_text()
assert 'PINNER_ALL_OWNED_PRIVATE_GENERATED_STD3_SAFETY_PASS' in log
assert 'PINNER_EXACT_RAW_TARGET_AND_SAME_RADIUS_ORIGIN_PASS' in log
assert log.count('EXAMPLE_STD3_SAFETY\t')==2
counts={m:int(n) for m,n in re.findall(r'^MODULE\t(\S+)\t(\d+)$',log,re.M)}
count=int(re.search(r'^COUNT\t(\d+)$',log,re.M)[1]);assert count==sum(counts.values())
failed=['NativePInnerAngularExitTarget-001','NativePInnerAngularExit-001','NativePInnerAngularExit-002','NativePInnerAngularExit-003']
for n in failed:
 r=json.loads((root/'build'/(n+'.json')).read_text());assert r['exit_code']!=0
 assert sha(r['source_snapshot'])==r['source_snapshot_sha256'] and sha(r['log_path'])==r['log_sha256']
 assert r['environment_sha256'] in envs
(root/'exact-types.txt').write_text((root/'build/NativePInnerAngularExitTarget-002.log').read_text()+'\n\n'+log)
files=sorted(p for p in root.rglob('*') if p.is_file() and 'objects' not in p.relative_to(root).parts and '__pycache__' not in p.relative_to(root).parts and p.name!='READY_FOR_ROOT.json')
r={'task':'NATIVE-CANCEL-P-INNER-ANGULAR-EXIT','status':'AUTHOR_EXACT_RAW_AND_STRONGER_SAME_RADIUS_TARGETS_PROVED_ACTUAL435_ALL_OWNED_STD3_SAFETY_PASS','scope':str(root),'original_frozen_target_unchanged':True,'target':'Poincare4D.NativeRelativeCriticalSwap.NativePInnerAngularExitTargets.nativePInnerAngularExitTarget','public_producers':['Poincare4D.NativeRelativeCriticalSwap.PInnerAngularExit.'+n for n in ['nativePInnerAngularExitTarget_holds','nativePInnerAngularExitWithControlsTarget_holds','nativePInnerAngularExit_with_controls_of_radialSign','nativePInnerAngularExit_of_radialSign','isCompact_region','continuousOn_inverse','inverse_mem','region_subset_pBall']],'full_targets_proved':True,'raw_final_target_H_premise':False,'explicit_H_in_conditional_core':True,'actual_Claude_supplier_discharges_H':True,'same_rhoS_controls_preserved':['rhoA<=rhoS<rhoB','cut>=9/10 on N<=rhoS','literal angular-region reversal weight<=1/10','finite exit from same A(rhoS)'],'actual_original_W_C_K_G_and_field_preserved':True,'arbitrary_genuine_same_field_Flow_and_integral_curves_input':True,'Phi_internally_constructed_here':False,'origin_included':True,'extra_desired_sign_compactness_inverse_or_exit_certificate':False,'Boundaryless_premise':False,'source_bound_compiles':compiles,'owned_declaration_counts':counts,'owned_declarations_total':count,'exact_raw_target_and_same_radius_origin_examples':2,'standard_axioms':['propext','Classical.choice','Quot.sound'],'safety':'PASS_ALL_NEW_OWNED_PRIVATE_GENERATED_AND_BOTH_EXACT_EXAMPLES','reference':'Cancellation/Flow/CancelFlow.lean:1423-1460,1776-1815','upstream_fixed_commits':{'Claude_radial_sign':'a1b98ab5ff267d179dedefb1e4a4a275f43b9e14','positive_axis_velocity':'05de8f0fdd418f76785e553236a7364efaf73e07','actual_same_S_flow':'7cac8638a4b79b50126fbe156a8dc82a5ea84bba','FlowCompactLyapunov_existing_middle_package':'e88fae4b889ade57dfd75f47c0af24c7f509b9a2'},'source_files':{str(p.relative_to(worktree)):sha(p) for p in sorted((root/'source').glob('*.lean'))},'files':[str(p.relative_to(worktree)) for p in files]+[str((root/'READY_FOR_ROOT.json').relative_to(worktree))],'file_sha256':{str(p.relative_to(worktree)):sha(p) for p in files},'owned_objects':[{'path':x['olean'],'sha256':x['olean_sha256']} for x in compiles],'failed_attempts_preserved':failed,'earlier_successful_core_preserved':'NativePInnerAngularExit-004','pClosedBall_to_middleTube_or_whole_pball_escape_proved':False,'cancellation_DET_or_product_proved':False,'independent_review':'PENDING','human_expert':'NOT_REVIEWED','no_git_state_UI_extra_model_or_old_bank_build':True,'created_at':datetime.datetime.now(datetime.timezone.utc).isoformat()}
(root/'READY_FOR_ROOT.json').write_text(json.dumps(r,ensure_ascii=False,indent=2)+'\n')
print(json.dumps({'status':r['status'],'ready_sha256':sha(root/'READY_FOR_ROOT.json'),'all_owned':count,'source_hashes':r['source_files'],'files':len(r['files'])},ensure_ascii=False))
