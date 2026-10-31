#!/usr/bin/env python3
import datetime,hashlib,json,pathlib,re,subprocess
root=pathlib.Path(__file__).resolve().parent.parent
sha=lambda p:hashlib.sha256(p.read_bytes()).hexdigest()
cfg=root/'environment/environment.json';env=json.loads(cfg.read_text())
mods=['SameGProtectedFieldTarget','SameGProtectedFieldSeed','SameGProtectedFieldRegular','SameGProtectedFieldCore','SameGProtectedFieldMain','AuditSameGProtectedField'];accepted=[]
for m in mods:
 src=root/'source'/(m+'.lean');obj=root/'objects'/(m+'.olean');matches=[]
 for p in (root/'build').glob(m+'-*.json'):
  j=json.loads(p.read_text())
  if j['exit_code']==0 and j['source_sha256']==sha(src)==j['source_sha256_after'] and obj.exists() and j.get('olean_sha256')==sha(obj):matches.append((p,j))
 if not matches:raise SystemExit('No current successful source/object receipt '+m)
 p,j=max(matches,key=lambda v:v[0].name)
 first=next((pathlib.Path(d)/(m+'.olean') for d in env['LEAN_PATH'].split(':') if (pathlib.Path(d)/(m+'.olean')).exists()),None)
 checks={'snapshot':sha(pathlib.Path(j['source_snapshot']))==sha(src),'log':sha(pathlib.Path(j['log_path']))==j['log_sha256'],'env':sha(cfg)==j['environment_sha256']==j['environment_sha256_after'],'wrapper':sha(root/'environment/build.py')==j['wrapper_sha256'],'zero_warning':'warning:' not in pathlib.Path(j['log_path']).read_text(),'no_guard_hit':j['watchdog_reason'] is None,'first_object':first==obj}
 if not all(checks.values()):raise SystemExit('Binding failed '+m+str(checks))
 accepted.append({'module':m,'source':str(src),'source_sha256':sha(src),'receipt':str(p),'receipt_sha256':sha(p),'source_snapshot':j['source_snapshot'],'log':j['log_path'],'log_sha256':j['log_sha256'],'object':str(obj),'object_sha256':sha(obj),'checks':checks,'exit_code':0,'warning_count':0,'started_at':j['started_at'],'finished_at':j['finished_at']})
freeze='f46661a9521121cdf1a39348fcf37c76e0297b08';target=root/'source/SameGProtectedFieldTarget.lean';repo=root.parents[2]
golden=subprocess.check_output(['git','-C',str(repo),'show',freeze+':'+str(target.relative_to(repo))])
if hashlib.sha256(golden).hexdigest()!=sha(target):raise SystemExit('Frozen raw source changed')
log=pathlib.Path(accepted[-1]['log']).read_text();cnt=re.search(r'ALL (\d+) private (\d+) generated (\d+) CLOSURE (\d+) SUPPLIERS (\d+) EXACT_TARGETS (\d+) STD3',log)
if not cnt:raise SystemExit('Missing gate summary')
pins=[]
for m in ['NormalGermFootTarget','NormalGermFootCore','NormalGermFootMain','ProtectedBoundarySeedTarget','ProtectedBoundarySeedCutoff','ProtectedBoundarySeedExtension','ProtectedBoundarySeedMain','ProtectedNormalFieldTarget','ProtectedNormalFieldCore','ProtectedNormalFieldMain','RelativeNormalTarget','RelativeNormalSard','RelativeNormalFinite','RelativeNormalMain','ActualVariableEulerTarget','ActualVariableEulerTranslation','ActualVariableEulerOperators','ActualVariableEulerSplit','ActualVariableEulerSum','ActualVariableEulerMain','BoundaryIntegerDegreeCore','BoundaryIntegerDegreeMain','GammaLoopScaling','GammaComplementTarget','GammaComplementCore','GammaComplementMain']:
 obj=next((pathlib.Path(d)/(m+'.olean') for d in env['LEAN_PATH'].split(':') if (pathlib.Path(d)/(m+'.olean')).exists()),None)
 if not obj:raise SystemExit('Unresolved actual provider '+m)
 src=obj.parent.parent/'source'/(m+'.lean')
 receipts=[]
 for rp in (obj.parent.parent/'build').glob(m+'-*.json'):
  d=json.loads(rp.read_text())
  if d['exit_code']==0 and d['source_sha256']==sha(src) and d.get('olean_sha256')==sha(obj):receipts.append((rp,d))
 if not receipts:raise SystemExit('No real current provider receipt '+m)
 rp,d=max(receipts,key=lambda x:x[0].name)
 assert sha(src)==d['source_sha256_after']==sha(pathlib.Path(d['source_snapshot']))==d['source_snapshot_sha256']
 assert sha(pathlib.Path(d['log_path']))==d['log_sha256']
 assert sha(obj)==sha(pathlib.Path(d['olean_path']))
 pins.append({'module':m,'first_object':str(obj),'object_sha256':sha(obj),'source':str(src),'source_sha256':sha(src),'receipt':str(rp),'receipt_sha256':sha(rp),'source_snapshot':d['source_snapshot'],'log':d['log_path'],'log_sha256':d['log_sha256'],'dependency_boundary_only':True})
git_pins=json.loads((root/'environment/provider_git_pins.json').read_text())
for pin in pins:
 src=pathlib.Path(pin['source']);scope=src.parent.parent.name
 if scope in git_pins:
  commit=git_pins[scope]
  golden=subprocess.check_output(['git','-C',str(repo),'show',commit+':'+str(src.relative_to(repo))])
  assert hashlib.sha256(golden).hexdigest()==pin['source_sha256'],('provider Git bytes',scope,pin['module'])
  pin['actual_proof_git_commit']=commit
  pin['git_source_bytes_match']=True
parent=json.loads((root/'environment/parent_environment.json').read_text())
assert env['LEAN_PATH'].split(':')==[str(root/'objects')]+env['explicit_assembly_providers']+parent['LEAN_PATH'].split(':')
assert env['watchdog']==parent['watchdog'] and env['explicit_module_aliases']==parent['explicit_module_aliases']
new_names=[]
for prefix in env['explicit_assembly_providers']:
 for obj in pathlib.Path(prefix).rglob('*.olean'):
  frag=obj.relative_to(prefix)
  assert not any((pathlib.Path(old)/frag).exists() for old in parent['LEAN_PATH'].split(':')),str(frag)
  new_names.append(str(frag))
assert len(new_names)==len(set(new_names))

attempts=[]
for p in sorted((root/'build').glob('*.json')):
 j=json.loads(p.read_text());attempts.append({'receipt':str(p),'source_sha256':j['source_sha256'],'exit_code':j['exit_code'],'watchdog_reason':j['watchdog_reason']})
values=dict(zip(['all_owned','private','generated','actual_closure','actual_suppliers','exact_targets'],map(int,cnt.groups())))
r={'status':'PASS_EXACT_RAW_OWNED_STD3_SAFETY_COMPLETE_ACTUAL_CLOSURE','checked_at':datetime.datetime.now(datetime.timezone.utc).isoformat(),'task':'CX-SAME-G-PROTECTED-NORMAL-FIELD-ASSEMBLY-20261101','raw_freeze_commit':freeze,'frozen_source':{'source':str(target),'sha256':sha(target),'git_bytes_match':True},'accepted':accepted,'selected_provider_pins':pins,'actual_provider_git_pins':git_pins,**values,'standard_axioms':['propext','Classical.choice','Quot.sound'],'all_attempts_retained':attempts,'failed_attempts':sum(a['exit_code']!=0 for a in attempts),'guard_hits':sum(a['watchdog_reason'] is not None for a in attempts),'environment_sha256':sha(cfg),'guard_unchanged':env['watchdog'],'independent_semantic_review':'NOT_PERFORMED_BY_AUTHOR_GATE','full_original_theorem_proved':False,'prescribed_Euler_or_zero_proved':False,'ambient_orientation_factor_declared_positive':False,'modified_cap_or_repair_supplied':False,'original_T_hT_w_fullReady_wrapper_supplied':False,'same_GD_B_original_theta_retained':True,'original_overlap_field_existence_and_regular_finite_zeros_supplied':True,'no_successful_field_seed_mask_regular_finite_boundary_Euler_input':True,'nonshadowing_new_provider_prefix_count':len(env['explicit_assembly_providers']),'nonshadowing_new_provider_module_count':len(new_names),'inherited_RelativeNormal_provider_limitation':'Parent successful ProtectedNormalField environment selected actual RelativeFinite namespace; historical RelativeNormalCoordinates objects not relabeled; full unknown-constant closure is mandatory hard failure'}
(root/'VERIFICATION.json').write_text(json.dumps(r,indent=2)+'\n')
print(json.dumps({'status':r['status'],'zero_warning_modules':len(accepted),**values,'attempts':len(attempts),'failed_attempts':r['failed_attempts'],'guard_hits':r['guard_hits']},indent=2))
