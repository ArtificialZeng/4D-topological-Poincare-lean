#!/usr/bin/env python3
import datetime, hashlib, json, pathlib, re, subprocess
root=pathlib.Path(__file__).resolve().parent.parent
sha=lambda p:hashlib.sha256(p.read_bytes()).hexdigest()
modules=['SameGPushNativeJet','SameGPushNativeQuotient','SameGPushNativeCoordinates','SameGPushNativeTarget','SameGPushNativeRooms','SameGPushNativeCalculus','SameGPushNativePlaneCalculus','SameGPushNativeFreeDifferential','SameGPushNativePushDifferential','SameGPushNativeCore','SameGPushNativeSign','SameGPushNativeMain','AuditSameGPushNativeRaw','AuditSameGPushNativeProof']
cfg=root/'environment/environment.json';env=json.loads(cfg.read_text());accepted=[]
for mod in modules:
 source=root/'source'/(mod+'.lean');obj=root/'objects'/(mod+'.olean')
 matches=[]
 for p in (root/'build').glob(mod+'-*.json'):
  j=json.loads(p.read_text())
  if j['exit_code']==0 and j['source_sha256']==sha(source) and j['source_sha256_after']==sha(source) and obj.exists() and j.get('olean_sha256')==sha(obj):matches.append((p,j))
 if not matches:raise SystemExit('No current source-bound successful receipt: '+mod)
 p,j=max(matches,key=lambda pair:pair[0].name)
 checks={'source_snapshot':sha(pathlib.Path(j['source_snapshot']))==sha(source),'log':sha(pathlib.Path(j['log_path']))==j['log_sha256'],'environment':j['environment_sha256']==sha(cfg)==j['environment_sha256_after'],'wrapper':j['wrapper_sha256']==sha(root/'environment/build.py'),'no_warnings':'warning:' not in pathlib.Path(j['log_path']).read_text(),'no_guard_hit':j['watchdog_reason'] is None}
 resolved=next((pathlib.Path(d)/(mod+'.olean') for d in env['LEAN_PATH'].split(':') if (pathlib.Path(d)/(mod+'.olean')).exists()),None)
 checks['first_resolution_exact']=resolved==obj
 if not all(checks.values()):raise SystemExit('Binding failure '+mod+': '+str(checks))
 accepted.append({'module':mod,'source':str(source),'source_sha256':sha(source),'receipt':str(p),'receipt_sha256':sha(p),'source_snapshot':j['source_snapshot'],'log':j['log_path'],'log_sha256':j['log_sha256'],'object':str(obj),'object_sha256':sha(obj),'checks':checks,'exit_code':0,'warning_count':0,'started_at':j['started_at'],'finished_at':j['finished_at']})
repo=root.parents[2];frozen='d44a077401d3ceaafc5d24558938bb2d7c565121';frozen_sources=[]
for mod in modules[:4]:
 source=root/'source'/(mod+'.lean');rel=source.relative_to(repo)
 golden=subprocess.check_output(['git','-C',str(repo),'show',frozen+':'+str(rel)])
 ok=hashlib.sha256(golden).hexdigest()==sha(source)
 if not ok:raise SystemExit('Frozen raw changed: '+str(source))
 frozen_sources.append({'source':str(source),'git_commit':frozen,'sha256':sha(source),'frozen_bytes_match':ok})
providers=[]
for mod in ['GlobalPlumbingTarget','NormalTransition','TriangularIsotopyTarget','PlumbingNormalQuotients','ActualJetSigns','ActualDeterminant']:
 obj=next((pathlib.Path(d)/(mod+'.olean') for d in env['LEAN_PATH'].split(':') if (pathlib.Path(d)/(mod+'.olean')).exists()),None)
 if obj is None:raise SystemExit('Unresolved provider '+mod)
 src=obj.parent.parent/'source'/(mod+'.lean')
 providers.append({'module':mod,'first_object':str(obj),'object_sha256':sha(obj),'source':str(src) if src.exists() else None,'source_sha256':sha(src) if src.exists() else None})
rawlog=pathlib.Path(accepted[-2]['log']).read_text();prooflog=pathlib.Path(accepted[-1]['log']).read_text()
def counts(log):
 m=re.search(r'ALL (\d+) private (\d+) generated (\d+) STD3',log)
 if not m:raise SystemExit('No owned coverage summary')
 return dict(zip(['all','private','generated'],map(int,m.groups())))
a=counts(rawlog);b=counts(prooflog)
cl=re.search(r'CLOSURE (\d+) SUPPLIERS (\d+) EXACT_TARGETS (\d+)',prooflog)
if not cl:raise SystemExit('No actual closure/supplier summary')
attempts=[]
for p in sorted((root/'build').glob('*.json')):
 j=json.loads(p.read_text());attempts.append({'receipt':str(p),'module':j['module'],'exit_code':j['exit_code'],'source_sha256':j['source_sha256'],'watchdog_reason':j['watchdog_reason']})
result={'status':'PASS_EXACT_TWO_RAW_DISJOINT_OWNED_STD3_SAFETY_ACTUAL_CLOSURE','checked_at':datetime.datetime.now(datetime.timezone.utc).isoformat(),'task':'CX-SAME-G-PUSH-OFF-NATIVE-SIGN-20261101','raw_freeze_commit':frozen,'frozen_raw_sources':frozen_sources,'standard_axioms':['propext','Classical.choice','Quot.sound'],'accepted':accepted,'selected_provider_pins':providers,'owned_raw':a,'owned_proof':b,'owned_total':{k:a[k]+b[k] for k in a},'actual_closure':int(cl[1]),'required_actual_suppliers':int(cl[2]),'exact_supplied_targets':int(cl[3]),'all_attempts_retained':attempts,'failed_attempts':sum(x['exit_code']!=0 for x in attempts),'guard_hits':sum(x['watchdog_reason'] is not None for x in attempts),'environment_sha256':sha(cfg),'guard_unchanged':env['watchdog'],'independent_mathematical_review':'NOT_PERFORMED_BY_AUTHOR_GATE','full_original_theorem_proved':False,'prescribed_Gamma_relative_Euler_or_zero_proved':False,'ambient_free_frame_orientation_positive_claimed':False}
(root/'VERIFICATION.json').write_text(json.dumps(result,indent=2)+'\n')
print(json.dumps({'status':result['status'],'zero_warning_modules':len(accepted),'owned_total':result['owned_total'],'closure':result['actual_closure'],'suppliers':result['required_actual_suppliers'],'exact_targets':result['exact_supplied_targets'],'attempts':len(attempts),'failed':result['failed_attempts'],'guard_hits':result['guard_hits']},indent=2))
