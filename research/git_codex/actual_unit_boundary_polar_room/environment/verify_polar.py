#!/usr/bin/env python3
import datetime,hashlib,json,pathlib,re,subprocess
root=pathlib.Path(__file__).resolve().parent.parent
sha=lambda p:hashlib.sha256(p.read_bytes()).hexdigest()
cfg=root/'environment/environment.json';env=json.loads(cfg.read_text())
mods=['UnitBoundaryPolarTarget','PolarLinear','PolarJetCore','PolarLocalIFT','PolarRoomCore','UnitBoundaryPolarMain','AuditUnitBoundaryPolar'];accepted=[]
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
freeze='8c075501ae1aacae160552fdb838f027c769b280';target=root/'source/UnitBoundaryPolarTarget.lean';repo=root.parents[2]
golden=subprocess.check_output(['git','-C',str(repo),'show',freeze+':'+str(target.relative_to(repo))])
if hashlib.sha256(golden).hexdigest()!=sha(target):raise SystemExit('Frozen raw source changed')
log=pathlib.Path(accepted[-1]['log']).read_text();cnt=re.search(r'ALL (\d+) private (\d+) generated (\d+) CLOSURE (\d+) SUPPLIERS (\d+) EXACT_TARGETS (\d+) STD3',log)
if not cnt:raise SystemExit('Missing gate summary')
pins=[]
for m in ['NativeTwistRoomTarget','BoundaryTwistStripTarget','ManifoldRelativeTarget']:
 obj=next((pathlib.Path(d)/(m+'.olean') for d in env['LEAN_PATH'].split(':') if (pathlib.Path(d)/(m+'.olean')).exists()),None)
 if not obj:raise SystemExit('Unresolved actual provider '+m)
 src=obj.parent.parent/'source'/(m+'.lean')
 pins.append({'module':m,'first_object':str(obj),'object_sha256':sha(obj),'source':str(src) if src.exists() else None,'source_sha256':sha(src) if src.exists() else None})
attempts=[]
for p in sorted((root/'build').glob('*.json')):
 j=json.loads(p.read_text());attempts.append({'receipt':str(p),'source_sha256':j['source_sha256'],'exit_code':j['exit_code'],'watchdog_reason':j['watchdog_reason']})
values=dict(zip(['all_owned','private','generated','actual_closure','actual_suppliers','exact_targets'],map(int,cnt.groups())))
r={'status':'PASS_EXACT_TWO_RAW_OWNED_STD3_SAFETY_ACTUAL_CLOSURE','checked_at':datetime.datetime.now(datetime.timezone.utc).isoformat(),'task':'CX-UNIT-BOUNDARY-POLAR-ROOM-20261101','raw_freeze_commit':freeze,'frozen_source':{'source':str(target),'sha256':sha(target),'git_bytes_match':True},'accepted':accepted,'selected_provider_pins':pins,**values,'standard_axioms':['propext','Classical.choice','Quot.sound'],'all_attempts_retained':attempts,'failed_attempts':sum(a['exit_code']!=0 for a in attempts),'guard_hits':sum(a['watchdog_reason'] is not None for a in attempts),'environment_sha256':sha(cfg),'guard_unchanged':env['watchdog'],'independent_semantic_review':'NOT_PERFORMED_BY_AUTHOR_GATE','full_original_theorem_proved':False,'prescribed_Euler_or_zero_proved':False,'ambient_orientation_factor_declared_positive':False,'modified_cap_or_repair_supplied':False,'old_full_annulus_inherited_after_future_patch':False}
(root/'VERIFICATION.json').write_text(json.dumps(r,indent=2)+'\n')
print(json.dumps({'status':r['status'],'zero_warning_modules':len(accepted),**values,'attempts':len(attempts),'failed_attempts':r['failed_attempts'],'guard_hits':r['guard_hits']},indent=2))
