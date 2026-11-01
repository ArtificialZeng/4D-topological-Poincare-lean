#!/usr/bin/env python3
import datetime,hashlib,json,pathlib,re,subprocess
root=pathlib.Path(__file__).resolve().parent.parent
sha=lambda p:hashlib.sha256(p.read_bytes()).hexdigest()
cfg=root/'environment/environment.json';e=json.loads(cfg.read_text());repo=root.parents[2]
mods=['UnitRelativeIntegerTarget','UnitRelativeFrontier','UnitRelativeDenominator','UnitRelativeWinding','UnitRelativeFamilyCore','UnitRelativeIntegerMain','UnitRelativeIntegerConsumer','AuditUnitRelativeInteger'];out=[]
parent=root/'environment/parent_environment.json';pe=json.loads(parent.read_text())
base=[str(root/'objects'),str(root/'source')]+e['new_actual_index_ratio_prefixes']+pe['LEAN_PATH'].split(':')
assert e['LEAN_PATH'].split(':')==base
assert e['watchdog']==pe['watchdog'] and e['explicit_module_aliases']==pe['explicit_module_aliases']
allowed_environments={sha(cfg)}

for m in mods:
 src=root/'source'/(m+'.lean');obj=root/'objects'/(m+'.olean');rs=[]
 for p in (root/'build').glob(m+'-*.json'):
  j=json.loads(p.read_text())
  if j['exit_code']==0 and j['source_sha256']==sha(src)==j['source_sha256_after'] and j.get('olean_sha256')==sha(obj):rs.append((p,j))
 assert rs,m
 p,j=max(rs,key=lambda t:t[0].name)
 first=next(pathlib.Path(d)/(m+'.olean') for d in e['LEAN_PATH'].split(':') if (pathlib.Path(d)/(m+'.olean')).exists())
 checks={'snapshot':sha(pathlib.Path(j['source_snapshot']))==sha(src)==j['source_snapshot_sha256'],'log':sha(pathlib.Path(j['log_path']))==j['log_sha256'],'zero_warning':'warning:' not in pathlib.Path(j['log_path']).read_text(),'environment':j['environment_sha256'] in allowed_environments and j['environment_sha256']==j['environment_sha256_after']==sha(pathlib.Path(j['environment_snapshot'])),'wrapper':sha(root/'environment/build.py')==j['wrapper_sha256'],'first_object':first==obj,'guard':j['raw_exit_code']==0 and j['watchdog_reason'] is None and j['peak_rss_bytes']<=e['watchdog']['rss_limit_bytes']}
 assert all(checks.values()),(m,checks)
 out.append({'module':m,'source':str(src),'source_sha256':sha(src),'receipt':str(p),'receipt_sha256':sha(p),'object':str(obj),'object_sha256':sha(obj),'log':j['log_path'],'log_sha256':j['log_sha256'],'checks':checks,'elapsed_seconds':(datetime.datetime.fromisoformat(j['finished_at'])-datetime.datetime.fromisoformat(j['started_at'])).total_seconds(),'peak_rss_bytes':j['peak_rss_bytes']})
frozen=[]
for m,commit in [('UnitRelativeIntegerTarget','63cb5b8152f8aeb18e1f47f1ed62dd8a9ed9a4a5')]:
 p=root/'source'/(m+'.lean');b=subprocess.check_output(['git','-C',str(repo),'show',commit+':'+p.relative_to(repo).as_posix()]);assert hashlib.sha256(b).hexdigest()==sha(p)
 frozen.append({'module':m,'freeze':commit,'source_sha256':sha(p),'git_bytes_match':True})
providers=[]
for m in ['UnitRectangleIndexMain', 'UnitRectangleIndexFamilyCore', 'UnitRectangleTransitionCore', 'UnitRectangleRatioTarget', 'UnitRatioOldGeometry', 'UnitRatioOldReading', 'UnitRatioOldBottom', 'UnitRatioSides', 'UnitRatioFrontier', 'UnitRectangleRatioCore', 'UnitRectangleRatioMain', 'UnitRatioExcisionTarget', 'UnitRatioRotation', 'UnitRectangleArgument', 'UnitRatioScalarCore', 'UnitRatioChosenCore', 'UnitRatioExcisionMain', 'UnitCircleRatioMain', 'UnitCircleAngularMain', 'UnitCommonOrientationMain', 'UnitCommonFamilyCore', 'UnitCommonOrientationCore', 'UnitLeftAnchorCore', 'UnitCapRectangleMain', 'UnitCapBottomMain', 'UnitNormalMatchingMain', 'UnitUniformMain', 'LoopRatioCore', 'IntegerFramingTarget', 'PuncturedWinding']:
 obj=next(pathlib.Path(d)/(m+'.olean') for d in e['LEAN_PATH'].split(':') if (pathlib.Path(d)/(m+'.olean')).exists());p=obj.parent.parent
 src=p/'source'/(m+'.lean')
 if not src.exists():src=p/(m+'.lean')
 assert src.exists(),m
 provider_repo=pathlib.Path(subprocess.check_output(['git','-C',str(src.parent),'rev-parse','--show-toplevel'],text=True).strip())
 rel=src.relative_to(provider_repo).as_posix()
 commit=subprocess.check_output(['git','-C',str(provider_repo),'log','-1','--format=%H','--',rel],text=True).strip()
 assert commit,m
 raw=subprocess.check_output(['git','-C',str(provider_repo),'show',commit+':'+rel]);assert hashlib.sha256(raw).hexdigest()==sha(src),(m,'uncommitted provider')
 matches=[]
 for f in (p/'build').glob(m+'-*.json'):
  j=json.loads(f.read_text())
  if j['exit_code']==0 and j['source_sha256']==sha(src)==j['source_sha256_after'] and j.get('olean_sha256')==sha(obj):matches.append((f,j))
 assert matches,m
 f,j=max(matches,key=lambda t:t[0].name)
 assert sha(pathlib.Path(j['source_snapshot']))==sha(src)==j['source_snapshot_sha256'] and sha(pathlib.Path(j['log_path']))==j['log_sha256'] and not j.get('watchdog_reason')
 assert sha(pathlib.Path(j['environment_snapshot']))==j['environment_sha256']==j['environment_sha256_after']
 wrapper=p/'environment/build.py'
 if not wrapper.exists():
  assert m=='LoopRatioCore' and p.name=='DS-213-loop-ratio-winding'
  wrapper=p/'build.py'
 assert sha(wrapper)==j['wrapper_sha256']
 providers.append({'module':m,'source':str(src),'source_sha256':sha(src),'first_object':str(obj),'object_sha256':sha(obj),'receipt':str(f),'receipt_sha256':sha(f),'git_commit':commit,'source_git_bytes_match':True,'wrapper':str(wrapper),'wrapper_sha256':sha(wrapper),'historical_warning_count':pathlib.Path(j['log_path']).read_text().count('warning:'),'fresh_provider_compile_claimed':False})

log=pathlib.Path(out[-1]['log']).read_text();mt=re.search(r'ALL (\d+) private (\d+) generated (\d+) CLOSURE (\d+).*STD3',log);assert mt
v=dict(zip(['owned','private','generated','closure'],map(int,mt.groups())));v.update(suppliers=len(re.findall(r'^USES ',log,re.M)),exact_targets=len(re.findall(r'^SUPPLIED ',log,re.M)),literal_consumers=len(re.findall(r'^LITERAL ',log,re.M)))
attempts=[]
for p in sorted((root/'build').glob('*.json')):
 j=json.loads(p.read_text());assert sha(pathlib.Path(j['log_path']))==j['log_sha256'] and sha(pathlib.Path(j['source_snapshot']))==j['source_sha256'];attempts.append({'receipt':str(p),'exit_code':j['exit_code'],'watchdog_reason':j['watchdog_reason'],'source_sha256':j['source_sha256']})
r={'status':'PASS_ACTUAL_SAME_UNIT_GLOBAL_INTEGER_CHANGE_AND_CHART_PRESCRIBED_SECTION_REPAIR','at':datetime.datetime.now(datetime.timezone.utc).isoformat(),'task':'CX-UNIT-CAP-RELATIVE-INTEGER-CHANGE-20261101',**v,'accepted':out,'frozen':frozen,'selected_providers':providers,'attempts':attempts,'failed_attempts':sum(x['exit_code']!=0 for x in attempts),'guard_hits':sum(x['watchdog_reason'] is not None for x in attempts),'environment_sha256':sha(cfg),'only_explicit_nonshadow_actual_ratio_prefix_added':True,'all_receipt_source_configs_bound_to_current_exact_environment':True,'aliases_and_guards_unchanged':True,'standard_axioms':['propext','Classical.choice','Quot.sound'],'independent_review':'PENDING_APPROPRIATE_ASSEMBLY_MILESTONE','actual_global_relative_integer_change_proved':True,'chart_prescribed_first_section_integer_zero_and_nonzero_extension_proved':True,'independent_Whitney_identification_proved':False,'full_geometric_cap_ledger_repair_proved':False,'original_theorem_complete':False,'legacy_limits':'Inherited compatibility objects/aliases unchanged; no fresh all-library rebuild asserted'}
(root/'VERIFICATION.json').write_text(json.dumps(r,indent=2)+'\n');print(json.dumps({k:r[k] for k in ['status','owned','private','generated','closure','suppliers','exact_targets','failed_attempts','guard_hits']},indent=2))
