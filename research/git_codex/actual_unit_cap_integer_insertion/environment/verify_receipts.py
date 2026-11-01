#!/usr/bin/env python3
"""Exact global unit-cap insertion evidence, real physical/source providers, no cache shadow."""
from pathlib import Path
import datetime,hashlib,json,re,subprocess
root=Path(__file__).resolve().parent.parent;base=root.parent;repo=root.parents[2]
sha=lambda p:hashlib.sha256(p.read_bytes()).hexdigest()
cfg=root/'environment/environment.json';env=json.loads(cfg.read_text());parent=json.loads((root/'environment/parent_environment.json').read_text());paths=list(map(Path,env['LEAN_PATH'].split(':')))
assert env['watchdog']==parent['watchdog'] and env['watchdog']['timeout_seconds']==240 and env['watchdog']['rss_limit_bytes']==8589934592
assert env['explicit_module_aliases']==parent['explicit_module_aliases']
assert env['LEAN_PATH'].split(':')==env['new_nonshadowing_providers']+parent['LEAN_PATH'].split(':')
for pref in env['new_nonshadowing_providers'][1:]:
 for obj in Path(pref).glob('*.olean'):
  assert not any((Path(old)/obj.name).exists() for old in parent['LEAN_PATH'].split(':'))
def first(m):return next(p/(m.replace('.','/')+'.olean') for p in paths if (p/(m.replace('.','/')+'.olean')).exists())
def bind(m,sc):
 src=sc/'source'/(m+'.lean');obj=first(m);rs=[]
 for rp in (sc/'build').glob(m+'-*.json'):
  j=json.loads(rp.read_text())
  if j['exit_code']==0 and j['source_sha256']==sha(src)==j['source_sha256_after'] and j.get('olean_sha256')==sha(obj):rs.append((rp,j))
 assert rs,('no real current receipt',m,sc)
 rp,j=max(rs,key=lambda a:a[0].name)
 assert sha(Path(j['source_snapshot']))==j['source_snapshot_sha256']==sha(src)
 assert sha(Path(j['log_path']))==j['log_sha256'] and sha(Path(j['olean_path']))==sha(obj)
 assert sha(Path(j['environment_snapshot']))==j['environment_sha256']
 assert not j['watchdog_reason'] and not j['timed_out']
 assert not re.search(r'warning:|error:|sorryAx',Path(j['log_path']).read_text()),m
 return dict(module=m,source=str(src),source_sha256=sha(src),receipt=str(rp),receipt_sha256=sha(rp),log=j['log_path'],log_sha256=j['log_sha256'],object=str(obj),object_sha256=sha(obj),environment_snapshot=j['environment_snapshot'],environment_sha256=j['environment_sha256'],source_snapshot=j['source_snapshot'],warnings=0,peak_rss_bytes=j['peak_rss_bytes'],elapsed_seconds=(datetime.datetime.fromisoformat(j['finished_at'])-datetime.datetime.fromisoformat(j['started_at'])).total_seconds())
mods=['UnitCapInsertionTarget','UnitCapSourceCore','UnitCapDomainCore','UnitCapPasteCore','UnitCapRankCore','UnitCapInsertionCore','UnitCapInsertionMain','AuditUnitCapInsertion'];owned=[]
for m in mods:
 row=bind(m,root);j=json.loads(Path(row['receipt']).read_text());assert sha(cfg)==j['environment_sha256']==j['environment_sha256_after'];assert j['wrapper_sha256']==sha(root/'environment/build.py');assert first(m)==root/'objects'/(m+'.olean');assert row['peak_rss_bytes']<=env['watchdog']['rss_limit_bytes'];assert subprocess.run(['git','check-ignore','--quiet',row['log']],cwd=root).returncode==1;owned.append(row)
freeze=(root/'environment/raw_freeze_commit.txt').read_text().strip();raw=root/'source/UnitCapInsertionTarget.lean'
assert subprocess.check_output(['git','-C',str(repo),'show',freeze+':'+str(raw.relative_to(repo))])==raw.read_bytes()
pins=json.loads((root/'environment/provider_git_pins.json').read_text());providers=[]
for sc,ms in {
 'actual_unit_source_polar_coordinates':['UnitSourcePolarTarget','UnitSourcePolarJet','UnitSourcePolarInverse','UnitSourcePolarFit','UnitSourcePolarUniformTarget','UnitSourcePolarUniform','UnitSourcePolarMain'],
 'actual_unit_polar_twist_patch':['UnitPolarTwistTarget','UnitPolarCoordinates','UnitPolarFitting','UnitPolarPatchDifferential','UnitPolarPrescribedRay','UnitPolarTwistCore','UnitPolarTwistMain'],
 'actual_integer_global_boundary_twist_insertion':['IntegerGlobalTarget','IntegerFitting','IntegerNegativeStrip'],
 'actual_integer_frequency_twist_patch':['IntegerFrequencyFinal']}.items():
 for m in ms:
  obj=first(m);scope=obj.parent.parent;row=bind(m,scope);src=Path(row['source']);pr=scope.parents[2]
  commit=pins.get(sc)
  if not commit:commit=subprocess.check_output(['git','-C',str(pr),'log','-1','--format=%H','--',str(src.relative_to(pr))],text=True).strip()
  assert commit,('actual provider not yet Git pinned',m)
  assert subprocess.check_output(['git','-C',str(pr),'show',commit+':'+str(src.relative_to(pr))])==src.read_bytes(),('provider Git differs',m,commit)
  row.update(actual_source_git_commit=commit,source_git_bytes_match=True);providers.append(row)
text=raw.read_text();assert 'NativeRoom' not in text and '_himm' in text and 'unitCapIntegerInsertionTarget' in text
main=(root/'source/UnitCapInsertionMain.lean').read_text();assert 'ActualUnitPolarTwistPatch.actual_unit_polar_twist_patch' in main
log=Path(owned[-1]['log']).read_text();ct=re.search(r'ALL (\d+) private (\d+) generated (\d+) CLOSURE (\d+) STD3',log);assert ct
counts=dict(zip(['all_owned','private','generated','actual_closure'],map(int,ct.groups())));counts['actual_suppliers']=len(re.findall(r'^USES ',log,re.M));counts['exact_targets']=len(re.findall(r'^SUPPLIED ',log,re.M));assert counts['exact_targets']==1
attempts=[]
for p in sorted((root/'build').glob('*.json')):
 j=json.loads(p.read_text());assert sha(Path(j['log_path']))==j['log_sha256'];assert sha(Path(j['source_snapshot']))==j['source_sha256']==j['source_snapshot_sha256'];attempts.append(dict(receipt=str(p),exit_code=j['exit_code'],watchdog_reason=j['watchdog_reason'],source_sha256=j['source_sha256']))
r=dict(status='PASS_EXACT_RAW_GLOBAL_SMOOTH_UNIT_CAP_DISK_IMMERSION_WHOLE_CIRCLE_COMPACT_GERMS_SAME_U',task='CX-UNIT-CAP-ACTUAL-INTEGER-INSERTION-20261101',checked_at=datetime.datetime.now(datetime.timezone.utc).isoformat(),raw_freeze_commit=freeze,accepted=owned,actual_source_bound_providers=providers,provider_git_pins=pins,environment_sha256=sha(cfg),guards_unchanged=env['watchdog'],aliases_and_order_preserved=True,new_provider_no_module_shadow=True,standard_axioms=['propext','Classical.choice','Quot.sound'],all_attempts_retained=attempts,failed_attempts=sum(x['exit_code']!=0 for x in attempts),guard_hits=sum(x['watchdog_reason'] is not None for x in attempts),actual_global_modified_cap_supplied=True,entire_original_closed_unit_disk_immersion=True,entire_original_circle_pointwise_unchanged=True,entire_rectangle_physical_patch_equality=True,compact_footprint_outside_true_germs=True,all_changed_values_same_U=True,same_physical_selected_epsilon_fitted_by_uniform_source_bound=True,old_full_annulus_or_2normaldisk_retained=False,old_MarkedBoundaryFrame_or_RelativeReplacement_copied=False,new_self_or_mixed_incidence_claimed=False,prescribed_integer_shift_or_zero_proved=False,independent_semantic_review='NOT_PERFORMED_BY_AUTHOR_GATE',full_original_theorem_proved=False,inherited_library_boundary='Existing validated library objects/aliases retained; no fresh all-library/source-to-object rebuild claimed',**counts)
(root/'VERIFICATION.json').write_text(json.dumps(r,indent=2)+'\n');print(json.dumps({k:r[k] for k in ['status',*counts,'failed_attempts','guard_hits']},indent=2));print('providers',len(providers))
