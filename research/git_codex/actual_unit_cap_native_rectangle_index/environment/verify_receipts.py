#!/usr/bin/env python3
"""Actual whole-rectangle native boundary index: exact physical quotient reading and common actual sign."""
from pathlib import Path
import datetime,hashlib,json,re,subprocess
root=Path(__file__).resolve().parent.parent;base=root.parent;repo=root.parents[2]
sha=lambda p:hashlib.sha256(p.read_bytes()).hexdigest()
cfg=root/'environment/environment.json';env=json.loads(cfg.read_text());parent=json.loads((root/'environment/parent_environment.json').read_text());paths=list(map(Path,env['LEAN_PATH'].split(':')))
assert env['watchdog']==parent['watchdog'] and env['watchdog']['timeout_seconds']==240 and env['watchdog']['rss_limit_bytes']==8589934592
assert env['explicit_module_aliases']==parent['explicit_module_aliases']
assert env['LEAN_PATH'].split(':')==env['new_nonshadowing_providers']+parent['LEAN_PATH'].split(':')
for pref in env['new_nonshadowing_providers'][1:]:
 for obj in Path(pref).glob('*.olean'):assert not any((Path(old)/obj.name).exists() for old in parent['LEAN_PATH'].split(':'))
def first(m):return next(p/(m.replace('.','/')+'.olean') for p in paths if (p/(m.replace('.','/')+'.olean')).exists())
def bind(m,sc):
 src=sc/'source'/(m+'.lean');obj=first(m);rs=[]
 for rp in (sc/'build').glob(m+'-*.json'):
  j=json.loads(rp.read_text())
  if j['exit_code']==0 and j['source_sha256']==sha(src)==j['source_sha256_after'] and j.get('olean_sha256')==sha(obj):rs.append((rp,j))
 assert rs,('no current source/object success receipt',m,sc)
 rp,j=max(rs,key=lambda a:a[0].name)
 assert sha(Path(j['source_snapshot']))==j['source_snapshot_sha256']==sha(src)
 assert sha(Path(j['log_path']))==j['log_sha256'] and sha(Path(j['olean_path']))==sha(obj)
 assert sha(Path(j['environment_snapshot']))==j['environment_sha256']
 assert not j['watchdog_reason'] and not j['timed_out']
 logtext=Path(j['log_path']).read_text()
 assert not re.search(r'error:|sorryAx',logtext),m
 warning_lines=re.findall(r'(?m)^.*\.lean:\d+:\d+: warning:.*$',logtext)
 historical_styles={'RelativeReframe':('actual_relative_normal_coordinates',3),'RelativeIntegerCoordinates':('actual_relative_normal_coordinates',1),'MatchingSmooth':('actual_relative_normal_matching',1)}
 if warning_lines:
  assert m in historical_styles and (sc.name,len(warning_lines))==historical_styles[m],(m,warning_lines)
  assert all(('warning: Try this:' in line or 'warning: This simp argument is unused:' in line) for line in warning_lines)

 return dict(module=m,source=str(src),source_sha256=sha(src),receipt=str(rp),receipt_sha256=sha(rp),source_snapshot=j['source_snapshot'],log=j['log_path'],log_sha256=j['log_sha256'],object=str(obj),object_sha256=sha(obj),environment_snapshot=j['environment_snapshot'],environment_sha256=j['environment_sha256'],warnings=len(warning_lines),historical_warning_lines=warning_lines,inherited_warning_boundary=('Historical source-bound style diagnostics retained; not claimed fresh/zero-warning provider compilation' if warning_lines else None),elapsed_seconds=(datetime.datetime.fromisoformat(j['finished_at'])-datetime.datetime.fromisoformat(j['started_at'])).total_seconds(),peak_rss_bytes=j['peak_rss_bytes'])
mods=['UnitRectangleIndexTarget','UnitRectangleTransitionCore','UnitRectangleTransitionTopology','UnitRectangleIndexCore','UnitRectangleIndexFamilyCore','UnitRectangleIndexMain','UnitRectangleIndexConsumer','AuditUnitRectangleIndex'];owned=[]
for m in mods:
 row=bind(m,root);j=json.loads(Path(row['receipt']).read_text());assert sha(cfg)==j['environment_sha256']==j['environment_sha256_after'];assert j['wrapper_sha256']==sha(root/'environment/build.py');assert first(m)==root/'objects'/(m+'.olean');assert row['peak_rss_bytes']<=env['watchdog']['rss_limit_bytes'];assert subprocess.run(['git','check-ignore','--quiet',row['log']],cwd=root).returncode==1;owned.append(row)
freeze=(root/'environment/raw_freeze_commit.txt').read_text().strip();raw=root/'source/UnitRectangleIndexTarget.lean';assert subprocess.check_output(['git','-C',str(repo),'show',freeze+':'+str(raw.relative_to(repo))])==raw.read_bytes()
pins=json.loads((root/'environment/provider_git_pins.json').read_text());providers=[]
parent_verification=json.loads((root.parent/'actual_unit_cap_common_orientation'/'VERIFICATION.json').read_text())
provider_modules={}
for row in parent_verification['actual_source_bound_providers']:
 sc=Path(row['source']).parent.parent;provider_modules.setdefault(sc,[]).append(row['module'])
provider_modules[root.parent/'actual_unit_cap_common_orientation']=['UnitCommonOrientationTarget','UnitTransitionCore','UnitTransitionJoint','UnitLinearFamilyCore','UnitTransitionContinuity','UnitTransitionTrace','UnitLeftAnchorCore','UnitOrientationSignCore','UnitCommonOrientationCore','UnitCommonFamilyCore','UnitCommonOrientationMain']
provider_modules[root.parent/'actual_unit_cap_native_rectangle_coordinates']=['UnitCapRectangleTarget','UnitCapRectangleAlgebra','UnitCapRectangleBottomCompatibility','UnitCapRectangleTopology','UnitCapRectangleSides','UnitCapRectangleCore','UnitCapRectangleMain']
provider_modules[root.parent/'actual_unit_cap_native_bottom_coordinates'].append('UnitCapBottomConsumer')
for m in ['IntegerWholeBoundaryTarget','IntegerWholeBoundaryCore','RectangleTransitionHomotopy','SameTauModel','MultifrequencyWindingCore','ClockWinding','WindingComposition','IntegerFrequencyBoundaryMain','WholeBoundaryIndexFinal']:
 obj=first(m);sc=obj.parent.parent;provider_modules.setdefault(sc,[]).append(m)
for sc,ms in provider_modules.items():
 for m in ms:
  obj=first(m);scope=obj.parent.parent;assert scope==sc,(m,scope,sc)
  row=bind(m,scope);src=Path(row['source']);pr=scope.parents[2];commit=pins.get(scope.name)
  if not commit:commit=subprocess.check_output(['git','-C',str(pr),'log','-1','--format=%H','--',str(src.relative_to(pr))],text=True).strip()
  assert commit,('provider uncommitted',m)
  assert subprocess.check_output(['git','-C',str(pr),'show',commit+':'+str(src.relative_to(pr))])==src.read_bytes(),('provider Git source changed',m,commit)
  row.update(actual_proof_source_commit=commit,git_source_bytes_match=True);providers.append(row)
selection=json.loads((root/'environment/INHERITED_RELATIVE_PROVIDER_SELECTION.json').read_text());assert first('RelativeNormalTarget')==Path(selection['effective_object']) and sha(first('RelativeNormalTarget'))==selection['object_sha256']
recovery=json.loads((root/'environment/EXACT_LEGACY_CLOSURE_RECOVERY.json').read_text());modern=recovery['preserved_modern_first_NativeInteriorCharts'];assert first('NativeInteriorCharts')==Path(modern['path']) and sha(first('NativeInteriorCharts'))==modern['sha256'];assert recovery['historical_warning_count']==0 and recovery['historical_guard_hit'] is None
text=raw.read_text();consumer=(root/'source/UnitRectangleIndexConsumer.lean').read_text()
for start,end in [('def unitRectangleIndexChosenTarget : Prop :=','\n/-- A real common family'),('def unitRectangleIndexFamilyTarget : Prop :=','\ndef unitRectangleIndexPrimitiveTarget')]:
 body=text[text.index(start)+len(start):text.index(end,text.index(start))].strip();assert consumer.count(body)==1
for feed in ['_himm','_oldHint','_hU','C0 : SmoothNormalCoordinateData']:assert feed in text
assert '(Mat : UnitCapRelativeNormalMatchingData' in text and '(R : UnitCapRectangleCoordinatesData' in text
core=(root/'source/UnitRectangleIndexCore.lean').read_text();family=(root/'source/UnitRectangleIndexFamilyCore.lean').read_text();trans=(root/'source/UnitRectangleTransitionCore.lean').read_text()
assert 'integerWholeBoundaryIndexTarget_holds' in core and 'varyingLinearLoop_winding' in core
assert 'R.Q_bottom_compat' in trans and 'F.common.value' in family and 'F.common.common_sign' in family
assert 'actual_unit_common_orientation_family' in family and 'actual_chosen_unit_cap_rectangle_coordinates' in family
assert 'integerNativeBoundaryIndexTarget_holds' not in core and 'PatchDisk' not in core and 'NativeRoom' not in core
log=Path(owned[-1]['log']).read_text();mt=re.search(r'ALL (\d+) private (\d+) generated (\d+) CLOSURE (\d+) SUPPLIERS (\d+) EXACT_TARGETS (\d+) LITERALS (\d+) STD3',log);assert mt
counts=dict(zip(['all_owned','private','generated','actual_closure','actual_suppliers','exact_targets','literal_consumers'],map(int,mt.groups())));assert counts['exact_targets']==3 and counts['literal_consumers']==2
attempts=[]
for p in sorted((root/'build').glob('*.json')):
 j=json.loads(p.read_text());assert sha(Path(j['log_path']))==j['log_sha256'];assert sha(Path(j['source_snapshot']))==j['source_sha256']==j['source_snapshot_sha256'];attempts.append(dict(receipt=str(p),exit_code=j['exit_code'],watchdog_reason=j['watchdog_reason'],source_sha256=j['source_sha256']))
r=dict(status='PASS_SAME_ACTUAL_UNIT_RECTANGLE_NATIVE_INDEX_AND_EXACT_COMMON_SIGN',task='CX-UNIT-CAP-NATIVE-RECTANGLE-INDEX-20261101',checked_at=datetime.datetime.now(datetime.timezone.utc).isoformat(),raw_freeze_commit=freeze,accepted=owned,actual_source_bound_providers=providers,provider_git_pins=pins,selected_old_relative_provider=selection,explicit_inherited_closure_recovery=recovery,environment_sha256=sha(cfg),aliases_and_order_preserved=True,new_providers_nonshadowing=True,guards_unchanged=env['watchdog'],standard_axioms=['propext','Classical.choice','Quot.sound'],all_attempts_retained=attempts,failed_attempts=sum(x['exit_code']!=0 for x in attempts),guard_hits=sum(x['watchdog_reason'] is not None for x in attempts),actual_whole_rectangle_native_to_global_transition=True,native_boundary_loop_value_is_actual_global_quotient_reading=True,bottom_transition_matches_any_actual_Bot=True,common_family_exact_T_and_sign_preserved=True,winding_formula='-(actual common sign)*m',minus_sign_and_negative_orientation_option_preserved=True,primitive_factory_internally_supplies_common_F_and_rectangle_index_for_all_tau=True,no_old_lens_PatchDisk_or_success_index_input=True,explicit_primitive_feeds=['old genuine C0','old cap immersion and interior','U subset manifold interior','actual collar/source room'],original_T_hT_w_only_supplier_proved=False,unit_circle_integer_change_or_zero_proved=False,new_self_mixed_ledger_proved=False,independent_semantic_review='NOT_PERFORMED_BY_AUTHOR_GATE',full_original_theorem_proved=False,inherited_library_boundary='Existing validated library objects and explicit aliases retained; no fresh all-library source-to-object rebuild asserted',**counts)
(root/'VERIFICATION.json').write_text(json.dumps(r,indent=2)+'\n');print(json.dumps({k:r[k] for k in ['status',*counts,'failed_attempts','guard_hits']},indent=2));print('providers',len(providers))
