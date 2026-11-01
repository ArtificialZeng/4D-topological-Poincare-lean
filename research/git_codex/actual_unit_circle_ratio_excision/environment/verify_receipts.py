#!/usr/bin/env python3
"""Actual positive unit-circle ratio excision: genuine argument paths and exact same winding."""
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
def bind(m,sc,source_override=None):
 src=source_override or sc/'source'/(m+'.lean');obj=first(m);rs=[]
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

 wrappers=[wp for wp in [sc/'environment/build.py',sc/'build.py'] if wp.exists() and sha(wp)==j['wrapper_sha256']];assert wrappers,('unbound historical wrapper',m,sc)
 return dict(wrapper=str(wrappers[0]),wrapper_sha256=sha(wrappers[0]),module=m,source=str(src),source_sha256=sha(src),receipt=str(rp),receipt_sha256=sha(rp),source_snapshot=j['source_snapshot'],log=j['log_path'],log_sha256=j['log_sha256'],object=str(obj),object_sha256=sha(obj),environment_snapshot=j['environment_snapshot'],environment_sha256=j['environment_sha256'],warnings=len(warning_lines),historical_warning_lines=warning_lines,inherited_warning_boundary=('Historical source-bound style diagnostics retained; not claimed fresh/zero-warning provider compilation' if warning_lines else None),elapsed_seconds=(datetime.datetime.fromisoformat(j['finished_at'])-datetime.datetime.fromisoformat(j['started_at'])).total_seconds(),peak_rss_bytes=j['peak_rss_bytes'])
mods=['UnitRatioExcisionTarget','UnitRatioRotation','UnitRectangleArgument','UnitRatioScalarCore','UnitRatioChosenCore','UnitRatioExcisionMain','UnitRatioExcisionConsumer','AuditUnitRatioExcision'];owned=[]
for m in mods:
 row=bind(m,root);j=json.loads(Path(row['receipt']).read_text());assert sha(cfg)==j['environment_sha256']==j['environment_sha256_after'];assert j['wrapper_sha256']==sha(root/'environment/build.py');assert first(m)==root/'objects'/(m+'.olean');assert row['peak_rss_bytes']<=env['watchdog']['rss_limit_bytes'];assert subprocess.run(['git','check-ignore','--quiet',row['log']],cwd=root).returncode==1;owned.append(row)
freeze=(root/'environment/raw_freeze_commit.txt').read_text().strip();raw=root/'source/UnitRatioExcisionTarget.lean';assert subprocess.check_output(['git','-C',str(repo),'show',freeze+':'+str(raw.relative_to(repo))])==raw.read_bytes()
pins=json.loads((root/'environment/provider_git_pins.json').read_text());providers=[]
parent_verification=json.loads((root.parent/'actual_unit_cap_native_rectangle_index'/'VERIFICATION.json').read_text())
provider_modules={}
for row in parent_verification['actual_source_bound_providers']:
 sc=Path(row['source']).parent.parent;provider_modules.setdefault(sc,[]).append(row['module'])
ratio_verification=json.loads((root.parent/'actual_unit_cap_circle_ratio_trace'/'VERIFICATION.json').read_text())
provider_modules[root.parent/'actual_unit_cap_circle_ratio_trace']=[x['module'] for x in ratio_verification['accepted'] if not x['module'].startswith('Audit')]
legacy_selected=[]
for x in ratio_verification['selected_providers']:
 src=Path(x['source'])
 if src.parent.name!='source':legacy_selected.append(x);continue
 sc=src.parent.parent
 if x['module'] not in provider_modules.get(sc,[]):provider_modules.setdefault(sc,[]).append(x['module'])
for m in ['IntervalArgumentTarget','IntervalArgumentCore','BoundaryGeometry','BoundaryTrace','WindingTwists']:
 sc=first(m).parent.parent
 if m not in provider_modules.get(sc,[]):provider_modules.setdefault(sc,[]).append(m)
for sc,ms in provider_modules.items():
 for m in ms:
  obj=first(m);scope=obj.parent.parent;assert scope==sc,(m,scope,sc)
  row=bind(m,scope);src=Path(row['source']);pr=scope.parents[2];commit=pins.get(scope.name)
  if not commit:commit=subprocess.check_output(['git','-C',str(pr),'log','-1','--format=%H','--',str(src.relative_to(pr))],text=True).strip()
  assert commit,('provider uncommitted',m)
  assert subprocess.check_output(['git','-C',str(pr),'show',commit+':'+str(src.relative_to(pr))])==src.read_bytes(),('provider Git source changed',m,commit)
  row.update(actual_proof_source_commit=commit,git_source_bytes_match=True);providers.append(row)
for x in legacy_selected:
 src=Path(x['source']);sc=src.parent;row=bind(x['module'],sc,src);assert first(x['module'])==Path(x['first_object']) and row['object_sha256']==x['object_sha256'];assert row['wrapper']==x['wrapper'] and row['wrapper_sha256']==x['wrapper_sha256'];pr=sc.parents[2];commit=x['git_commit'];assert subprocess.check_output(['git','-C',str(pr),'show',commit+':'+str(src.relative_to(pr))])==src.read_bytes();row.update(actual_proof_source_commit=commit,git_source_bytes_match=True,legacy_source_layout='source at scope root; exact scope/build.py wrapper, not environment/build.py');providers.append(row)
selection=json.loads((root/'environment/INHERITED_RELATIVE_PROVIDER_SELECTION.json').read_text());assert first('RelativeNormalTarget')==Path(selection['effective_object']) and sha(first('RelativeNormalTarget'))==selection['object_sha256']
recovery=json.loads((root/'environment/EXACT_LEGACY_CLOSURE_RECOVERY.json').read_text());modern=recovery['preserved_modern_first_NativeInteriorCharts'];assert first('NativeInteriorCharts')==Path(modern['path']) and sha(first('NativeInteriorCharts'))==modern['sha256'];assert recovery['historical_warning_count']==0 and recovery['historical_guard_hit'] is None
text=raw.read_text();consumer=(root/'source/UnitRatioExcisionConsumer.lean').read_text()
for start,end in [('def unitCircleScalarRatioExcisionTarget : Prop :=','\nopen ManifoldRelativeImmersion'),('def unitCircleRatioExcisionChosenTarget : Prop :=','\nend Poincare4D.')]:
 body=text[text.index(start)+len(start):text.index(end,text.index(start))].strip();assert consumer.count(body)==1
scalar=(root/'source/UnitRatioScalarCore.lean').read_text();chosen=(root/'source/UnitRatioChosenCore.lean').read_text();main=(root/'source/UnitRatioExcisionMain.lean').read_text();rot=(root/'source/UnitRatioRotation.lean').read_text()
assert 'circle_winding_from_argument' in scalar and 'hfWind.symm.trans (hdisp.trans hgWind)' in scalar
assert 'Circle.path 1 start' in rot and 'integerWinding_homotopy' in rot
assert 'hRatio X cap' in chosen and 'D.cover_path' in chosen and 'D.ell_value' in chosen
assert 'L.P.below_quarter' in chosen and 'Real.two_le_pi' in chosen
assert 'ActualUnitCapCircleRatioTrace.actual_unit_circle_ratio' in main
assert 'bottomRatioExcisionTarget_holds' not in scalar and 'circle_winding_eq_neg_of_displacements' not in scalar
assert 'integerWinding c=integerWinding' in text
log=Path(owned[-1]['log']).read_text();mt=re.search(r'ALL (\d+) private (\d+) generated (\d+) CLOSURE (\d+) SUPPLIERS (\d+) EXACT_TARGETS (\d+) LITERALS (\d+) STD3',log);assert mt
counts=dict(zip(['all_owned','private','generated','actual_closure','actual_suppliers','exact_targets','literal_consumers'],map(int,mt.groups())));assert counts['exact_targets']==2 and counts['literal_consumers']==2
attempts=[]
for p in sorted((root/'build').glob('*.json')):
 j=json.loads(p.read_text());assert sha(Path(j['log_path']))==j['log_sha256'];assert sha(Path(j['source_snapshot']))==j['source_sha256']==j['source_snapshot_sha256'];attempts.append(dict(receipt=str(p),exit_code=j['exit_code'],watchdog_reason=j['watchdog_reason'],source_sha256=j['source_sha256']))
r=dict(status='PASS_ACTUAL_POSITIVE_UNIT_CIRCLE_RATIO_EXCISION',task='CX-UNIT-CIRCLE-RATIO-EXCISION-20261101',checked_at=datetime.datetime.now(datetime.timezone.utc).isoformat(),raw_freeze_commit=freeze,accepted=owned,actual_source_bound_providers=providers,provider_git_pins=pins,selected_old_relative_provider=selection,explicit_inherited_closure_recovery=recovery,environment_sha256=sha(cfg),aliases_and_order_preserved=True,new_providers_nonshadowing=True,guards_unchanged=env['watchdog'],standard_axioms=['propext','Classical.choice','Quot.sound'],all_attempts_retained=attempts,failed_attempts=sum(x['exit_code']!=0 for x in attempts),guard_hits=sum(x['watchdog_reason'] is not None for x in attempts),actual_circle_rotation_path_homotopy_constructed=True,actual_interval_arguments_and_same_endpoint_displacements=True,unit_circle_ratio_winding_equals_PLUS_rectangle_ratio_winding=True,actual_chosen_factory_internally_supplies_ell_and_whole_clock=True,actual_k_ge_one_derived_from_epsilon_not_success_input=True,rho_geometric_bottom_and_three_side_traces_remain_explicit=True,no_old_lens_negative_excision_or_winding_success_input=True,legacy_DS213_source_layout_and_wrapper_explicit=True,original_T_hT_w_only_supplier_proved=False,global_integer_shift_or_zero_proved=False,new_self_mixed_ledger_proved=False,independent_semantic_review='NOT_PERFORMED_BY_AUTHOR_GATE',full_original_theorem_proved=False,inherited_library_boundary='Existing validated library objects/aliases and pre-extension provider configs retained; no fresh all-library source-to-object rebuild asserted',**counts)
(root/'VERIFICATION.json').write_text(json.dumps(r,indent=2)+'\n');print(json.dumps({k:r[k] for k in ['status',*counts,'failed_attempts','guard_hits']},indent=2));print('providers',len(providers))
