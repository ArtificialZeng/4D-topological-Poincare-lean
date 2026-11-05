#!/usr/bin/env python3
"""Source-bound own receipts and actual first-provider pins; no Git/model/network/build operations."""
import datetime,hashlib,json,pathlib,re
r=pathlib.Path(__file__).resolve().parent.parent
cfg=json.loads((r/'environment/verification_config.json').read_text())
env=json.loads((r/'environment/environment.json').read_text())
sha=lambda p:hashlib.sha256(pathlib.Path(p).read_bytes()).hexdigest()
parent_path=pathlib.Path(env['parent_environment']['path'])
parent=json.loads((r/'environment/parent_environment.json').read_text())
assert sha(parent_path)==sha(r/'environment/parent_environment.json')==cfg['parent_environment_sha256']
assert env['LEAN_PATH'].split(':')==[str(r/'objects'),str(r/'source')]+parent['LEAN_PATH'].split(':')+cfg['explicit_after_parent_paths']
assert env['watchdog']==parent['watchdog'] and env['explicit_module_aliases']==parent['explicit_module_aliases']
assert env['watchdog']['timeout_seconds']==240 and env['watchdog']['rss_limit_bytes']==8589934592
assert sha(r/'environment/environment.json')==cfg['environment_sha256']
for m,d in cfg['raw_source_sha256'].items():assert sha(r/'source'/(m+'.lean'))==d
paths=[pathlib.Path(p) for p in env['LEAN_PATH'].split(':')]
def first(m):
 f=m.replace('.','/')+'.olean'
 return next(p/f for p in paths if (p/f).is_file())
def receipt_matches(m,s,o,own=False):
 scope=s.parent.parent if s.parent.name=='source' else s.parent
 found=[]
 for p in (scope/'build').glob(m+'-*.json'):
  d=json.loads(p.read_text())
  if d.get('exit_code')==0 and d.get('source_sha256')==sha(s) and d.get('source_sha256_after',sha(s))==sha(s):
   oh=d.get('olean_sha256') or d.get('object_sha256')
   if oh==sha(o):found.append((p,d,True))
   elif oh is None and not own:found.append((p,d,False))
 if not found:return None
 p,d,exact=max(found,key=lambda z:(z[2],z[0].name))
 assert not d.get('watchdog_reason') and not d.get('timed_out')
 snap=pathlib.Path(d.get('source_snapshot',str(p.with_suffix('.source.lean.txt'))))
 if snap.is_file():assert sha(snap)==sha(s)==d.get('source_snapshot_sha256',sha(snap))
 log=pathlib.Path(d.get('log_path',str(p.with_suffix('.log'))))
 if not log.is_file() and p.with_suffix('.txt').is_file():log=p.with_suffix('.txt')
 if own:assert log.is_file() and snap.is_file() and d.get('environment_snapshot') and pathlib.Path(d['environment_snapshot']).is_file()
 if not log.is_file():log=None
 if log is not None and d.get('log_sha256'):assert sha(log)==d['log_sha256']
 txt=log.read_text() if log is not None else ''
 assert not re.search('error:|sorryAx',txt)
 warnings=len(re.findall(r'(?m)^.*\.lean:\d+:\d+: warning:',txt)) if log is not None else None
 limits=[]
 if not own and log is not None and not d.get('log_sha256'):limits.append('legacy receipt has no historical compiler-log digest; current retained adjacent log pinned independently, no historical log/source binding claimed')
 if not own and 'source_sha256_after' not in d:limits.append('legacy receipt has no post-build source digest; current source equals its recorded sourceSHA, not a fresh before/after rebuild')
 if log is None:limits.append('legacy receipt has no preserved compiler-log path; exit0/sourceSHA recorded only; no historical warning-free claim')
 if not snap.is_file():limits.append('legacy receipt has no preserved source snapshot; current source equals recorded sourceSHA')
 if not exact:limits.append('legacy source-stable successful receipt has no historical object digest; current actual inherited first object pinned; no fresh equality claimed')
 if not d.get('wrapper_sha256'):limits.append('legacy receipt has no exact historical driver hash')
 elif not own:
  driver=scope/'environment/build.py'
  if driver.is_file() and sha(driver)==d['wrapper_sha256']:pass
  elif d.get('wrapper_snapshot') and sha(d['wrapper_snapshot'])==d['wrapper_sha256']:pass
  else:limits.append('historical driver digest retained but matching current or immutable archived driver bytes unavailable; no current exact driver-byte claim')
 if d.get('environment_snapshot'):
  assert sha(d['environment_snapshot'])==d['environment_sha256']
 else:limits.append('legacy receipt has no immutable environment snapshot field')
 if own:
  assert exact and warnings==0 and d['raw_exit_code']==0
  assert d['wrapper_sha256']==sha(r/'environment/build.py')
  assert d['environment_sha256']==d['environment_sha256_after']==sha(r/'environment/environment.json')
  assert d['source_sha256']==d['source_sha256_after']==d['source_snapshot_sha256']
  assert sha(d['olean_path'])==sha(o) and o==r/'objects'/(m+'.olean')
  assert '-DmaxHeartbeats=8000000' in d['command']
 return {'module':m,'source':str(s),'source_sha256':sha(s),'first_object':str(o),'object_sha256':sha(o),'receipt':str(p),'receipt_sha256':sha(p),'source_snapshot':str(snap) if snap.is_file() else None,'log':str(log) if log is not None else None,'log_sha256':sha(log) if log is not None else None,'environment_snapshot':d.get('environment_snapshot'),'environment_sha256':d.get('environment_sha256'),'wrapper_sha256':d.get('wrapper_sha256'),'warnings':warnings,'exact_historical_source_object_digest':exact,'legacy_limits':limits}
owned=[]
for m in cfg['owned']:
 s=r/'source'/(m+'.lean');o=first(m)
 assert not any((p/(m+'.olean')).exists() for p in paths[2:]),('own module shadows parent',m)
 row=receipt_matches(m,s,o,True);assert row,('missing own bound receipt',m)
 owned.append(row)
gate=next(x for x in owned if x['module']==cfg['gate']);log=pathlib.Path(gate['log']).read_text()
g=re.search(r'ALL (\d+) private (\d+) generated (\d+) CLOSURE (\d+) SUPPLIERS (\d+) EXACT_TARGETS (\d+) LITERALS (\d+) STD3',log);assert g
assert cfg['boundary_marker'] in log and cfg['intrinsic_marker'] in log
uses=re.findall(r'^USES (.+)$',log,re.M);assert len(set(uses))==len(uses)==int(g[5])
parentvp=parent_path.parent.parent/'VERIFICATION.json'
assert sha(parentvp)==cfg['parent_verification_sha256']
pv=json.loads(parentvp.read_text());assert pv['environment_sha256']==sha(parent_path)
for a in pv['accepted']:
 assert sha(a['source'])==a['source_sha256'] and sha(a['first_object'])==a['object_sha256'] and sha(a['receipt'])==a['receipt_sha256']
parentpins={a['module']:a for a in pv['selected_providers']}
primary=pathlib.Path('/Users/zeng/.codex/.chatgpt-projects/g-p-6ad1415d97d4819196422fe58fd19182/stable435')
providers=[];libraries=[]
assembly_modules=set(re.findall(r'^ASSEMBLY_PROVIDER (\S+) ',log,re.M))
selected=sorted((set(re.findall(r'^PROVIDER (\S+) ',log,re.M))|assembly_modules)-set(cfg['owned']))
for m in selected:
 o=first(m)
 assert o==next(p/(m.replace('.','/')+'.olean') for p in paths[2:] if (p/(m.replace('.','/')+'.olean')).is_file())
 if m.startswith(('Mathlib.','DifferentialGeometry.')):
  s=primary/('formal/.lake/packages/mathlib' if m.startswith('Mathlib.') else 'differential-geometry')/(m.replace('.','/')+'.lean');assert s.is_file()
  libraries.append({'module':m,'current_primary_source':str(s),'source_sha256':sha(s),'actual_first_object':str(o),'object_sha256':sha(o),'limitation':'Current primary library source and inherited first object pinned separately. No fresh library compilation or historical source/object equivalence claimed.'})
  continue
 scope=o.resolve().parent.parent;candidates=[]
 if m in parentpins:candidates.append(pathlib.Path(parentpins[m]['source']))
 candidates += [scope/'source'/(m+'.lean'),scope/(m+'.lean')]
 row=None
 for s in dict.fromkeys(candidates):
  if s.is_file():
   row=receipt_matches(m,s,o)
   if row:break
 assert row,('missing source-stable selected first project provider',m,str(o))
 row['provider_not_rebuilt_by_this_scope']=True
 row['selected_for_actual_combined_import_only_not_new_mathematical_supplier']=m in assembly_modules
 providers.append(row)
attempts=[]
for p in sorted((r/'build').glob('*-*.json')):
 if not re.fullmatch(r'[A-Za-z][A-Za-z0-9_]*-[0-9]{3,}\.json',p.name):continue
 d=json.loads(p.read_text());assert sha(d['source_snapshot'])==d['source_snapshot_sha256']==d['source_sha256']
 assert sha(d['log_path'])==d['log_sha256'] and sha(d['environment_snapshot'])==d['environment_sha256']
 assert d['wrapper_sha256']==sha(r/'environment/build.py')
 attempts.append({'receipt':str(p),'sha256':sha(p),'source_sha256':d['source_sha256'],'exit_code':d['exit_code'],'watchdog_reason':d.get('watchdog_reason'),'historical_warnings':pathlib.Path(d['log_path']).read_text().count('warning:'),'source_changed_during_build':d['source_sha256']!=d['source_sha256_after'],'accepted_current':any(x['receipt']==str(p) for x in owned)})
assert sha(cfg['provisional_pre_eq1_repair_verification_archive'])==cfg['provisional_pre_eq1_repair_verification_sha256']
fp=r/'environment/RAW_FREEZE_EVIDENCE.json';assert sha(fp)==cfg['raw_freeze_evidence_sha256']
frozen=json.loads(fp.read_text())
for a in frozen['accepted']:
 assert sha(r/'source'/(a['module']+'.lean'))==a['source_sha256'] and sha(r/'objects'/(a['module']+'.olean'))==a['object_sha256'] and sha(a['receipt'])==a['receipt_sha256']
assert frozen['all_two_raw_zero_warning_std3'] and frozen['complete_literal_Iff_rfl']
raw=(r/'source/MaskedFiniteChartControlTarget.lean').read_text().split('def maskedFiniteChartControlTarget : Prop :=',1)[1].split('\nend Poincare4D.',1)[0].strip()
literal=(r/'source/MaskedFiniteChartControlLiteral.lean').read_text().split('def maskedFiniteChartControlLiteralTarget : Prop :=',1)[1].split('\ntheorem maskedFiniteChartControl_contract_iff',1)[0].strip()
main=(r/'source/MaskedFiniteChartControlMain.lean').read_text().split('theorem actual_masked_finite_chart_control_literal :',1)[1].split(' :=\n  maskedFiniteChartControl_contract_iff.mp actual_masked_finite_chart_control',1)[0].strip()
norm=lambda s:re.sub(r'\s+','',s)
assert norm(raw)==norm(literal)==norm(main)
assert raw.index('∃ charts :')<raw.index('(∀ (v : ball (0:ℂ) eta)')
assert '[IsManifold JFour ∞ X]' in raw and '[T2Space X]' in raw
for term in ['(_hsupport : tsupport χ⊆G.Omega)','(_hχone :','(_he0 :','(_he : Continuous','FiniteMixedPlumbingFamily','fderiv ℝ','ContinuousLinearMap.inl ℝ ℂ ℂ','ContDiffAt ℝ ∞','Continuous (fun v : ball (0:ℂ) eta=>']:
 assert term in raw,('lost real input or exact output',term)
for m in cfg['owned']:
 code=(r/'source'/(m+'.lean')).read_text();code=re.sub(r'/\-.*?\-/','',code,flags=re.S);code=re.sub(r'--[^\n]*','',code);code=re.sub(r'#print axioms[^\n]*','',code);code=re.sub(r'"[^"]*"','',code)
 assert not re.search(r'\b(?:sorry|admit|sorryAx|axiom|unsafe|partial|implemented_by)\b',code)
assert int(g[6])==int(g[7])==1 and len(re.findall(r'^SUPPLIED ',log,re.M))==len(re.findall(r'^LITERAL ',log,re.M))==1
assert 'Owned source emitted an inherited-namespace declaration' in (r/'source/AuditMaskedFiniteChartControl.lean').read_text()
assert not re.search(r'^AUDIT \S+ Poincare4D\.ActualSameGMixedHitContinuation\.',log,re.M)
assert 'COMBINED_IMPORT_OLD_FAMILY_EQ1_FROM_SAME_G_MIXED_HIT_FAMILY_NO_OWN_INHERITED_NAMESPACE_DECLARATIONS' in log
v={'status':'AUTHOR_COMPILED_SOURCE_BOUND_STD3_FINITE_FIXED_CHART_SOURCE_GERMS_AND_WRITTEN_DERIVATIVE_CONTINUITY_NOT_INDEPENDENT_REVIEW','task':cfg['task'],'at':datetime.datetime.now(datetime.timezone.utc).isoformat(),'accepted':owned,'owned':int(g[1]),'private':int(g[2]),'generated':int(g[3]),'actual_closure':int(g[4]),'suppliers':uses,'exact_targets':int(g[6]),'literal_consumers':int(g[7]),'standard_axioms':['propext','Classical.choice','Quot.sound'],'selected_providers':providers,'selected_library_pins':libraries,'parent_environment_sha256':sha(parent_path),'environment_sha256':sha(r/'environment/environment.json'),'own_two_plus_entire_parent_exact':True,'parent_verification':str(parentvp),'parent_verification_sha256':sha(parentvp),'inherited_parent_provenance_limits_preserved_as_context_only':True,'raw_freeze_commit_root_reported':cfg['raw_freeze_commit_root_reported'],'raw_source_sha256':cfg['raw_source_sha256'],'raw_freeze_evidence_sha256':sha(fp),'lean_binary':env['lean'],'lean_binary_sha256':sha(env['lean']),'watchdog':env['watchdog'],'attempts_preserved':attempts,'official_compiler_calls':len(attempts),'failed_attempts':sum(a['exit_code']!=0 for a in attempts),'guard_hits':sum(bool(a['watchdog_reason']) for a in attempts),'historical_warnings':sum(a['historical_warnings'] for a in attempts),'Git_operations_invoked':False,'whole_library_rebuilt':False,'new_provider_paths':[],'independent_review_claimed':False,'full_closed_literal_and_Main_exact':True,'actual_combined_import_with_old_family_passed':True,'old_eq1_imported_only_from_original_SameGMixedHitFamily':True,'provisional_pre_repair_actual_closure':36988,'provisional_pre_eq1_repair_verification_archive':cfg['provisional_pre_eq1_repair_verification_archive'],'provisional_pre_eq1_repair_verification_sha256':cfg['provisional_pre_eq1_repair_verification_sha256'],'no_owned_declaration_reemitted_in_inherited_same_g_namespace':True,'same_G_chi_e_C_and_old_parameter_ball_retained':True,'finite_intersection_handles_empty_J':True,'fixed_chart_family_before_all_v':True,'genuine_open_mask_one_rooms_and_true_product_source_germs':True,'first_written_derivative_literal_inl':True,'written_g_ContDiffAt_and_derivative_C0_internally_proved':True,'source_control_for_negative_and_scaled_parameters_by_universal_ball':True,'new_successful_chart_or_derivative_C0_inputs_added':False,'nu_nonzero_determinant_or_sign_continuation_proved':False,'global_orientation_or_embedding_asserted':False,'Whitney_framing_zero_or_original_theorem_complete':False,'binder_sha256':sha(r/'environment/verify_receipts.py'),'verification_config_sha256':sha(r/'environment/verification_config.json')}
(r/'VERIFICATION.json').write_text(json.dumps(v,ensure_ascii=False,indent=2)+'\n')
print('PASS STRICT_OWN2_ENTIRE_FEET_PARENT_SOURCE_OBJECT_LOG_ENV_STD3_ACTUALCLOSURE_ONE_RAW_LITERAL_FIXED_FINITE_CHARTS_TRUE_GERMS_AND_DG_CONTINUITY')
print('OWN',len(owned),'ALL',v['owned'],'CLOSURE',v['actual_closure'],'SUPPLIERS',len(uses),'CALLS',len(attempts),'FAILED',v['failed_attempts'],'GUARDS',v['guard_hits'])
print('VERIFICATION',sha(r/'VERIFICATION.json'))
