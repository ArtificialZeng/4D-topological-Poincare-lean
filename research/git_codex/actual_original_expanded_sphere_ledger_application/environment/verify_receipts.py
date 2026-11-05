#!/usr/bin/env python3
"""Strict read-only receipt/env/provider checks, then one owned VERIFICATION write.
No Lean compiler, subprocess, Git, network, provider rebuild or parent write.
"""
import datetime,hashlib,json,pathlib,re
r=pathlib.Path(__file__).resolve().parent.parent
sha=lambda p:hashlib.sha256(pathlib.Path(p).read_bytes()).hexdigest()
read=lambda p:json.loads(pathlib.Path(p).read_text())
cfg=read(r/'environment/verification_config.json');ep=r/'environment/environment.json';env=read(ep)
pm=r/'environment/PARENT.json';assert sha(pm)==cfg['parent_manifest_sha256'];manifest=read(pm)
parent_path=pathlib.Path(cfg['parent_environment']);parent=read(parent_path)
assert sha(ep)==cfg['environment_sha256'] and sha(parent_path)==cfg['parent_environment_sha256']==manifest['parent_sha256']
paths=[pathlib.Path(p) for p in env['LEAN_PATH'].split(':')];parent_paths=[pathlib.Path(p) for p in parent['LEAN_PATH'].split(':')]
assert paths==[r/'objects',r/'source']+parent_paths+[pathlib.Path(p) for p in cfg['explicit_after_parent_paths']]
assert env['explicit_after_parent_paths']==manifest['supplements']==cfg['explicit_after_parent_paths']
assert env['parent_environment']=={'path':str(parent_path),'sha256':sha(parent_path)}
assert env['watchdog']==parent['watchdog'] and env['explicit_module_aliases']==parent['explicit_module_aliases']
assert env['watchdog']['timeout_seconds']==240 and env['watchdog']['rss_limit_bytes']==8589934592
assert env['compatibility_overlay_sha256']==parent['compatibility_overlay_sha256']
assert sha(r/'environment/build.py')==cfg['driver_sha256']=='cc8227c4866850cc34fb638246c831ed4f67434ffff170114c96ed60c1aca557'
assert sha(env['lean'])==cfg['lean_binary_sha256']
for a in env['explicit_module_aliases'].values():assert sha(a['original_object'])==a['sha256']
assert sha(r/'environment/ADMIN_METADATA_CORRECTION.md')==cfg['admin_metadata_correction_sha256']
def first(m,ps=paths):
 f=m.replace('.','/')+'.olean'
 return next(p/f for p in ps if (p/f).is_file())
def historical_environment(receipt,d,accepted=False):
 es=pathlib.Path(d['environment_snapshot']);assert sha(es)==d['environment_sha256']==d['environment_sha256_after']
 old=read(es)
 assert old['LEAN_PATH']==env['LEAN_PATH'] and old['watchdog']==env['watchdog'] and old['explicit_module_aliases']==env['explicit_module_aliases']
 diff=sorted(k for k in set(old)|set(env) if old.get(k)!=env.get(k))
 if sha(es)==sha(ep):assert not diff;kind='EXACT_CURRENT_ENVIRONMENT'
 elif receipt.name in cfg['accepted_task_id_only_history']:
  assert sha(es)==cfg['accepted_task_id_only_history'][receipt.name] and diff==['task_id']
  assert old['task_id']==parent['task_id'] and env['task_id']==cfg['task']
  kind='EXACT_ARCHIVED_CONFIG_DIFFERS_ONLY_IN_TASK_ID_METADATA_NO_FRESH_NEW_ENV_CLAIM'
 elif receipt.name==cfg['failed_initial_environment_receipt']:
  assert not accepted and d['exit_code']!=0 and 'olean_sha256' not in d
  assert sha(es)==cfg['failed_initial_environment_sha256']
  assert diff==['explicit_after_parent_paths','parent_environment','task_id']
  assert old['task_id']==parent['task_id'] and old['parent_environment']==parent['parent_environment']
  assert old['explicit_after_parent_paths']==parent['explicit_after_parent_paths']
  kind='FAILED_INITIAL_SCAFFOLD_DESCRIPTORS_DIFFER_ACTUAL_PATH_GUARDS_ALIASES_EQUAL_NOT_ACCEPTED'
 else:raise AssertionError(('unexpected historical own environment',receipt.name,sha(es),diff))
 return {'kind':kind,'archive':str(es),'archive_sha256':sha(es),'actual_diff_keys':diff,'same_actual_LEAN_PATH_guards_aliases':True}
def bind(m,s,o,own=False):
 scope=s.parent.parent if s.parent.name=='source' else s.parent
 candidates=[]
 for rp in (scope/'build').glob(m+'-*.json'):
  d=read(rp)
  if d.get('exit_code')==0 and d.get('source_sha256')==sha(s) and d.get('source_sha256_after',sha(s))==sha(s):
   oh=d.get('olean_sha256') or d.get('object_sha256')
   if oh==sha(o):candidates.append((rp,d,True))
   elif oh is None and not own:candidates.append((rp,d,False))
 if not candidates:return None
 rp,d,exact=max(candidates,key=lambda a:(a[2],a[0].name))
 assert not d.get('watchdog_reason') and not d.get('timed_out')
 snap=pathlib.Path(d.get('source_snapshot',str(rp.with_suffix('.source.lean.txt'))));limits=[]
 if snap.is_file():assert sha(snap)==sha(s)==d.get('source_snapshot_sha256',sha(snap))
 else:limits.append('Historical receipt lacks retained source snapshot; current source matches recorded source digest only.')
 logp=pathlib.Path(d.get('log_path',str(rp.with_suffix('.log'))))
 if not logp.is_file() and rp.with_suffix('.txt').is_file():logp=rp.with_suffix('.txt')
 if not logp.is_file():logp=None
 if logp is None:limits.append('No retained historical compiler log; no warning-free historical claim.')
 elif d.get('log_sha256'):assert sha(logp)==d['log_sha256']
 else:limits.append('Retained adjacent historical log independently pinned; no historical receipt/log digest binding.')
 text=logp.read_text() if logp else '';assert not re.search(r'error:|sorryAx',text)
 warnings=text.count('warning:') if logp else None
 if 'source_sha256_after' not in d:limits.append('No historical post-build source digest; no fresh before/after rebuild claim.')
 if not exact:limits.append('No historical object digest: actual current first object pinned independently, no historical source/object equality claim.')
 if not d.get('wrapper_sha256'):limits.append('No exact historical compiler-driver hash.')
 elif not own:
  driver=scope/'environment/build.py'
  if not(driver.is_file() and sha(driver)==d['wrapper_sha256']):
   ds=d.get('wrapper_snapshot')
   if not(ds and pathlib.Path(ds).is_file() and sha(ds)==d['wrapper_sha256']):limits.append('Historical driver digest retained; matching current or immutable archived driver bytes unavailable.')
 if d.get('environment_snapshot'):assert sha(d['environment_snapshot'])==d['environment_sha256']
 else:limits.append('No immutable historical environment snapshot.')
 hist=None
 if own:
  assert exact and snap.is_file() and logp is not None and warnings==0 and d['raw_exit_code']==0
  assert d['source_sha256']==d['source_sha256_after']==d['source_snapshot_sha256']
  assert sha(d['olean_path'])==sha(o) and o==r/'objects'/(m+'.olean')
  assert d['wrapper_sha256']==sha(r/'environment/build.py')
  assert d['command'][0]==env['lean'] and '-DmaxHeartbeats=8000000' in d['command']
  assert d['peak_rss_bytes']<env['watchdog']['rss_limit_bytes']
  hist=historical_environment(rp,d,True)
 return {'module':m,'source':str(s),'source_sha256':sha(s),'first_object':str(o),'object_sha256':sha(o),'receipt':str(rp),'receipt_sha256':sha(rp),'source_snapshot':str(snap) if snap.is_file() else None,'source_snapshot_sha256':sha(snap) if snap.is_file() else None,'log':str(logp) if logp else None,'log_sha256':sha(logp) if logp else None,'environment_snapshot':d.get('environment_snapshot'),'historical_environment_sha256':d.get('environment_sha256'),'wrapper_sha256':d.get('wrapper_sha256'),'warnings':warnings,'exact_historical_source_object_digest':exact,'legacy_limits':limits,'owned_historical_environment':hist,'rebuilt_by_this_scope':own}
assert sorted(p.stem for p in (r/'source').glob('*.lean'))==sorted(cfg['owned'])
owned=[]
for m in cfg['owned']:
 s=r/'source'/(m+'.lean');o=first(m)
 assert o==r/'objects'/(m+'.olean') and not any((p/(m+'.olean')).is_file() for p in paths[2:])
 a=bind(m,s,o,True);assert a,('no exact final own bound receipt',m);owned.append(a)
gate=next(a for a in owned if a['module']==cfg['gate']);log=pathlib.Path(gate['log']).read_text()
g=re.search(r'ALL (\d+) private (\d+) generated (\d+) CLOSURE (\d+) SUPPLIERS (\d+) EXACT_TARGETS (\d+) LITERALS (\d+) STD3',log);assert g
assert int(g[6])==cfg['expected_targets']==4 and int(g[7])==cfg['expected_literals']==1 and int(g[5])==cfg['expected_suppliers']==15
uses=re.findall(r'^USES (.+)$',log,re.M);assert len(set(uses))==len(uses)==int(g[5])
assert cfg['boundary_marker'] in log and cfg['intrinsic_marker'] in log
assert len(re.findall(r'^SUPPLIED ',log,re.M))==4 and len(re.findall(r'^LITERAL ',log,re.M))==1 and len(re.findall(r'^FORGET ',log,re.M))==1
for m,a in cfg['raws'].items():
 assert sha(r/'source'/(m+'.lean'))==a['source_sha256'] and sha(r/'objects'/(m+'.olean'))==a['object_sha256'] and sha(a['receipt'])==a['receipt_sha256']
# Recompute the complete old-body inverse from CURRENT source bytes.
old=(r.parent/'actual_original_masked_sphere_application/source/OriginalMaskedSphereTarget.lean').read_text()
oldfam=(r.parent/'actual_original_masked_sphere_application/source/OriginalMaskedSphereFamilyTarget.lean').read_text()
new=(r/'source/OriginalExpandedLedgerTarget.lean').read_text();newfam=(r/'source/OriginalExpandedLedgerFamilyTarget.lean').read_text()
strip=lambda s:re.sub(r'\s+','',re.sub(r'/\-.*?\-/','',s,flags=re.S))
def definition(s,n):
 rest=s[s.index('def '+n):];m=re.search(r'\n(?:def |end Poincare4D\.)',rest);assert m
 return rest[:m.start()].strip()
family=definition(newfam,'protectedExpandedSphereFamilyProperty')
marker='\n        ∀ (βCircle : Circle), (βCircle:ℂ)=βMark →\n          ∃ sigma'
assert family.count(marker)==1
family=family.split(marker,1)[0].rstrip();assert family.endswith('∧');family=family[:-1].rstrip();assert family.endswith(')');family=family[:-1]
family=family.replace('(∀ (βCircle : Circle)','∀ (βCircle : Circle)',1)
family=family.replace('def protectedExpandedSphereFamilyProperty','def protectedMixedHitSphereFamilyProperty',1).replace('(r R : ℝ)','(C : Set ℂ)',1).replace(' (y0 : closedBall (0:ℂ) R)','',1).replace('(closedBall (0:ℂ) r)','C')
oldFamily=definition(oldfam,'protectedMixedHitSphereFamilyProperty');assert strip(family)==strip(oldFamily),'old complete chi/V/eta/e/sphere family not recovered'
normalized=definition(new,'NormalizedRealizedWithExpandedLedger')
normalized=normalized.replace('NormalizedRealizedWithExpandedLedger','NormalizedRealizedWithProtectedSpheres',1).replace('(r R : ℝ)','(C : Set ℂ)',1).replace('(y0 : closedBall (0:ℂ) R)','',1)
normalized=normalized.replace("protectedExpandedSphereFamilyProperty cap g r R P G' Q aOriginal U y0 c β","protectedMixedHitSphereFamilyProperty cap g C P G' Q aOriginal U c β")
normalized=normalized.replace('(closedBall (0:ℂ) r)','C')
oldNorm=definition(old,'NormalizedRealizedWithProtectedSpheres');assert strip(normalized)==strip(oldNorm),'entire old normalized body not recovered'
ready=definition(new,'OriginalExpandedLedgerReady').replace('def OriginalExpandedLedgerReady','def OriginalMaskedSphereReady',1)
ready=ready.replace('NormalizedRealizedWithExpandedLedger cap g r ((1+t₁)*FiniteKinkPorts.outerRadius (T.kinkCount 2 w)) Pcap Gcap','NormalizedRealizedWithProtectedSpheres cap g (closedBall (0:ℂ) r) Pcap Gcap')
ready=ready.replace('(β:ℂ) (a/2) a Qc (originalDiskGluing T w (originalHit T w)) ∧','(β:ℂ) (a/2) a Qc ∧')
oldReady=definition(old,'OriginalMaskedSphereReady');assert strip(ready)==strip(oldReady),'entire old Ready not recovered'
pair=definition(new,'originalExpandedLedgerPairTarget').replace('originalExpandedLedgerPairTarget','originalMaskedSpherePairTarget',1).replace('OriginalExpandedLedgerReady','OriginalMaskedSphereReady')
oldPair=definition(old,'originalMaskedSpherePairTarget');assert strip(pair)==strip(oldPair),'old complete original-only pair not recovered'
fixed=definition(newfam,'fixedSelectedSphereProperty').split(': Prop :=',1)[1].strip()
oldSelected=definition(oldfam,'selectedMaskedSphereProperty').split(': Prop :=',1)[1].strip()
assert oldSelected.startswith('∃ a b : ℝ,') and strip(fixed)==strip(oldSelected.split('∃ a b : ℝ,',1)[1]),'same ab fixed sphere body changed'
literal=(r/'source/OriginalExpandedLedgerLiteral.lean').read_text().split('def originalExpandedLedgerPairLiteralTarget : Prop :=',1)[1].split('theorem originalExpandedLedgerPair_contract_iff',1)[0].strip()
main=(r/'source/OriginalExpandedLedgerMain.lean').read_text().split('theorem actual_original_expanded_sphere_ledger_literal :',1)[1].split(' :=\n  originalExpandedLedgerPair_contract_iff.mp actual_original_expanded_sphere_ledger',1)[0].strip()
assert strip(literal)==strip(main),'Main is not complete frozen recursive literal'
for wrapper in ['OriginalImmersionWitness','OriginalExpandedLedgerReady','NormalizedRealizedWithExpandedLedger','protectedExpandedSphereFamilyProperty','fixedSelectedSphereProperty','selectedExpandedResidualProperty','protectedMixedHitSphereFamilyProperty','selectedMaskedSphereProperty']:
 assert wrapper not in literal,('hidden success/property wrapper in complete literal',wrapper)
assert sha(r/'environment/EXACT_OLD_BODY_CHECK.json')==cfg['raw_old_body_summary_sha256']
raw_summary=read(r/'environment/EXACT_OLD_BODY_CHECK.json')
inverse={'computed_from_current_sources_not_summary':True,'comparison':'Only documented parameter specialization/inverse replacements and introduced grouping are removed; whitespace and block comments normalized; no other mathematical tokens discarded.','full_old_family_recovered':True,'full_old_normalized_recovered':True,'full_old_Ready_recovered':True,'full_old_original_pair_recovered':True,'same_ab_fixed_selected_body_equals_old_selected_body':True,'Main_complete_recursive_literal_exact':True,'kernel_Iff_rfl_existing_literal_receipt':cfg['raws']['OriginalExpandedLedgerLiteral']['receipt'],'historical_raw_summary_sha256':sha(r/'environment/EXACT_OLD_BODY_CHECK.json'),'historical_raw_summary_scope_not_final_status':raw_summary.get('scope'),'old_family_token_digest':hashlib.sha256(strip(oldFamily).encode()).hexdigest(),'old_normalized_token_digest':hashlib.sha256(strip(oldNorm).encode()).hexdigest(),'old_ready_token_digest':hashlib.sha256(strip(oldReady).encode()).hexdigest(),'old_pair_token_digest':hashlib.sha256(strip(oldPair).encode()).hexdigest()}
# Parent and authorized supplemental packets are inherited, not fresh builds.
pvp=parent_path.parent.parent/'VERIFICATION.json';assert sha(pvp)==cfg['parent_verification_sha256'];pv=read(pvp)
assert pv['current_environment_sha256']==sha(parent_path) and pv['whole_sphere_ledger_targets_supplied']==1 and pv['original_targets_supplied']==0
contexts=[];pins={}
def check_context(vp,label):
 data=read(vp)
 for a in data['accepted']:
  s=pathlib.Path(a['source']);o=pathlib.Path(a.get('first_object',a.get('object','')));rp=pathlib.Path(a['receipt']);d=read(rp)
  assert sha(s)==a['source_sha256']==d['source_sha256'] and sha(o)==a['object_sha256'] and sha(rp)==a['receipt_sha256']
  if a.get('source_snapshot'):assert sha(a['source_snapshot'])==sha(s)
  if a.get('log'):assert sha(a['log'])==a['log_sha256']
  pins.setdefault(a['module'],[]).append(a)
 for key in ['selected_providers','selected_provider_pins']:
  for a in data.get(key,[]):pins.setdefault(a['module'],[]).append(a)
 contexts.append({'role':label,'verification':str(vp),'sha256':sha(vp),'status':data['status'],'accepted_current_bytes_checked':True,'inherited_not_independent_rebuild':True})
 return data
check_context(pvp,'whole actual parent context')
supplement_checks=[]
for sv in cfg['supplement_verifications']:
 vp=pathlib.Path(sv['verification']);assert sha(vp)==sv['verification_sha256'];scope=pathlib.Path(sv['scope'])
 data=check_context(vp,'authorized absent suffix context; not automatically a mathematical supplier')
 for s in (scope/'source').glob('*.lean'):
  rel=s.name
  assert not any((p/rel).is_file() or (p/(s.stem+'.olean')).is_file() for p in parent_paths),('supplement shadows parent',s.stem)
 for a in data['accepted']:assert first(a['module'])==pathlib.Path(a['first_object'])
 supplement_checks.append({'scope':str(scope),'verification_sha256':sha(vp),'all_source_module_file_names_absent_in_whole_parent':True,'current_first_accepted_objects_match':True,'selected_only_if_actual_gate_provider':True})
# Actual inherited providers consumed by final producer closure, no extra census.
providers=[];libraries=[];primary=pathlib.Path('/Users/zeng/.codex/.chatgpt-projects/g-p-6ad1415d97d4819196422fe58fd19182/stable435')
selected=sorted(set(re.findall(r'^PROVIDER (\S+) ',log,re.M))-set(cfg['owned']))
for m in selected:
 o=first(m)
 if m.startswith(('Mathlib.','DifferentialGeometry.','Poincare4D.')):
  source_root=primary/('formal/.lake/packages/mathlib' if m.startswith('Mathlib.') else 'differential-geometry' if m.startswith('DifferentialGeometry.') else 'formal')
  s=source_root/(m.replace('.','/')+'.lean');assert s.is_file(),('missing actual primary library context source',m)
  libraries.append({'module':m,'current_primary_source':str(s),'source_sha256':sha(s),'actual_first_object':str(o),'object_sha256':sha(o),'limit':'Current primary source and inherited first object pinned independently. No fresh library compilation or historical source/object equivalence claimed.'});continue
 candidates=[]
 for a in pins.get(m,[]):
  q=a.get('source') or a.get('current_source')
  if q:candidates.append(pathlib.Path(q))
 scope=o.resolve().parent.parent;candidates += [scope/'source'/(m+'.lean'),scope/(m+'.lean')]
 row=None
 for s in dict.fromkeys(candidates):
  if s.is_file():
   row=bind(m,s,o)
   if row:break
 if row is None:
  for a in pins.get(m,[]):
   s=a.get('source') or a.get('current_source');oh=a.get('first_object')
   sh=a.get('source_sha256') or a.get('current_source_sha256')
   if s and oh and pathlib.Path(oh)==o and sha(s)==sh and sha(o)==a['object_sha256']:
    row={'module':m,'source':s,'source_sha256':sh,'first_object':str(o),'object_sha256':sha(o),'receipt':None,'warnings':None,'legacy_limits':['Inherited exact current source and first-object pin only; no matching historical source/object receipt and no fresh equivalence claim.',a.get('limit','Parent context boundary preserved.')],'rebuilt_by_this_scope':False};break
 assert row,('no genuine selected first-provider source/receipt/pin',m,str(o))
 row['provider_not_rebuilt_by_this_scope']=True;providers.append(row)
# Keep EVERY own attempt, including syntax/elaboration/name-qualification failures.
attempts=[]
for rp in sorted((r/'build').glob('*-*.json')):
 if not re.fullmatch(r'[A-Za-z][A-Za-z0-9_]*-[0-9]{3,}\.json',rp.name):continue
 d=read(rp);assert sha(d['source_snapshot'])==d['source_snapshot_sha256']==d['source_sha256']
 assert sha(d['log_path'])==d['log_sha256'] and d['wrapper_sha256']==sha(r/'environment/build.py')
 hist=historical_environment(rp,d,False)
 attempts.append({'receipt':str(rp),'sha256':sha(rp),'source_sha256':d['source_sha256'],'exit_code':d['exit_code'],'watchdog_reason':d.get('watchdog_reason'),'warnings':pathlib.Path(d['log_path']).read_text().count('warning:'),'source_changed_during_build':d['source_sha256']!=d['source_sha256_after'],'historical_environment':hist,'accepted_current':any(a['receipt']==str(rp) for a in owned)})
for m in cfg['owned']:
 code=(r/'source'/(m+'.lean')).read_text();code=re.sub(r'/\-.*?\-/','',code,flags=re.S);code=re.sub(r'--[^\n]*','',code);code=re.sub(r'#print axioms[^\n]*','',code);code=re.sub(r'"[^"]*"','',code)
 assert not re.search(r'\b(?:sorry|admit|sorryAx|axiom|unsafe|partial|implemented_by)\b',code)
v={'status':'AUTHOR_COMPILED_SOURCE_BOUND_STD3_FULL_ORIGINAL_SAME_CHI_E_EXPANDED_SPHERE_LEDGER_NOT_INDEPENDENT_REVIEW','task':cfg['task'],'at':datetime.datetime.now(datetime.timezone.utc).isoformat(),'accepted':owned,'owned':int(g[1]),'private':int(g[2]),'generated':int(g[3]),'actual_closure':int(g[4]),'suppliers':uses,'exact_targets':int(g[6]),'full_literals':int(g[7]),'standard_axioms':['propext','Classical.choice','Quot.sound'],'selected_providers':providers,'selected_library_context_pins':libraries,'inherited_context_packets':contexts,'parent_environment':str(parent_path),'parent_environment_sha256':sha(parent_path),'parent_manifest_sha256':sha(pm),'environment_sha256':sha(ep),'own_two_entire_parent_plus_only_four_authorized_absent_suffix_paths':True,'authorized_after_paths':cfg['explicit_after_parent_paths'],'supplement_module_absence_and_first_objects':supplement_checks,'aliases_unchanged':True,'driver_sha256':sha(r/'environment/build.py'),'lean_binary_sha256':sha(env['lean']),'watchdog':env['watchdog'],'raw_freeze_commit_root_reported':cfg['raw_freeze_commit_root_reported'],'raw_source_commit_root_reported':cfg['raw_source_commit_root_reported'],'raw_final_bindings':cfg['raws'],'current_source_inverse_checks':inverse,'actual_historical_metadata_exceptions_preserved':True,'accepted_old_raw_environment_only_task_id_differs':cfg['accepted_task_id_only_history'],'failed_first_family_scaffold_metadata_limits_preserved_not_accepted':True,'admin_metadata_correction_sha256':sha(r/'environment/ADMIN_METADATA_CORRECTION.md'),'attempts_preserved':attempts,'official_compiler_calls':len(attempts),'failed_attempts':sum(a['exit_code']!=0 for a in attempts),'guard_hits':sum(bool(a['watchdog_reason']) for a in attempts),'historical_warnings':sum(a['warnings'] for a in attempts),'full_original_only_T_hT_w_producer_proved':True,'all_same_F_g_witness_cap_d0_normalization_Gprime_chi_V_eta_e_r_retained':True,'same_old_ab_fixed_sphere_and_whole_expanded_OptionSum_ledger':True,'sigma_before_kappa_delta_and_inner_parameter_restriction_only':True,'actual_reserved_unit_not_assumed_inside_old_cut_r':True,'outer_successful_singleton_or_ledger_premise_added':False,'changed_cap_global_Ready_or_sphere_embedding_asserted':False,'native_sign_or_group_ring_or_Whitney_framing_zero_asserted':False,'whole_library_rebuilt':False,'independent_review_claimed':False,'original_theorem_complete':False,'Git_operations':False,'network_or_new_models':False,'binder_sha256':sha(r/'environment/verify_receipts.py'),'verification_config_sha256':sha(r/'environment/verification_config.json')}
(r/'VERIFICATION.json').write_text(json.dumps(v,ensure_ascii=False,indent=2)+'\n')
print('PASS STRICT9OWNED4RAW1FULLLITERAL_ACTUALCLOSURE_STD3_FULLPARENT4ABSENTSUFFIX_METADATA_HISTORY_EXACT_OLD_BODY_INVERSE')
print('OWN',len(owned),'ALL',v['owned'],'CLOSURE',v['actual_closure'],'SUPPLIERS',len(uses),'CALLS',len(attempts),'FAILED',v['failed_attempts'],'GUARDS',v['guard_hits'])
print('VERIFICATION',sha(r/'VERIFICATION.json'))
