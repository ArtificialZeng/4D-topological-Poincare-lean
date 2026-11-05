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
pv=json.loads(parentvp.read_text())
assert pv['environment_sha256']==sha(parent_path) and pv['masked_sphere_target_proved']
for a in pv['accepted']:
 assert sha(a['source'])==a['source_sha256'] and sha(a['first_object'])==a['object_sha256'] and sha(a['receipt'])==a['receipt_sha256']
pins={a['module']:a for a in pv['selected_providers']}
selected=sorted(set(re.findall(r'^PROVIDER (\S+) ',log,re.M))-set(cfg['owned']))
providers=[]
for m in selected:
 o=first(m);scope=o.resolve().parent.parent
 candidates=[]
 if m in pins:candidates.append(pathlib.Path(pins[m]['source']))
 candidates += [scope/'source'/(m+'.lean'),scope/(m+'.lean'),o.parent.parent/'source'/(m+'.lean')]
 row=None
 for src in dict.fromkeys(candidates):
  if src.is_file():
   row=receipt_matches(m,src,o)
   if row:break
 if row is None:
  a=pins.get(m);assert a,('no source-stable current first provider',m,str(o))
  src=pathlib.Path(a['source']);assert first(m)==pathlib.Path(a['first_object']) and sha(src)==a['source_sha256'] and sha(o)==a['object_sha256']
  row=dict(a);row['context_parent_pin_not_new_supplier_rebuild']=True
  row['legacy_limits']=a.get('legacy_limits',[])+['Inherited exact current first-provider context only; no fresh provider compilation by this scope.']
 row['provider_not_rebuilt_by_this_scope']=True
 if m=='MaskedTwoCapSphereMain':row['root_reported_parent_publication']=cfg['parent_root_reported_proof_commit']
 providers.append(row)
attempts=[]
for p in sorted((r/'build').glob('*-*.json')):
 if not re.fullmatch(r'[A-Za-z][A-Za-z0-9_]*-[0-9]{3,}\.json',p.name):continue
 d=json.loads(p.read_text());assert sha(d['source_snapshot'])==d['source_snapshot_sha256']==d['source_sha256']
 assert sha(d['log_path'])==d['log_sha256'] and sha(d['environment_snapshot'])==d['environment_sha256']
 assert d['wrapper_sha256']==sha(r/'environment/build.py')
 attempts.append({'receipt':str(p),'sha256':sha(p),'exit_code':d['exit_code'],'watchdog_reason':d.get('watchdog_reason'),'source_changed_during_build':d['source_sha256']!=d['source_sha256_after'],'accepted_current':any(x['receipt']==str(p) for x in owned)})
fp=r/'environment/RAW_FREEZE_EVIDENCE.json';assert sha(fp)==cfg['raw_freeze_evidence_sha256']
frozen=json.loads(fp.read_text())
for a in frozen['accepted']:
 assert sha(r/'source'/(a['module']+'.lean'))==a['source_sha256']
 assert sha(a['receipt'])==a['receipt_sha256'] and sha(r/'objects'/(a['module']+'.olean'))==a['object_sha256']
assert frozen['full_recursive_literal_Iff_rfl'] and frozen['all_three_raw_actual_zero_warning_std3']
# Recover the entire old family/normalization/Ready/Pair after ONLY the specified new tail replacement.
old=(r.parent/'actual_original_mixed_hit_application/source/OriginalMixedHitApplicationTarget.lean').read_text()
new=(r/'source/OriginalMaskedSphereTarget.lean').read_text()
newfam=(r/'source/OriginalMaskedSphereFamilyTarget.lean').read_text()
strip=lambda s:re.sub(r'\s+','',re.sub(r'/\-.*?\-/','',s,flags=re.S))
def definition(s,n):
 a=s.index('def '+n);rest=s[a:];m=re.search(r'\n(?:def |end Poincare4D\.)',rest)
 assert m;return rest[:m.start()].strip()
fam=definition(newfam,'protectedMixedHitSphereFamilyProperty').split(' ∧\n        ∀ (βCircle : Circle)',1)[0]
fam=fam.replace('def protectedMixedHitSphereFamilyProperty','def protectedMixedHitFamilyProperty',1).replace('(aOriginal : ℝ) (U : Set X)\n    (c : PartialDiffeomorph ICoord JFour (ℂ × ℂ) X ∞) (βMark : ℂ) : Prop :=','(aOriginal : ℝ) (U : Set X) : Prop :=',1)
fam=fam.replace('((let v0','(let v0',1)
assert fam.endswith('))');fam=fam[:-1]
assert strip(fam)==strip(definition(old,'protectedMixedHitFamilyProperty'))
norm=definition(new,'NormalizedRealizedWithProtectedSpheres').replace('NormalizedRealizedWithProtectedSpheres','NormalizedRealizedWithProtectedMixedHits',1).replace("protectedMixedHitSphereFamilyProperty cap g C P G' Q aOriginal U c β","protectedMixedHitFamilyProperty cap g C P G' Q aOriginal U")
assert strip(norm)==strip(definition(old,'NormalizedRealizedWithProtectedMixedHits'))
ready=definition(new,'OriginalMaskedSphereReady').replace('OriginalMaskedSphereReady','OriginalMixedHitReady',1).replace('NormalizedRealizedWithProtectedSpheres','NormalizedRealizedWithProtectedMixedHits')
assert strip(ready)==strip(definition(old,'OriginalMixedHitReady'))
pair=definition(new,'originalMaskedSpherePairTarget').replace('originalMaskedSpherePairTarget','originalMixedHitPairTarget',1).replace('OriginalMaskedSphereReady','OriginalMixedHitReady')
assert strip(pair)==strip(definition(old,'originalMixedHitPairTarget'))
literal=(r/'source/OriginalMaskedSphereLiteral.lean').read_text().split('def originalMaskedSpherePairLiteralTarget : Prop :=',1)[1].split('theorem originalMaskedSpherePair_contract_iff',1)[0].strip()
main=(r/'source/OriginalMaskedSphereMain.lean').read_text().split('theorem actual_original_masked_sphere_application_literal :',1)[1].split(' :=\n  originalMaskedSpherePair_contract_iff.mp actual_original_masked_sphere_application',1)[0].strip()
assert strip(literal)==strip(main)
for forbidden in ['OriginalImmersionWitness','OriginalMaskedSphereReady','NormalizedRealizedWithProtectedSpheres','protectedMixedHitSphereFamilyProperty','selectedMaskedSphereProperty']:
 assert forbidden not in literal
assert int(g[6])==5 and int(g[7])==1
assert len(re.findall(r'^SUPPLIED ',log,re.M))==5 and len(re.findall(r'^LITERAL ',log,re.M))==1
assert len(re.findall(r'^FORGET ',log,re.M))==1
# All genuine fresh mathematics remains in own source. No unsafe or placeholder escape.
for m in cfg['owned']:
 text=(r/'source'/(m+'.lean')).read_text()
 assert not re.search(r'\b(sorry|admit|sorryAx|unsafe)\b',text)
v={'status':'AUTHOR_COMPILED_SOURCE_BOUND_STD3_ORIGINAL_SAME_MASK_SPHERE_APPLICATION_NOT_INDEPENDENT_REVIEW','task':cfg['task'],'at':datetime.datetime.now(datetime.timezone.utc).isoformat(),'accepted':owned,'owned':int(g[1]),'private':int(g[2]),'generated':int(g[3]),'actual_closure':int(g[4]),'suppliers':uses,'exact_targets':int(g[6]),'literal_consumers':int(g[7]),'standard_axioms':['propext','Classical.choice','Quot.sound'],'selected_providers':providers,'parent_environment_sha256':sha(parent_path),'environment_sha256':sha(r/'environment/environment.json'),'own_two_plus_entire_parent_exact':True,'parent_verification':str(parentvp),'parent_verification_sha256':sha(parentvp),'inherited_parent_context_provenance_limits_only_not_new_suppliers':pv['parent_historical_provenance_limits_preserved'],'raw_freeze_commit_root_reported':cfg['raw_freeze_commit_root_reported'],'raw_source_sha256':cfg['raw_source_sha256'],'raw_freeze_evidence_sha256':sha(fp),'lean_binary':env['lean'],'lean_binary_sha256':sha(env['lean']),'watchdog':env['watchdog'],'attempts_preserved':attempts,'official_compiler_calls':len(attempts),'failed_attempts':sum(a['exit_code']!=0 for a in attempts),'guard_hits':sum(bool(a['watchdog_reason']) for a in attempts),'Git_operations_invoked':False,'whole_library_rebuilt':False,'independent_review_claimed':False,'full_recursive_literal_and_Main_exact':True,'exact_old_family_normalization_ready_pair_inverse':True,'full_original_application_proved':True,'outer_original_success_inputs_added':False,'same_chi_V_eta_e_all_old_fields_retained':True,'same_final_Gprime_and_universal_Circle_lift_safe':True,'arbitrary_valid_kappa_delta_then_one_ab_before_all_v_times':True,'eta_ball_restriction_without_enlargement':True,'true_joint_S_zero_samecap_twoLift_and_literal_tv_H':True,'old_callbacks_only_assigned_to_old_cap':True,'changed_cap_Ready_or_Injective_asserted':False,'whole_sphere_in_old_U_or_original_F_equal_sphere_asserted':False,'expanded_reserved_unit_in_old_cut_r_asserted':False,'residual_sign_assembly_or_Whitney_framing_zero_asserted':False,'original_theorem_complete':False,'binder_sha256':sha(r/'environment/verify_receipts.py'),'verification_config_sha256':sha(r/'environment/verification_config.json')}
(r/'VERIFICATION.json').write_text(json.dumps(v,ensure_ascii=False,indent=2)+'\n')
print('PASS STRICT_OWN2_ENTIRE_PARENT_ALL5RAW1FULLRECURSIVELITERAL_SAME_OLD_TUPLE_CHI_ETA_E_SOURCE_OBJECT_STD3_ACTUALCLOSURE')
print('OWN',len(owned),'ALL',v['owned'],'CLOSURE',v['actual_closure'],'SUPPLIERS',len(uses),'CALLS',len(attempts),'FAILED',v['failed_attempts'],'GUARDS',v['guard_hits'])
print('VERIFICATION',sha(r/'VERIFICATION.json'))
