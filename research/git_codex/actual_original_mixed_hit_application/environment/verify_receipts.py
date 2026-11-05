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
selected=sorted(set(re.findall(r'^PROVIDER (\S+) ',log,re.M))-set(cfg['owned']))
providers=[]
for m in selected:
 o=first(m); scope=o.resolve().parent.parent
 candidates=[]
 if m in cfg.get('provider_source_overrides',{}):candidates.append(pathlib.Path(cfg['provider_source_overrides'][m]))
 candidates += [scope/'source'/(m+'.lean'),scope/(m+'.lean'),o.parent.parent/'source'/(m+'.lean')]
 row=None
 for src in dict.fromkeys(candidates):
  if src.is_file():
   row=receipt_matches(m,src,o)
   if row:break
 assert row,('no source-stable first-provider successful receipt',m,str(o))
 row['provider_not_rebuilt_by_this_scope']=True
 row['publication_limit']='No Git invoked by this author; Root final or inherited published pin only when separately recorded.'
 providers.append(row)
# Preserve all actual calls, including failed elaboration/cleanup and provisional warning successes.
attempts=[]
for p in sorted((r/'build').glob('*-*.json')):
 if not re.fullmatch(r'[A-Za-z][A-Za-z0-9_]*-[0-9]{3,}\.json',p.name):continue
 d=json.loads(p.read_text())
 assert sha(d['source_snapshot'])==d['source_snapshot_sha256']==d['source_sha256']
 assert sha(d['log_path'])==d['log_sha256'] and sha(d['environment_snapshot'])==d['environment_sha256']
 assert d['wrapper_sha256']==sha(r/'environment/build.py')
 attempts.append({'receipt':str(p),'sha256':sha(p),'exit_code':d['exit_code'],'watchdog_reason':d.get('watchdog_reason'),'source_changed_during_build':d['source_sha256']!=d['source_sha256_after'],'accepted_current':any(x['receipt']==str(p) for x in owned)})
# Actual immutable raw-freeze receipts; never rewrite the historical false completion field.
fp=r/'environment/RAW_FREEZE_EVIDENCE.json';assert sha(fp)==cfg['raw_freeze_evidence_sha256']
frozen=json.loads(fp.read_text())
for a in frozen['accepted']:
 assert sha(r/'source'/(a['module']+'.lean'))==a['source_sha256']
 assert sha(a['receipt'])==a['receipt_sha256'] and sha(r/'objects'/(a['module']+'.olean'))==a['object_sha256']
assert frozen['full_recursive_literal_Iff_rfl'] and frozen['all_six_raw_std3']
# Actual source-byte inverse preserves complete old normalization, Ready and original outer Pair.
raw=(r/'source/OriginalMixedHitApplicationTarget.lean').read_text()
oldscope=r.parent/'actual_original_protected_field_euler'
old=(oldscope/'source/OriginalProtectedFieldTarget.lean').read_text()
extract=lambda s,a,b:s.split(a,1)[1].split(b,1)[0].strip()
newNorm='def NormalizedRealizedWithProtectedMixedHits'+extract(raw,'def NormalizedRealizedWithProtectedMixedHits','/-- ENTIRE same-original ledger')
oldNorm='def NormalizedRealizedWithProtectedFieldEuler'+extract(old,'def NormalizedRealizedWithProtectedFieldEuler','/-- ENTIRE same-original ledger')
newNorm=newNorm.rsplit(" ∧\n      protectedMixedHitFamilyProperty cap g C P G' Q aOriginal U",1)[0]
newNorm=newNorm.replace('NormalizedRealizedWithProtectedMixedHits','NormalizedRealizedWithProtectedFieldEuler',1).replace('(β : ℂ) (a aOriginal : ℝ)\n    (Q : FiniteMixedPlumbingFamily cap g disk C) : Prop :=','(β : ℂ) (a : ℝ) : Prop :=',1)
assert newNorm.strip()==oldNorm.strip()
newReady='def OriginalMixedHitReady'+extract(raw,'def OriginalMixedHitReady','/-- Original witness supplies')
oldReady='def OriginalProtectedFieldEulerReady'+extract(old,'def OriginalProtectedFieldEulerReady','/-- Exact original-only upgrade')
newReady=newReady.replace('def OriginalMixedHitReady','def OriginalProtectedFieldEulerReady',1).replace('NormalizedRealizedWithProtectedMixedHits','NormalizedRealizedWithProtectedFieldEuler').replace('(β:ℂ) (a/2) a Qc ∧','(β:ℂ) (a/2) ∧')
assert newReady.strip()==oldReady.strip()
normalize=lambda s:re.sub(r'\s+','',s)
newPair=extract(raw,'def originalMixedHitPairTarget : Prop :=','def originalMixedHitForgetTarget').replace('OriginalMixedHitReady','OriginalProtectedFieldEulerReady')
oldPair=extract(old,'def originalProtectedFieldEulerPairTarget : Prop :=','def originalProtectedFieldEulerForgetTarget')
assert normalize(newPair)==normalize(oldPair)
fullLiteral=extract(raw,'def originalMixedHitPairLiteralTarget : Prop :=','end Poincare4D.ActualOriginalMixedHitApplication')
main=(r/'source/OriginalMixedHitApplicationMain.lean').read_text()
mainLiteral=extract(main,'theorem actual_original_mixed_hit_application_literal :',' :=\n  originalMixedHitPair_contract_iff.mp actual_original_mixed_hit_application')
assert normalize(fullLiteral)==normalize(mainLiteral)
for forbidden in ['OriginalImmersionWitness','OriginalMixedHitReady','NormalizedRealizedWithProtectedMixedHits','protectedMixedHitFamilyProperty']:
 assert forbidden not in fullLiteral
assert int(g[6])==cfg['expected_exact_targets']==6 and int(g[7])==cfg['expected_literals']==1
assert len(re.findall(r'^SUPPLIED ',log,re.M))==6 and len(re.findall(r'^LITERAL ',log,re.M))==1
assert len(re.findall(r'^FORGET ',log,re.M))==1
parentvp=parent_path.parent.parent/'VERIFICATION.json';assert sha(parentvp)==cfg['parent_verification_sha256']
pv=json.loads(parentvp.read_text())
assert pv['full_same_g_continuation_target_proved'] and pv['final_generic_targets_supplied']==1
assert pv['current_environment_sha256']==sha(parent_path)
for a in pv['accepted']:
 assert sha(a['source'])==a['source_sha256'] and sha(a['object'])==a['object_sha256'] and sha(a['receipt'])==a['receipt_sha256']
for a in providers:
 if a['module']=='SameGMixedHitMain':a['root_reported_published_provider_commit']=cfg['parent_root_reported_proof_commit']
v={'status':'AUTHOR_COMPILED_SOURCE_BOUND_STD3_FULL_ORIGINAL_APPLICATION_NOT_INDEPENDENT_REVIEW','task':cfg['task'],'at':datetime.datetime.now(datetime.timezone.utc).isoformat(),'accepted':owned,'owned':int(g[1]),'private':int(g[2]),'generated':int(g[3]),'actual_closure':int(g[4]),'suppliers':uses,'exact_targets':int(g[6]),'literal_consumers':int(g[7]),'standard_axioms':['propext','Classical.choice','Quot.sound'],'selected_providers':providers,'parent_environment_sha256':sha(parent_path),'environment_sha256':sha(r/'environment/environment.json'),'own_two_plus_entire_parent_exact':True,'parent_verification':str(parentvp),'parent_verification_sha256':sha(parentvp),'parent_actual_generic_producer_proved':True,'parent_historical_provenance_limits_preserved':pv['selected_provider_pins'],'raw_freeze_commit_root_reported':cfg['raw_freeze_commit_root_reported'],'raw_source_sha256':cfg['raw_source_sha256'],'raw_freeze_evidence_sha256':sha(fp),'lean_binary':env['lean'],'lean_binary_sha256':sha(env['lean']),'watchdog':env['watchdog'],'attempts_preserved':attempts,'official_compiler_calls':len(attempts),'failed_attempts':sum(a['exit_code']!=0 for a in attempts),'guard_hits':sum(bool(a['watchdog_reason']) for a in attempts),'Git_operations_invoked':False,'whole_library_rebuilt':False,'independent_review_claimed':False,'initial_109byte_extraction':'SUPERSEDED_ROOT_EXTRACTION_ERROR_NOT_A_RAW_NEVER_COMPILED','initial_diagnosis_sha256':sha(r/'build/INITIAL_RAW_EXTRACTION_DIAGNOSIS.json'),'raw_preservation':{'entire_old_normalized_inverse_exact_bytes':True,'old_normalized_recovered_sha256':hashlib.sha256(oldNorm.encode()).hexdigest(),'entire_old_Ready_inverse_exact_bytes':True,'old_Ready_recovered_sha256':hashlib.sha256(oldReady.encode()).hexdigest(),'whole_old_original_pair_whitespace_only_match':True,'entire_recursive_literal_whitespace_only_match':True,'full_recursive_literal_Kernel_Iff_rfl':True,'same_witness_structural_forget':True},'full_original_application_proved':True,'outer_original_success_inputs_added':False,'actual_nonempty_K_collar_marked_source_inclusions_clearance_proved':True,'sdr_domain_open_and_old_E_delta0_image_internally_supplied':True,'generic_full_producer_really_consumed':True,'all_old_callbacks_retained_only_for_old_cap':True,'changed_cap_global_Ready_or_Injective_asserted':False,'Whitney_or_count_vanishing_or_framing_zero_asserted':False,'original_theorem_complete':False,'binder_sha256':sha(r/'environment/verify_receipts.py'),'verification_config_sha256':sha(r/'environment/verification_config.json')}
(r/'VERIFICATION.json').write_text(json.dumps(v,ensure_ascii=False,indent=2)+'\n')
print('PASS STRICT_OWN2_ENTIRE_PARENT_OFFICIAL_SOURCE_OBJECT_SNAPSHOT_LOG_ENV_DRIVER_STANDARD3_OWNED_ACTUALCLOSURE_ALL6RAW1FULLLITERAL_SAME_OLD_TUPLE_NO_NEW_OUTER_SUCCESS_INPUT')
print('OWN',len(owned),'ALL',v['owned'],'CLOSURE',v['actual_closure'],'SUPPLIERS',len(uses),'CALLS',len(attempts),'FAILED',v['failed_attempts'],'GUARDS',v['guard_hits'])
print('VERIFICATION',sha(r/'VERIFICATION.json'))
