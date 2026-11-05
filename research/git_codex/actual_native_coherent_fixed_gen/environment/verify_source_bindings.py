#!/usr/bin/env python3
"""Exact local source/receipt/first-provider binding. No compiler/Git/network/subprocess."""
import datetime,hashlib,json,pathlib,re
r=pathlib.Path(__file__).resolve().parent.parent
sha=lambda p:hashlib.sha256(pathlib.Path(p).read_bytes()).hexdigest()
read=lambda p:json.loads(pathlib.Path(p).read_text())
env=read(r/'environment/environment.json');base=read(r/'environment/BASELINE.json')
parent=read(r/'environment/parent_environment.json');paths=[pathlib.Path(p) for p in env['LEAN_PATH'].split(':')]
assert sha(base['parent_environment'])==sha(r/'environment/parent_environment.json')==base['parent_environment_sha256']
assert sha(pathlib.Path(base['parent_environment']).parent.parent/'VERIFICATION.json')==base['parent_verification_sha256']
assert env['LEAN_PATH'].split(':')==[str(r/'objects'),str(r/'source')]+parent['LEAN_PATH'].split(':')+base['explicit_suffix']
assert read(r/'environment/raw_parent_environment.json')['LEAN_PATH'].split(':')==[str(r/'objects'),str(r/'source')]+parent['LEAN_PATH'].split(':')
for row in base['normalized_scope_objects_absent_before']:
 assert not any((pathlib.Path(p)/(row['module']+'.olean')).is_file() for p in parent['LEAN_PATH'].split(':'))
 assert sha(row['object'])==row['object_sha256']
assert env['watchdog']==parent['watchdog'] and env['explicit_module_aliases']==parent['explicit_module_aliases']
assert env['watchdog']['timeout_seconds']==240 and env['watchdog']['rss_limit_bytes']==8589934592
assert sha(r/'environment/build.py')==base['official_driver_sha256']=='cc8227c4866850cc34fb638246c831ed4f67434ffff170114c96ed60c1aca557'
assert sha(r/'environment/environment.json')=='c6339b0b75c05f31122ff8afbfa86e4d8f77dd12d7002f3fa0333989ccff3312'
assert sha(r/'source/NativeCoherentFixedGenTarget.lean')=='f495a28558b6095e8d09bf7033d1ac5d5315fc7c9c397fa48a6b923389e0d343'
assert sha(r/'objects/NativeCoherentFixedGenTarget.olean')=='9caef576f4b82c104f0a512b2db9b31bd10d46dfdbd875c373f3f8771f870232'
def first(m,ps=paths):
 f=m.replace('.','/')+'.olean'
 return next(p/f for p in ps if (p/f).is_file())
def bound(m,s,o,own=False):
 scope=s.parent.parent;found=[]
 for p in (scope/'build').glob(m+'-*.json'):
  d=read(p)
  if d['exit_code']==0 and d['source_sha256']==sha(s) and d.get('olean_sha256')==sha(o):found.append((p,d))
 assert found,('missing exact successful source/object receipt',m,str(s),str(o))
 p,d=max(found,key=lambda x:x[0].name)
 assert d['source_sha256']==d['source_sha256_after']==d['source_snapshot_sha256']==sha(d['source_snapshot'])==sha(s)
 assert sha(d['log_path'])==d['log_sha256'] and sha(d['environment_snapshot'])==d['environment_sha256']==d['environment_sha256_after']
 assert d['raw_exit_code']==0 and not d['watchdog_reason'] and '-DmaxHeartbeats=8000000' in d['command']
 log=pathlib.Path(d['log_path']).read_text();warnings=len(re.findall(r'(?m)^.*\.lean:\d+:\d+: warning:',log))
 assert not re.search(r'error:|sorryAx',log)
 if own:
  assert warnings==0 and d['environment_sha256']==sha(r/'environment/environment.json')
  assert d['wrapper_sha256']==sha(r/'environment/build.py')
 return dict(module=m,source=str(s),source_sha256=sha(s),first_object=str(o),object_sha256=sha(o),receipt=str(p),receipt_sha256=sha(p),source_snapshot=d['source_snapshot'],log=d['log_path'],log_sha256=d['log_sha256'],environment_snapshot=d['environment_snapshot'],environment_sha256=d['environment_sha256'],driver_sha256=d['wrapper_sha256'],warnings=warnings,provider_rebuilt=False if not own else None)
owned=sorted(p.stem for p in (r/'source').glob('*.lean'));accepted=[]
for m in owned:
 s=r/'source'/(m+'.lean');o=first(m)
 assert o==r/'objects'/(m+'.olean') and not any((p/(m+'.olean')).is_file() for p in paths[2:]),('own module collision',m)
 accepted.append(bound(m,s,o,True))
for row in base['actual_baseline_pins']:
 for pk,hk in [('source','source_sha256'),('first_object','object_sha256'),('receipt','receipt_sha256'),('log','log_sha256')]:assert sha(row[pk])==row[hk]
 assert first(row['module'])==pathlib.Path(row['first_object'])
gate=next(x for x in accepted if x['module']=='AuditNativeCoherentFixedGen');glog=pathlib.Path(gate['log']).read_text()
g=re.search(r'ALL (\d+) private (\d+) generated (\d+) CLOSURE (\d+) SUPPLIERS (\d+) EXACT_TARGETS (\d+) LITERALS (\d+) FORGETS (\d+) STD3',glog);assert g
assert int(g[6])==int(g[7])==2 and int(g[8])==3
assert len(re.findall(r'^FORGET ',glog,re.M))==3
assert len(re.findall(r'^SUPPLIED ',glog,re.M))==len(re.findall(r'^LITERAL ',glog,re.M))==2
uses=re.findall(r'^USES (.+)$',glog,re.M);assert len(set(uses))==len(uses)==int(g[5])
markers=['ENTIRE_OLD_COHERENT_COLUMN_SUM_SAME_OLD_ROW_COLUMN_UNITS_SEPARATE_ROW_CALIBRATION_AFTER_ANY_FIXED_TARGET_BEFORE_ALL_COLUMNS_NORMALS_FINSUPP','EXACT_EXISTING_FIXED_TARGET_GENERATOR_TWO_REAL_PRIMITIVES_TRUE_RELATIVE_VALUES_AND_FULL_SUM_NO_PHYSICAL_ORIGINAL_TUBE_FAMILY_ZERO_UNIT_FRAME_DET_CASSON_CANCELLATION_OR_FULL_THEOREM']
assert all(x in glog for x in markers)
allowed={'Lean.Name.anonymous','Lean.Name.str','Nat.repr','List.attachWith','Array.foldlM'}
runtime=[dict(constant=a,implementation=b) for a,b in re.findall(r'^INHERITED_CORE_IMPLEMENTATION (\S+) (\S+)$',glog,re.M)]
assert all(x['constant'] in allowed for x in runtime)
audit=(r/'source/AuditNativeCoherentFixedGen.lean').read_text()
assert 'if ci.isUnsafe || ci.isPartial then' in audit
assert 'unless coreRuntime.contains n do throwError "Replaced mathematical closure {n} {imp}"' in audit
assert all('`'+n in audit for n in allowed)
providers=[];libraries=[]
primary=pathlib.Path('/Users/zeng/.codex/.chatgpt-projects/g-p-6ad1415d97d4819196422fe58fd19182/stable435')
for m in sorted(set(re.findall(r'^PROVIDER (\S+) ',glog,re.M))-set(owned)):
 o=first(m)
 if m.startswith(('DifferentialGeometry.','Mathlib.')):
  src=primary/('differential-geometry' if m.startswith('DifferentialGeometry.') else 'formal/.lake/packages/mathlib')/(m.replace('.','/')+'.lean')
  assert src.is_file()
  libraries.append(dict(module=m,primary_source=str(src),source_sha256=sha(src),first_object=str(o),object_sha256=sha(o),fresh_library_rebuild=False,historical_source_object_identity_claimed=False,limitation='Current primary source and actual inherited first object independently pinned; no fresh library rebuild or historical source/object equivalence inferred.'))
 else:
  candidates=[o.resolve().parent.parent/'source'/(m+'.lean'),o.resolve().parent.parent/(m+'.lean')]
  s=next((x for x in candidates if x.is_file()),None);assert s is not None,('missing primary provider source',m,str(o))
  row=bound(m,s,o)
  if m.startswith('NormalizedDiskRead'):row['published_proof_root_reported']=base['normalized_provider_proof_root_reported']
  elif m.startswith('NativeCoherentFamily'):row['published_proof_root_reported']=base['parent_proof_root_reported']
  else:row['lastsourceGit_limit']='No new Git operation; exact current source/object/receipt bound; Root manages publication provenance.'
  providers.append(row)
aliases=[]
for m in sorted({'NativeInteriorCharts','CapPairingCompletionCharts'}|set(env['explicit_module_aliases'])):
 o=first(m);assert first(m,[pathlib.Path(p) for p in parent['LEAN_PATH'].split(':')])==o
 aliases.append(dict(module=m,first_object=str(o),object_sha256=sha(o),rebuilt=False))
raw=(r/'source/NativeCoherentFixedGenTarget.lean').read_text();main=(r/'source/NativeCoherentFixedGenMain.lean').read_text()
norm=lambda x:re.sub(r'\s+','',x)
reuse=read(r/'environment/OLD_BODY_REUSE.json')
assert sha(reuse['original_source'])==reuse['original_source_sha256']
old=pathlib.Path(reuse['original_source']).read_text()
oldbody=old.split('def nativeCoherentFamilyColumnSumTarget : Prop :=\n',1)[1].split('\n\nend ',1)[0].rstrip()
assert oldbody==reuse['original_body'] and hashlib.sha256(oldbody.encode()).hexdigest()==reuse['original_body_sha256']
wrapped=oldbody.replace(reuse['old_last_forall_wrapper_needle'],'      (∀ (Y : Type)',1)+')'
assert hashlib.sha256(wrapped.encode()).hexdigest()==reuse['wrapped_old_body_sha256']
body=raw.split('def nativeCoherentFixedGenTarget : Prop :=\n',1)[1].split('\n\n/-- Same entire',1)[0]
body2=raw.split('def nativeCoherentFixedGenColumnSumTarget : Prop :=\n',1)[1].split('\n\nend ',1)[0]
assert body==wrapped+reuse['calibration_tail']
assert body2==body.replace(reuse['point_forall_wrapper_needle'],'          (∀ (i : I) (j : J)',1)+')'+reuse['fixed_sum_tail']
assert hashlib.sha256(reuse['calibration_tail'].encode()).hexdigest()==reuse['calibration_tail_sha256']
assert hashlib.sha256(reuse['fixed_sum_tail'].encode()).hexdigest()==reuse['fixed_sum_tail_sha256']
records=[]
for target,producer,endmark in [('nativeCoherentFixedGenTarget','actual_native_coherent_fixed_gen','\n\n/-- Same entire'),('nativeCoherentFixedGenColumnSumTarget','actual_native_coherent_fixed_gen_column_sum','\n\nend ')]:
 rt=raw.split('def '+target+' : Prop :=\n',1)[1].split(endmark,1)[0].rstrip()
 lit=main.split('theorem '+producer+'_literal :\n',1)[1].split(' := '+producer,1)[0].rstrip()
 assert norm(rt)==norm(lit),('complete literal changed',target)
 records.append(dict(target=target,literal=producer+'_literal',entire_target_body_whitespace_only_match=True,normalized_characters=len(norm(rt))))
# The actual old units remain exactly the names/scopes from oldbody; calibration
# is an additional function chosen only after eY and before ALL new entries.
assert reuse['calibration_tail'].startswith(' ∧\n      ∀ (eY : ∀ i,')
assert reuse['calibration_tail'].index('∃ rowCalibration')<reuse['calibration_tail'].index('∀ (i : I) (j : J)')
assert '((rowUnit i*rowCalibration i)*columnUnit j)' in body
assert '((rowUnit i*rowCalibration i)*' in body2
assert 'ActualAllStrataLocalTwoPair.targetGenerator' in body and 'ActualAllStrataLocalTwoPair.targetGenerator' in body2
assert 'Bijective' not in reuse['calibration_tail'] and 'Nonempty' not in reuse['calibration_tail'] and 'Fintype' not in body2
for p in (r/'source').glob('*.lean'):
 assert not re.search(r'(?m)^\s*(?:def|axiom)\s+targetGenerator\b',p.read_text()),'no new favorable generator'
cal=(r/'source/NativePrimitiveCalibration.lean').read_text()
for x in ['primitive_generators_calibration','hG.surjective g','hg.surjective G','Int.eq_one_or_neg_one_of_mul_eq_one','integralAbsoluteToRelativeIsoOfContractible 0 targetPoint','target_canonical_sphere_primitive eT eY','ActualAllStrataLocalTwoPair.targetGenerator_primitive']:
 assert x in cal
core=(r/'source/NativeCoherentFixedGenCore.lean').read_text()
assert core.count('actual_native_coherent_family_column_sum X oX I J r s hr hs O Q T S eT eS')==1
assert '⟨rowUnit,columnUnit,hrow,hcolumn,hlocal,hdegree,hread,hsum,?_⟩' in core
assert core.index('intro eY')<core.index('choose rowCalibration')<core.index('intro i j a b')
assert 'fun i : I => actual_row_calibration (eT i) (eY i)' in core
sumcore=(r/'source/NativeCoherentFixedGenColumnSumCore.lean').read_text()
assert sumcore.index('obtain ⟨rowCalibration')<sumcore.index('intro i x a b')
assert 'have hv := hsum (OnePoint OpenCore) eY i x a b' in sumcore
assert 'induction' not in sumcore and 'Finset.induction_on' not in sumcore
assert 'map_zsmul' in core and 'map_zsmul' in sumcore
pv=read(pathlib.Path(base['parent_environment']).parent.parent/'VERIFICATION.json')
legacy=pv.get('inherited_parent_verification',{})
if legacy:
 assert sha(legacy['path'])==legacy['sha256']
legacy_context_limits=legacy.get('legacy_context_limits',[])
attempts=[]
for p in sorted((r/'build').glob('*-*.json')):
 if not re.fullmatch(r'[A-Za-z][A-Za-z0-9_]*-[0-9]{3,}\.json',p.name):continue
 d=read(p);log=pathlib.Path(d['log_path']).read_text()
 assert sha(d['source_snapshot'])==d['source_snapshot_sha256']==d['source_sha256']==d['source_sha256_after']
 assert sha(d['log_path'])==d['log_sha256']
 assert sha(d['environment_snapshot'])==d['environment_sha256']==d['environment_sha256_after']==sha(r/'environment/environment.json')
 assert d['wrapper_sha256']==sha(r/'environment/build.py')
 attempts.append(dict(receipt=str(p),receipt_sha256=sha(p),exit_code=d['exit_code'],watchdog_reason=d['watchdog_reason'],warning_count=len(re.findall(r'(?m)^.*\.lean:\d+:\d+: warning:',log)),heartbeat_timeout_diagnostics=len(re.findall('maximum number of heartbeats',log)),accepted_current=any(x['receipt']==str(p) for x in accepted)))
v=dict(status='ACTUAL_COHERENT_FIXED_GEN_POINT_AND_FULL_SUM_SOURCE_BOUND_STD3',task='CX-NATIVE-COHERENT-FIXED-GEN-20261105',at=datetime.datetime.now(datetime.timezone.utc).isoformat(),accepted=accepted,owned=int(g[1]),private=int(g[2]),generated=int(g[3]),actual_closure=int(g[4]),suppliers=uses,exact_targets=2,full_literals=2,complete_forgets=3,standard_axioms=['propext','Classical.choice','Quot.sound'],inherited_runtime_whitelist=sorted(allowed),actual_runtime_mappings=runtime,selected_providers=providers,selected_library_pins=libraries,alias_pins=aliases,parent_baseline=base,parent_environment_sha256=sha(r/'environment/parent_environment.json'),environment_sha256=sha(r/'environment/environment.json'),driver_sha256=sha(r/'environment/build.py'),lean_binary_sha256=sha(env['lean']),raw_freeze_root_reported='a89eea6ae14b3adfbef0f31f433d36909c2a67b2',raw_source_sha256=sha(r/'source/NativeCoherentFixedGenTarget.lean'),watchdog=env['watchdog'],official_compiler_calls=len(attempts),failed_attempts=sum(x['exit_code']!=0 for x in attempts),guard_hits=sum(bool(x['watchdog_reason']) for x in attempts),heartbeat_limited_attempts=sum(x['heartbeat_timeout_diagnostics']>0 for x in attempts),attempts_preserved=attempts,full_literals_source_match=records,entire_old_body_retention=dict(source=reuse['original_source'],source_sha256=reuse['original_source_sha256'],old_body_sha256=reuse['original_body_sha256'],restored_by_removing_only_recorded_parenthesis_wrappers_and_appended_tails=True,no_broad_whitespace_normalization_of_old_body=True,old_row_column_units_unchanged=True),quantifier_order=dict(old_units_before_all_ANY_target_data=True,separate_calibration_after_fixed_target_eY=True,same_row_calibration_before_all_columns_normals_Finsupp_vectors=True,calibration_not_chosen_from_entries=True),two_real_primitive_producers=dict(transported_relative_canonical='actual singleton absoluteToRelative iso plus target_canonical_sphere_primitive',fixed_GEN='ActualAllStrataLocalTwoPair.targetGenerator_primitive',fixed_GEN_definition='Exact preexisting NormalizedDiskReadGeometry.targetGenerator',no_final_primitive_or_desired_GEN_value_input=True),source_semantics_hooks=dict(old_public_column_sum_producer_called=True,old_full_body_and_units_returned=True,new_relative_scalar='((oldRow*separateCalibration)*oldColumn)*forwardNativeDegree',full_sum_reuses_old_hsum_through_AR_linearity=True,no_sum_reproof_or_new_generator=True,note='Exact mechanical source hooks plus Kernel-checked producers/literals/three complete forgets; computational source validation, not independent mathematical review.'),inherited_legacy_context=dict(parent_verification=legacy,limits_preserved=legacy_context_limits,note='Inherited context only; six TransverseParallelSlices legacy limits are not converted into a fresh source/object rebuild or new selected-provider acceptance. Ancestor counters are not merged.'),whole_parent_preserved=True,explicit_only_normalized_scope_suffix=base['explicit_suffix'],Git_operations=False,new_models=False,whole_library_rebuild=False,independent_review_claimed=False,original_theorem_complete=False,scope_boundary='Generic actual coherent tube-family relative fixed-GEN point values and full finite-support sums, with separate row calibration and original old units/body unchanged. Physical original tube-family realization/matrix application, actual zero/unit/invertibility/framing/DET/Casson/cancellation/SAMEW/full theorem are separate and not claimed.',source_binder=dict(file=str(pathlib.Path(__file__).resolve()),sha256=sha(__file__),operations='No subprocess/compiler/Git/network; validates exact sources/objects/receipts/logs/snapshots/env/driver, only permitted normalized provider suffix, complete old body and quantifier order, complete literals and actual inherited first providers; writes own verification only.'))
(r/'VERIFICATION.json').write_text(json.dumps(v,indent=2)+'\n')
print(json.dumps({k:v[k] for k in ['status','owned','private','generated','actual_closure','official_compiler_calls','failed_attempts','guard_hits']},indent=2))
