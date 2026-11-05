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
assert env['LEAN_PATH'].split(':')==[str(r/'objects'),str(r/'source')]+parent['LEAN_PATH'].split(':')
assert env['watchdog']==parent['watchdog'] and env['explicit_module_aliases']==parent['explicit_module_aliases']
assert env['watchdog']['timeout_seconds']==240 and env['watchdog']['rss_limit_bytes']==8589934592
assert sha(r/'environment/build.py')==base['official_driver_sha256']=='cc8227c4866850cc34fb638246c831ed4f67434ffff170114c96ed60c1aca557'
assert sha(r/'environment/environment.json')=='b9a6d57530ff04a47a75ffac7e4b99a11873dbeb2cf5268c86042de6a1c37b30'
assert sha(r/'source/ColevelThreeNativeColumnTarget.lean')=='1958cac2a6bb8b5e203926ea8c5d8900d0fbe971c4d0c7dc459801b97264bb12'
assert sha(r/'objects/ColevelThreeNativeColumnTarget.olean')=='1c2920f44c5f16d1ce985080d5300eefcf8876f6a140bf887e843c4d60eb0018'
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
gate=next(x for x in accepted if x['module']=='AuditColevelThreeNativeColumn');glog=pathlib.Path(gate['log']).read_text()
g=re.search(r'ALL (\d+) private (\d+) generated (\d+) CLOSURE (\d+) SUPPLIERS (\d+) EXACT_TARGETS (\d+) LITERALS (\d+) STD3',glog);assert g
assert int(g[6])==int(g[7])==2
assert len(re.findall(r'^SUPPLIED ',glog,re.M))==len(re.findall(r'^LITERAL ',glog,re.M))==2
uses=re.findall(r'^USES (.+)$',glog,re.M);assert len(set(uses))==len(uses)==int(g[5])
markers=['SAME_A_INTERIOR_C3_COLUMN_ENTIRE_OLD_NATIVE_PACKET_ACTUAL_WHOLE3_CAST_POINT_ID_AND_TRUE_OLD_NATIVE_LES_NO_SUCCESS_INPUT','COLUMN_AND_ENTIRE_OLD_PROPERTY_FORGET_ONLY_NO_WHOLE_OLD_GENERIC_T_RAW_EXPANSION_BOUNDARY_MATRIX_VANISHING_UNIT_WHITNEY_DET_CASSON_CANCELLATION_OR_FULL_THEOREM']
assert all(x in glog for x in markers)
allowed={'Lean.Name.anonymous','Lean.Name.str','Nat.repr','List.attachWith','Array.foldlM'}
runtime=[dict(constant=a,implementation=b) for a,b in re.findall(r'^INHERITED_CORE_IMPLEMENTATION (\S+) (\S+)$',glog,re.M)]
assert all(x['constant'] in allowed for x in runtime)
audit=(r/'source/AuditColevelThreeNativeColumn.lean').read_text()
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
  if m=='ColevelThreeBasisTarget':row['published_proof_root_reported']=base['parent_proof_root_reported']
  else:row['lastsourceGit_limit']='No new Git operation; exact actual source/object/receipt pinned; Root manages publication provenance.'
  providers.append(row)
aliases=[]
for m in sorted({'NativeInteriorCharts','CapPairingCompletionCharts'}|set(env['explicit_module_aliases'])):
 o=first(m);assert first(m,[pathlib.Path(p) for p in parent['LEAN_PATH'].split(':')])==o
 aliases.append(dict(module=m,first_object=str(o),object_sha256=sha(o),rebuilt=False))
raw=(r/'source/ColevelThreeNativeColumnTarget.lean').read_text();main=(r/'source/ColevelThreeNativeColumnMain.lean').read_text()
norm=lambda x:re.sub(r'\s+','',x)
reuse=read(r/'environment/OLD_PROPERTY_REUSE.json')
assert sha(reuse['original_source'])==reuse['original_source_sha256']
old=pathlib.Path(reuse['original_source']).read_text()
oldbody=old.split('def nativeThreeBoundaryProperty',1)[1].split(' : Prop :=\n',1)[1].split('\n\n/-- Fixed actual',1)[0]
assert hashlib.sha256(oldbody.encode()).hexdigest()==reuse['old_body_sha256']
sp=re.sub(r'\bT\b','A.cut',oldbody);sp=re.sub(r'\bY\b','upperCarrier F A',sp)
assert hashlib.sha256(sp.encode()).hexdigest()==reuse['specialized_old_body_sha256']
assert hashlib.sha256(reuse['appended_tail'].encode()).hexdigest()==reuse['appended_tail_sha256']
prop=raw.split('def colevelThreeNativeColumnProperty',1)[1].split(' : Prop :=\n',1)[1].split('\n\n/-- Actual original',1)[0]
assert prop==sp+reuse['appended_tail'],'entire old property must match BYTE FOR BYTE after only specified T/Y substitutions and tail append'
records=[]
args='F A a hg p h₃ lo hi R hband B t ht'
for target,producer,needle,expansion in [('colevelThreeNativeColumnTarget','actual_colevel_three_native_column','    colevelThreeNativeColumnProperty '+args,prop),('colevelThreeNativeColumnForgetTarget','actual_colevel_three_native_column_forget','      nativeThreeBoundaryProperty F A.cut a hg p h₃ lo hi R hband B t ht',sp)]:
 rt=raw.split('def '+target+' : Prop :=\n',1)[1].split('\n\n',1)[0].rstrip()
 assert rt.count(needle)==1
 expected=rt.replace(needle,expansion)
 lit=main.split('theorem '+producer+'_literal :\n',1)[1].split(' := '+producer,1)[0].rstrip()
 assert norm(expected)==norm(lit),('complete output body literal changed',target)
 records.append(dict(target=target,literal=producer+'_literal',complete_output_body_inlined=True,full_prefix_and_body_whitespace_only_match=True,normalized_characters=len(norm(expected))))
prod=raw.split('def colevelThreeNativeColumnTarget : Prop :=\n',1)[1].split('\n\n',1)[0]
assert prod.count('colevelThreeNativeColumnProperty')==1
assert 'nativeThreeBoundaryProperty' not in prod
assert all(x not in prod for x in ['Nonempty','_hLES','_hClass','hPacket','hpacket','K :','hK :'])
identity=(r/'source/ColevelThreeCoreIdentity.lean').read_text()
assert all(x in identity for x in ['core3IndexCast_eq_threeHandleIndexCast','threeHandleIndexHomeomorph k h (q,closedCellCenter 2)','subst k','allUpperCore3_eq_normalizedThreeCore','nativePacketClass_eq_basis_single','Finsupp.linearCombination_single'])
core=(r/'source/ColevelThreeNativeColumnCore.lean').read_text()
assert core.count('actual_native_three_boundary P U g f₀ f₁ u v c ρ N F A.cut (upperCarrier F A) a hg')==1
assert all(x in core for x in ['hKbasis,hClass,hColumnNative,hColumnOld','hFlowPoint,hFlowMaps,hFlowLevel','hFlowEnds,transportedH,hTransported,hOldLES,hNativeLES','colevelThreeNativeColumnProperty_forget'])
assert 'have hClass := nativePacketClass_eq_basis_single' in core
assert core.count('(congrArg (integralRelativeConnecting 2 L) hClass).symm.trans')==2
attempts=[]
for p in sorted((r/'build').glob('*-*.json')):
 if not re.fullmatch(r'[A-Za-z][A-Za-z0-9_]*-[0-9]{3,}\.json',p.name):continue
 d=read(p);log=pathlib.Path(d['log_path']).read_text()
 assert sha(d['source_snapshot'])==d['source_snapshot_sha256']==d['source_sha256']==d['source_sha256_after']
 assert sha(d['log_path'])==d['log_sha256']
 assert sha(d['environment_snapshot'])==d['environment_sha256']==d['environment_sha256_after']==sha(r/'environment/environment.json')
 assert d['wrapper_sha256']==sha(r/'environment/build.py')
 attempts.append(dict(receipt=str(p),receipt_sha256=sha(p),exit_code=d['exit_code'],watchdog_reason=d['watchdog_reason'],warning_count=len(re.findall(r'(?m)^.*\.lean:\d+:\d+: warning:',log)),heartbeat_timeout_diagnostics=len(re.findall('maximum number of heartbeats',log)),accepted_current=any(x['receipt']==str(p) for x in accepted)))
v=dict(status='ACTUAL_SAME_A_INTERIOR_C3_NATIVE_COLUMN_AND_COMPLETE_OLD_FORGET_SOURCE_BOUND_STD3',task='CX-COLEVEL-THREE-NATIVE-COLUMN-20261105',at=datetime.datetime.now(datetime.timezone.utc).isoformat(),accepted=accepted,owned=int(g[1]),private=int(g[2]),generated=int(g[3]),actual_closure=int(g[4]),suppliers=uses,exact_targets=2,full_literals=2,contracts=['Unconditional actual geometric native-column producer','Logical entire specialized old-property forget, separate from original producer assumptions'],standard_axioms=['propext','Classical.choice','Quot.sound'],inherited_runtime_whitelist=sorted(allowed),actual_runtime_mappings=runtime,selected_providers=providers,selected_library_pins=libraries,alias_pins=aliases,parent_baseline=base,parent_environment_sha256=sha(r/'environment/parent_environment.json'),environment_sha256=sha(r/'environment/environment.json'),driver_sha256=sha(r/'environment/build.py'),lean_binary_sha256=sha(env['lean']),raw_freeze_root_reported='beec40d1ea96815912b120ebd9ccf85583308b33',raw_source_sha256=sha(r/'source/ColevelThreeNativeColumnTarget.lean'),watchdog=env['watchdog'],official_compiler_calls=len(attempts),failed_attempts=sum(x['exit_code']!=0 for x in attempts),guard_hits=sum(bool(x['watchdog_reason']) for x in attempts),heartbeat_limited_attempts=sum(x['heartbeat_timeout_diagnostics']>0 for x in attempts),attempts_preserved=attempts,full_literals_source_match=records,entire_old_property_retention=dict(old_source=reuse['original_source'],old_source_sha256=reuse['original_source_sha256'],old_body_sha256=reuse['old_body_sha256'],specialized_body_sha256=reuse['specialized_old_body_sha256'],exact_literal_substitutions=reuse['literal_substitutions'],appended_tail_sha256=reuse['appended_tail_sha256'],old_body_bytes_restored_by_removing_only_tail=True,no_whitespace_normalization_in_old_body_retention=True,specialization_only_not_whole_old_generic_T_raw_expansion=True),source_semantics_hooks=dict(actual_public_old_native_producer_called_internally=True,whole3_cast_pointwise_identity=True,positive_dimension2_zero_retained=True,same_old_K_and_all_witnesses_returned=True,pair_map_proof_identity_by_proof_irrelevance=True,actual_basis_single_native_and_old_LES=True,no_success_packet_or_LES_original_input=True,note='Exact mechanical source hooks and Kernel-checked raw/literal/forget consumers; computational validation, not independent mathematical review.'),whole_parent_preserved=True,new_provider_append=False,Git_operations=False,new_models=False,whole_library_rebuild=False,independent_review_claimed=False,original_theorem_complete=False,scope_boundary='SAME-A actual eligible interior C3 basis column with entire old native packet and complete specialized old-property forget. No full generic-T old raw expansion, all-strata native-column collection, original boundary matrix/vanishing/unit/framing/Whitney/DET/Casson/cancellation/full theorem claimed.',source_binder=dict(file=str(pathlib.Path(__file__).resolve()),sha256=sha(__file__),operations='No subprocess/compiler/Git/network; validates exact source/object/receipt/log/snapshot/env/driver, exact byte retention of specialized old property and full literal outputs, and actual inherited first providers; writes own verification only.'))
(r/'VERIFICATION.json').write_text(json.dumps(v,indent=2)+'\n')
print(json.dumps({k:v[k] for k in ['status','owned','private','generated','actual_closure','official_compiler_calls','failed_attempts','guard_hits']},indent=2))
