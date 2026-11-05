#!/usr/bin/env python3
"""Exact local source/receipt/first-provider binding. No compiler/Git/network/subprocess."""
import datetime,hashlib,json,pathlib,re
r=pathlib.Path(__file__).resolve().parent.parent
sha=lambda p:hashlib.sha256(pathlib.Path(p).read_bytes()).hexdigest()
read=lambda p:json.loads(pathlib.Path(p).read_text())
env=read(r/'environment/environment.json');base=read(r/'environment/BASELINE.json')
parent=read(r/'environment/parent_environment.json');paths=[pathlib.Path(p) for p in env['LEAN_PATH'].split(':')]
assert sha(base['parent_environment'])==sha(r/'environment/parent_environment.json')==base['parent_environment_sha256']
assert env['LEAN_PATH'].split(':')==[str(r/'objects'),str(r/'source')]+parent['LEAN_PATH'].split(':')
assert env['watchdog']==parent['watchdog'] and env['explicit_module_aliases']==parent['explicit_module_aliases']
assert env['watchdog']['timeout_seconds']==240 and env['watchdog']['rss_limit_bytes']==8589934592
assert sha(r/'environment/build.py')==base['official_driver_sha256']=='cc8227c4866850cc34fb638246c831ed4f67434ffff170114c96ed60c1aca557'
assert sha(r/'environment/environment.json')=='46b5289f531d6166973064c83760ade862ad21b93e23b26e5e36e22a46760cb9'
assert sha(r/'source/ColevelThreeBasisTarget.lean')=='34ebdd3d86a69acbd82deed3da39bc4cbde926b412d35373fb6d769a758c7285'
assert sha(r/'objects/ColevelThreeBasisTarget.olean')=='7af645daf5564570b25013f8c41fda17f25bb3f1a748a7dc95bcce586f474d7a'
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
for row in base['existing_source_class_and_parent_pins']:
 for pk,hk in [('source','source_sha256'),('first_object','object_sha256'),('receipt','receipt_sha256'),('log','log_sha256')]:assert sha(row[pk])==row[hk]
 assert first(row['module'])==pathlib.Path(row['first_object'])
gate=next(x for x in accepted if x['module']=='AuditColevelThreeBasis');glog=pathlib.Path(gate['log']).read_text()
g=re.search(r'ALL (\d+) private (\d+) generated (\d+) CLOSURE (\d+) SUPPLIERS (\d+) EXACT_TARGETS (\d+) LITERALS (\d+) STD3',glog);assert g
assert int(g[6])==int(g[7])==1
assert len(re.findall(r'^SUPPLIED ',glog,re.M))==len(re.findall(r'^LITERAL ',glog,re.M))==1
uses=re.findall(r'^USES (.+)$',glog,re.M);assert len(set(uses))==len(uses)==int(g[5])
markers=['SAME_F_A_A_ALL_STRATA_TRUE_H3_CORE_BASIS_EXISTING_SOURCE_CLASS_LITERAL_FINSUPP_REAL_LOCAL_OFFDEGREE_AND_N3_EXCISION_EMPTY_MIXED_ALLOWED','EXACT_C3_BASIS_ONLY_NO_BOUNDARY_MATRIX_INCIDENCE_VANISHING_OR_UNIT_WHITNEY_DET_CASSON_CANCELLATION_OR_FULL_THEOREM']
assert all(x in glog for x in markers)
allowed={'Lean.Name.anonymous','Lean.Name.str','Nat.repr','List.attachWith','Array.foldlM'}
runtime=[dict(constant=a,implementation=b) for a,b in re.findall(r'^INHERITED_CORE_IMPLEMENTATION (\S+) (\S+)$',glog,re.M)]
assert all(x['constant'] in allowed for x in runtime)
audit=(r/'source/AuditColevelThreeBasis.lean').read_text()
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
  s=o.resolve().parent.parent/'source'/(m+'.lean');assert s.is_file(),('missing primary provider source',m,str(o))
  row=bound(m,s,o)
  if m in ['LocalModelPairEquivalences','ClosedDiskEuclideanPair']:row['published_proof_root_reported']=base['R2_proof_root_reported']
  elif m in ['ColevelBasisAlgebra','ColevelPairTransport']:row['published_proof_root_reported']=base['parent_proof_root_reported']
  elif m in ['ColevelFiniteDisjointExcision','ColevelComponentPairMaps','ColevelCellPairComparison']:row['published_proof_root_reported']=base['R1_proof_root_reported']
  else:row['lastsourceGit_limit']='No new Git operation; exact actual source/object/receipt pinned; Root manages publication provenance.'
  providers.append(row)
aliases=[]
for m in sorted({'NativeInteriorCharts','CapPairingCompletionCharts'}|set(env['explicit_module_aliases'])):
 o=first(m);assert first(m,[pathlib.Path(p) for p in parent['LEAN_PATH'].split(':')])==o
 aliases.append(dict(module=m,first_object=str(o),object_sha256=sha(o),rebuilt=False))
raw=(r/'source/ColevelThreeBasisTarget.lean').read_text();main=(r/'source/ColevelThreeBasisMain.lean').read_text()
norm=lambda x:re.sub(r'\s+','',x)
rt=raw.split('def colevelThreeBasisTarget : Prop :=\n',1)[1].split('\n\n',1)[0].rstrip()
lt=main.split('theorem actual_colevel_three_basis_literal :\n',1)[1].split(' := actual_colevel_three_basis',1)[0].rstrip()
assert norm(rt)==norm(lt)
assert not any(x in rt for x in ['Nonempty','ReadGeometry','allDegreeCellSum','hiso','hIso','Subsingleton'])
assert 'Function.Bijective (colevelThreeBasisMap F A a)' in rt
mapbody=raw.split('def colevelThreeBasisMap',1)[1].split('\n\n',1)[0]
assert 'Finsupp.linearCombination ℤ' in mapbody and 'integralRelativeHomologyMap 3' in mapbody and 'coreFundamentalClass' in mapbody
assert raw.count('fun q => ((e q,⟨0,by simp⟩),0)')==2
assert 'fun q => (e q,⟨0,by simp⟩)' in raw
assert '(⟨a,a.continuous⟩ : C(A.cut.adjunction,upperCarrier F A)).comp' in raw
for p in (r/'source').glob('*.lean'):
 assert not re.search(r'(?m)^\s*(?:def|theorem|axiom)\s+coreFundamentalClass\b',p.read_text()),'new source generator forbidden'
local=(r/'source/ColevelThreeLocalPair.lean').read_text()
assert all(x in local for x in ['handleCore_relative_bijective 3 l 3','halfHandleCore_relative_bijective 3 l 3','diskValue_relative_bijective k 3','integralLocalHomology_subsingleton_of_finrank_lt 3','integralEuclideanLocalZero_subsingleton'])
exc=(r/'source/ColevelThreeCellExcision.lean').read_text()
assert all(x in exc for x in ['actual_colevel_lower_collar','relativeBaseExpansion_bijective','finiteDisjointPairSum_bijective','cellLocalTransfer_bijective','cellLocalTransfer_square','allDegreeCellSum_baseExpansion_value'])
coord=(r/'source/ColevelThreeCoordinates.lean').read_text();assert 'coreFundamentalClass_primitive' in coord
assembly=(r/'source/ColevelThreeAssembly.lean').read_text()
assert all(x in assembly for x in ['allDegreeCellSum_bijective A.cut hg 3','colevelThreeAssembly_eq_basis','integralRelativeHomologyMap_comp','coreFundamentalClass'])
attempts=[]
for p in sorted((r/'build').glob('*-*.json')):
 if not re.fullmatch(r'[A-Za-z][A-Za-z0-9_]*-[0-9]{3,}\.json',p.name):continue
 d=read(p);log=pathlib.Path(d['log_path']).read_text()
 assert sha(d['source_snapshot'])==d['source_snapshot_sha256']==d['source_sha256']==d['source_sha256_after']
 assert sha(d['log_path'])==d['log_sha256']
 assert sha(d['environment_snapshot'])==d['environment_sha256']==d['environment_sha256_after']==sha(r/'environment/environment.json')
 assert d['wrapper_sha256']==sha(r/'environment/build.py')
 attempts.append(dict(receipt=str(p),receipt_sha256=sha(p),exit_code=d['exit_code'],watchdog_reason=d['watchdog_reason'],warning_count=len(re.findall(r'(?m)^.*\.lean:\d+:\d+: warning:',log)),heartbeat_timeout_diagnostics=len(re.findall('maximum number of heartbeats',log)),accepted_current=any(x['receipt']==str(p) for x in accepted)))
v=dict(status='ACTUAL_ALL_STRATA_SAME_A_C3_BASIS_SUPPLIED_SOURCE_BOUND_STD3',task='CX-COLEVEL-THREE-BASIS-20261105',at=datetime.datetime.now(datetime.timezone.utc).isoformat(),accepted=accepted,owned=int(g[1]),private=int(g[2]),generated=int(g[3]),actual_closure=int(g[4]),suppliers=uses,exact_targets=1,full_literals=1,standard_axioms=['propext','Classical.choice','Quot.sound'],actual_closure_roots='Actual H3 basis producer/literal plus existing SourceDiskClass.coreFundamentalClass_boundary as explicit retained source-normalization check; the boundary theorem is not falsely claimed as a direct basis-proof dependency.',inherited_runtime_whitelist=sorted(allowed),actual_runtime_mappings=runtime,selected_providers=providers,selected_library_pins=libraries,alias_pins=aliases,parent_baseline=base,parent_environment_sha256=sha(r/'environment/parent_environment.json'),environment_sha256=sha(r/'environment/environment.json'),driver_sha256=sha(r/'environment/build.py'),lean_binary_sha256=sha(env['lean']),raw_freeze_root_reported='3721a984633fe2bd38b4716884152f481f7fe8ea',raw_source_sha256=sha(r/'source/ColevelThreeBasisTarget.lean'),watchdog=env['watchdog'],official_compiler_calls=len(attempts),failed_attempts=sum(x['exit_code']!=0 for x in attempts),guard_hits=sum(bool(x['watchdog_reason']) for x in attempts),heartbeat_limited_attempts=sum(x['heartbeat_timeout_diagnostics']>0 for x in attempts),attempts_preserved=attempts,complete_raw_literal_whitespace_match=True,literal_source_hooks=dict(all_three_strata=True,negative_disk_cast=True,positive_and_physical_time_literal_zero=True,same_a_after_actual_cellCopy=True,existing_source_generator=True,no_n3_excision_success_input=True,actual_n3_finite_excision_internal=True,note='Mechanical exact source hooks, not an independent mathematical source-semantics review.'),whole_parent_preserved=True,new_provider_append=False,Git_operations=False,new_models=False,whole_library_rebuild=False,independent_review_claimed=False,original_theorem_complete=False,scope_boundary='Actual ALL-strata SAME-a integral relative-H3 Finsupp core basis, empty/mixed degrees and both boundaries included. No original boundary-matrix/vanishing/unit/framing/Whitney/DET/Casson/cancellation/full theorem claimed.',source_binder=dict(file=str(pathlib.Path(__file__).resolve()),sha256=sha(__file__),operations='No subprocess/compiler/Git/network; validates exact source/object/receipt/log/snapshot/env/driver and current actual selected first providers; writes own verification only.'))
(r/'VERIFICATION.json').write_text(json.dumps(v,indent=2)+'\n')
print(json.dumps({k:v[k] for k in ['status','owned','private','generated','actual_closure','official_compiler_calls','failed_attempts','guard_hits']},indent=2))
