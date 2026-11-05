#!/usr/bin/env python3
"""Bounded source/receipt/environment binding. No compiler, Git, network or subprocess."""
import datetime,hashlib,json,pathlib,re
r=pathlib.Path(__file__).resolve().parent.parent
sha=lambda p:hashlib.sha256(pathlib.Path(p).read_bytes()).hexdigest()
read=lambda p:json.loads(pathlib.Path(p).read_text())
env=read(r/'environment/environment.json')
base=read(r/'environment/BASELINE.json')
parent=read(r/'environment/parent_environment.json')
assert sha(base['parent_environment'])==sha(r/'environment/parent_environment.json')==base['parent_environment_sha256']
assert sha(r/'environment/build.py')==base['official_driver_sha256']
rawenv=read(r/'environment/raw_frozen_environment.json')
cellenv=read(r/'environment/with_cell_face_environment.json')
local=read(r/'environment/ROOT_CELL_COLLAR_PROVIDER.json')
global_=read(r/'environment/ROOT_GLOBAL_COLLAR_PROVIDER.json')
assert rawenv['LEAN_PATH'].split(':')==[str(r/'objects'),str(r/'source')]+parent['LEAN_PATH'].split(':')
assert cellenv['LEAN_PATH'].split(':')==rawenv['LEAN_PATH'].split(':')+local['exact_after_full_parent_paths']
assert env['LEAN_PATH'].split(':')==cellenv['LEAN_PATH'].split(':')+global_['exact_after_complete_previous_parent_paths']
assert sha(r/'environment/raw_frozen_environment.json')==local['before_environment_sha256']
assert sha(r/'environment/with_cell_face_environment.json')==local['after_environment_sha256']==global_['before_environment_sha256']
assert sha(r/'environment/environment.json')==global_['after_environment_sha256']
for e in [rawenv,cellenv,env]:
 assert e['watchdog']==parent['watchdog'] and e['explicit_module_aliases']==parent['explicit_module_aliases']
assert env['watchdog']['timeout_seconds']==240 and env['watchdog']['rss_limit_bytes']==8589934592
assert sha(r/'source/ColevelCellPairTarget.lean')=='73724ef49711b5be635ee9bc9f876c176b82928208a2c312695c996403d3dd7b'
assert sha(r/'objects/ColevelCellPairTarget.olean')=='e364a2185cdfc7fdf8febed3c876e2c70357d6d32b9c920d58607e9b3ed5c1b6'
paths=[pathlib.Path(p) for p in env['LEAN_PATH'].split(':')]
def first(m,search=paths):
 f=m.replace('.','/')+'.olean'
 return next(p/f for p in search if (p/f).is_file())
alias_rows=[]
for m in sorted({'NativeInteriorCharts','CapPairingCompletionCharts'}|set(env['explicit_module_aliases'])):
 o=first(m)
 assert first(m,[pathlib.Path(p) for p in rawenv['LEAN_PATH'].split(':')])==o
 alias_rows.append(dict(module=m,first_object=str(o),object_sha256=sha(o),boundary='Unchanged actual inherited first alias/compatibility object; no alias rebuild or new source identity claimed.'))
owned=sorted(p.stem for p in (r/'source').glob('*.lean'))
valid_envs={sha(r/'environment'/x) for x in ['raw_frozen_environment.json','with_cell_face_environment.json','environment.json']}
accepted=[]
for m in owned:
 s=r/'source'/(m+'.lean');o=first(m)
 assert o==r/'objects'/(m+'.olean') and not any((p/(m+'.olean')).is_file() for p in paths[2:]),('shadowed module',m)
 found=[]
 for p in (r/'build').glob(m+'-*.json'):
  d=read(p)
  if d['exit_code']==0 and d['source_sha256']==sha(s) and d.get('olean_sha256')==sha(o):found.append((p,d))
 assert found,('no successful current receipt',m)
 p,d=max(found,key=lambda x:x[0].name)
 assert d['source_sha256']==d['source_sha256_after']==d['source_snapshot_sha256']==sha(d['source_snapshot'])==sha(s)
 assert sha(d['log_path'])==d['log_sha256'] and sha(d['environment_snapshot'])==d['environment_sha256']==d['environment_sha256_after']
 assert d['environment_sha256'] in valid_envs and d['wrapper_sha256']==sha(r/'environment/build.py')
 assert not d['watchdog_reason'] and d['raw_exit_code']==0 and '-DmaxHeartbeats=8000000' in d['command']
 log=pathlib.Path(d['log_path']).read_text()
 assert not re.search(r'error:|sorryAx',log)
 assert not re.search(r'(?m)^.*\.lean:\d+:\d+: warning:',log),('current warning',m)
 accepted.append(dict(module=m,source=str(s),source_sha256=sha(s),first_object=str(o),object_sha256=sha(o),receipt=str(p),receipt_sha256=sha(p),log=d['log_path'],log_sha256=d['log_sha256'],source_snapshot=d['source_snapshot'],environment_snapshot=d['environment_snapshot'],environment_sha256=d['environment_sha256'],driver_sha256=d['wrapper_sha256'],warnings=0))
provider_rows=[]
for manifest in [local,global_]:
 for row in manifest['providers']:
  for pk,hk in [('source','source_sha256'),('object','object_sha256'),('receipt','receipt_sha256'),('log','log_sha256')]:assert sha(row[pk])==row[hk],(row['module'],pk)
  assert first(row['module'])==pathlib.Path(row['object'])
  assert not any((p/(row['module']+'.olean')).is_file() for p in paths[:len(rawenv['LEAN_PATH'].split(':'))])
  d=read(row['receipt']);assert d['exit_code']==0 and not d['watchdog_reason']
  assert d['source_sha256']==d['source_sha256_after']==row['source_sha256']
  assert d['olean_sha256']==row['object_sha256'] and sha(d['source_snapshot'])==row['source_sha256']
  assert sha(d['environment_snapshot'])==d['environment_sha256'] and row['warnings']==0
  provider_rows.append(row)
for row in read(r/'environment/EXISTING_FINITE_SIGMA_PROVIDERS.json'):
 assert sha(row['primary_source'])==row['source_sha256']
 assert first(row['module'])==pathlib.Path(row['first_object']) and sha(row['first_object'])==row['object_sha256']
gate=next(x for x in accepted if x['module']=='AuditColevelCellPair')
glog=pathlib.Path(gate['log']).read_text()
g=re.search(r'ALL (\d+) private (\d+) generated (\d+) CLOSURE (\d+) SUPPLIERS (\d+) EXACT_TARGETS (\d+) LITERALS (\d+) STD3',glog);assert g
assert int(g[6])==int(g[7])==1
assert len(re.findall(r'^SUPPLIED ',glog,re.M))==len(re.findall(r'^LITERAL ',glog,re.M))==1
uses=re.findall(r'^USES (.+)$',glog,re.M);assert len(set(uses))==len(uses)==int(g[5])
markers=['SAME_ADJUNCTION_ALL_STRATA_LITERAL_INCLUSION_FINITE_SUM_REAL_LOCAL_GLOBAL_COLLARS_OPEN_EXCISION_AND_COMPONENT_HOMEOMORPHISMS_EMPTY_INDEX_ALLOWED','EXACT_R1_ONLY_NO_BASIS_MATRIX_ORIENTATION_UNIT_WHITNEY_DET_CASSON_CANCELLATION_OR_FULL_THEOREM']
assert all(m in glog for m in markers)
core_runtime_allowed={'Lean.Name.anonymous','Lean.Name.str','Nat.repr','List.attachWith','Array.foldlM'}
core_runtime_actual=[dict(constant=a,implementation=b) for a,b in re.findall(r'^INHERITED_CORE_IMPLEMENTATION (\S+) (\S+)$',glog,re.M)]
assert all(x['constant'] in core_runtime_allowed for x in core_runtime_actual)
audit_source=(r/'source/AuditColevelCellPair.lean').read_text()
assert 'if ci.isUnsafe || ci.isPartial then' in audit_source
assert 'unless coreRuntime.contains n do throwError "Replaced mathematical closure {n} {imp}"' in audit_source
assert all('`'+n in audit_source for n in core_runtime_allowed)
primary_root=pathlib.Path('/Users/zeng/.codex/.chatgpt-projects/g-p-6ad1415d97d4819196422fe58fd19182/stable435')
libraries=[]
for m in sorted(set(re.findall(r'^PROVIDER (\S+) ',glog,re.M))-set(owned)-{x['module'] for x in provider_rows}):
 o=first(m)
 if m.startswith('DifferentialGeometry.'):
  src=primary_root/'differential-geometry'/(m.replace('.','/')+'.lean')
 elif m.startswith('Mathlib.'):
  src=primary_root/'formal/.lake/packages/mathlib'/(m.replace('.','/')+'.lean')
 else:raise AssertionError(('unexpected selected provider needing concrete pin',m,str(o)))
 assert src.is_file()
 libraries.append(dict(module=m,primary_source=str(src),source_sha256=sha(src),first_object=str(o),object_sha256=sha(o),fresh_library_rebuild=False,historical_source_object_equivalence_claimed=False,limitation='Actual inherited object and current primary source pinned independently. No fresh library compilation or historical source/object identity inferred.'))
raw=(r/'source/ColevelCellPairTarget.lean').read_text()
main=(r/'source/ColevelCellPairMain.lean').read_text()
norm=lambda t:re.sub(r'\s+','',t)
rt=raw.split('def colevelCellSumTarget : Prop :=',1)[1].split('\n\n',1)[0].strip()
lt=main.split('theorem actual_colevel_cell_sum_literal :',1)[1].split(' := actual_colevel_cell_sum',1)[0].strip()
assert norm(rt)==norm(lt), 'full frozen raw/literal source mismatch'
assert 'T.cellCopy ⟨j,q⟩' in raw
assert 'adjunction_coherence T.inclusion T.attaching' in raw
assert all(x in raw for x in ['∑j','integralRelativeHomologyMap 2','Index F c'])
assert not any(x in rt for x in ['Nonempty','IsOpen','Bijective e','collar','basis'])
core=(r/'source/ColevelCellPairCore.lean').read_text()
for x in ['actual_colevel_lower_collar','relativeBaseExpansion_bijective','finiteDisjointPairSum_bijective','cellLocalTransfer_bijective','colevelCellSum_baseExpansion_value','cellLocalTransfer_square']:
 assert x in core
attempts=[]
for p in sorted((r/'build').glob('*-*.json')):
 if not re.fullmatch(r'[A-Za-z][A-Za-z0-9_]*-[0-9]{3,}\.json',p.name):continue
 d=read(p)
 assert sha(d['source_snapshot'])==d['source_snapshot_sha256']==d['source_sha256']
 assert sha(d['log_path'])==d['log_sha256'] and sha(d['environment_snapshot'])==d['environment_sha256']
 assert d['source_sha256']==d['source_sha256_after'] and d['environment_sha256']==d['environment_sha256_after']
 assert d['wrapper_sha256']==sha(r/'environment/build.py')
 log=pathlib.Path(d['log_path']).read_text()
 attempts.append(dict(receipt=str(p),receipt_sha256=sha(p),exit_code=d['exit_code'],watchdog_reason=d['watchdog_reason'],warnings=len(re.findall(r'(?m)^.*\.lean:\d+:\d+: warning:',log)),heartbeat_timeout_diagnostics=len(re.findall(r'maximum number of heartbeats',log)),source_sha256=d['source_sha256'],environment_sha256=d['environment_sha256'],accepted_current=any(x['receipt']==str(p) for x in accepted)))
v=dict(status='ACTUAL_FROZEN_R1_SUPPLIED_SOURCE_BOUND_STD3',task='CX-COLEVEL-CELL-PAIR-EXCISION-20261105',at=datetime.datetime.now(datetime.timezone.utc).isoformat(),accepted=accepted,owned=int(g[1]),private=int(g[2]),generated=int(g[3]),actual_closure=int(g[4]),suppliers=uses,exact_targets=1,literals=1,closure_roots='R1 public producer/literal/alias/value plus actual standalone finite-sigma bijection and both component inverse identities',standard_axioms=['propext','Classical.choice','Quot.sound'],inherited_core_implementedBy_whitelist=sorted(core_runtime_allowed),actual_inherited_core_implementations=core_runtime_actual,safety_scope='All owned declarations reject axioms, unsafe, partial, implementedBy; entire actual supplier closure rejects unsafe/partial/nonstandard axioms and every implementedBy except the five explicit inherited Lean runtime entries. Every actual exception mapping is printed.',explicit_actual_collar_providers=provider_rows,selected_library_pins=libraries,alias_pins=alias_rows,finite_sigma_existing_provider_manifest_sha256=sha(r/'environment/EXISTING_FINITE_SIGMA_PROVIDERS.json'),raw_freeze_root_reported='722b8464b9de4ceb427970310e535179655058f0',raw_source_sha256=sha(r/'source/ColevelCellPairTarget.lean'),parent_environment_sha256=sha(r/'environment/parent_environment.json'),parent_baseline=base,environment_sha256=sha(r/'environment/environment.json'),environment_lineage=[sha(r/'environment'/x) for x in ['raw_frozen_environment.json','with_cell_face_environment.json','environment.json']],environment_lineage_note='Raw and earlier successful suppliers retain their original exact environment snapshots. Two authorized nonshadowing collar provider suffixes were appended after the complete prior path; no old object rebuilt or first provider replaced.',driver_sha256=sha(r/'environment/build.py'),lean_binary_sha256=sha(env['lean']),watchdog=env['watchdog'],official_compiler_calls=len(attempts),failed_attempts=sum(x['exit_code']!=0 for x in attempts),guard_hits=sum(bool(x['watchdog_reason']) for x in attempts),guard_count_definition='watchdog TIME_LIMIT/RSS/fail-closed terminations; diagnostic local-heartbeat failures recorded separately',heartbeat_limited_attempts=sum(x['heartbeat_timeout_diagnostics']>0 for x in attempts),heartbeat_timeout_diagnostics=sum(x['heartbeat_timeout_diagnostics'] for x in attempts),attempts_preserved=attempts,literal_source_match=dict(full_raw_prefix_whitespace_only=True,normalized_characters=len(norm(rt))),source_semantics_hooks=dict(literal_cellCopy=True,actual_coherence=True,all_strata_index=True,actual_local_global_collars=True,no_success_input=True,note='Mechanical exact-source hooks, not an independent mathematical review.'),Git_operations_invoked=False,new_models_invoked=False,shared_parent_cache_edits=False,whole_library_rebuilt=False,independent_review_claimed=False,original_theorem_complete=False,scope_boundary='Exact R1 ALL-strata finite cell inclusion-sum relative-H2 bijection, including empty index. No full basis/matrix/orientation/unit/Whitney/DET/Casson/cancellation/full theorem claimed.',source_binder=dict(file=str(pathlib.Path(__file__).resolve()),sha256=sha(__file__),operations='Read and hash exact current own sources/objects/selected successful receipts/logs/snapshots/environment lineage/driver; pin actual Root collar providers and selected current primary library sources/inherited objects; no subprocess/Git/network/compiler.'))
(r/'VERIFICATION.json').write_text(json.dumps(v,indent=2)+'\n')
print(json.dumps({k:v[k] for k in ['status','owned','private','generated','actual_closure','official_compiler_calls','failed_attempts','guard_hits']},indent=2))
