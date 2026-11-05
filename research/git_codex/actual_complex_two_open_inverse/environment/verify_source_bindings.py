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
assert sha(r/'environment/environment.json')=='41c4e74ffabb9c7026b388a7f5a65ddbb0b05bc0b772c2f1b1a64cf98bf247e8'
assert sha(r/'source/ComplexTwoOpenInverseTarget.lean')=='3111b6e29e1ace9589890aa35aa0c32fb1075e9538291bfdecacbb453c875e7c'
assert sha(r/'objects/ComplexTwoOpenInverseTarget.olean')=='70f302bf29da5f17ff6f434ffb0b057c18db5d4a6822b11c018d1054c1c179fb'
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
assert sha(base['template_primary_source'])==base['template_primary_source_sha256']
assert first('SmoothInverse')==pathlib.Path(base['unchanged_first_SmoothInverse_object'])
assert sha(first('SmoothInverse'))==base['unchanged_first_SmoothInverse_object_sha256']
assert not (r/'source/SmoothInverse.lean').exists() and not (r/'objects/SmoothInverse.olean').exists()
gate=next(x for x in accepted if x['module']=='AuditComplexTwoOpenInverse');glog=pathlib.Path(gate['log']).read_text()
g=re.search(r'ALL (\d+) private (\d+) generated (\d+) CLOSURE (\d+) SUPPLIERS (\d+) EXACT_TARGETS (\d+) LITERALS (\d+) STD3',glog);assert g
assert int(g[6])==int(g[7])==1
assert len(re.findall(r'^SUPPLIED ',glog,re.M))==len(re.findall(r'^LITERAL ',glog,re.M))==1
uses=re.findall(r'^USES (.+)$',glog,re.M);assert len(set(uses))==len(uses)==int(g[5])
markers=['REAL_COMPLEX_TWO_ARBITRARY_X_OPEN_V_TRUE_NORMED_INVERSE_SOURCE_SUBSET_V_FULL_FORWARD_IDENTITY_FULL_OPEN_TARGET_SMOOTH_INVERSE','DISTINCT_COMPLEX2_SUPPLIER_OLD_AMBIENT4D_SMOOTHINVERSE_CONTEXT_UNCHANGED_NOT_USED_NO_NEW_PROVIDER_NO_GLOBAL_TOPOLOGICAL_THEOREM']
assert all(x in glog for x in markers)
allowed={'Lean.Name.anonymous','Lean.Name.str','Nat.repr','List.attachWith','Array.foldlM'}
runtime=[dict(constant=a,implementation=b) for a,b in re.findall(r'^INHERITED_CORE_IMPLEMENTATION (\S+) (\S+)$',glog,re.M)]
assert all(x['constant'] in allowed for x in runtime)
audit=(r/'source/AuditComplexTwoOpenInverse.lean').read_text()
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
  row['lastsourceGit_limit']='No Git operation; exact current primary source/object/receipt bound now; Root manages publication provenance.'
  providers.append(row)
aliases=[]
for m in sorted({'NativeInteriorCharts','CapPairingCompletionCharts'}|set(env['explicit_module_aliases'])):
 o=first(m);assert first(m,[pathlib.Path(p) for p in parent['LEAN_PATH'].split(':')])==o
 aliases.append(dict(module=m,first_object=str(o),object_sha256=sha(o),rebuilt=False))
raw=(r/'source/ComplexTwoOpenInverseTarget.lean').read_text();main=(r/'source/ComplexTwoOpenInverseMain.lean').read_text()
norm=lambda x:re.sub(r'\s+','',x)
rt=raw.split('def complexTwoOpenInverseTarget : Prop :=\n',1)[1].split('\n\n',1)[0].rstrip()
lt=main.split('theorem actual_complex_two_open_inverse_literal :\n',1)[1].split(' :=\n  actual_complex_two_open_inverse',1)[0].rstrip()
assert norm(rt)==norm(lt)
assert all(x in rt for x in ['∀ (F : ℂ → ℂ) (V : Set ℂ) (x : ℂ)','ContDiffOn ℝ ∞ F V','(fderiv ℝ F x).IsInvertible','PartialDiffeomorph IPlane IPlane ℂ ℂ ∞','x∈P.source ∧ P.source⊆V ∧ (∀ z,P z=F z)'])
assert 'Ambient' not in rt and 'ICoord' not in rt
core=(r/'source/ComplexTwoOpenInverseCore.lean').read_text()
for x in ['ContDiffAt ℝ ∞ F x','HasFDerivAt F (A : ℂ →L[ℝ] ℂ) x','∈ 𝓝 x','hf.toOpenPartialHomeomorph F hd','let R := E.restr (V∩U)','have hs : R.source⊆V∩U','have hi : ContDiffOn ℝ ∞ (R.symm : ℂ → ℂ) R.target := by','intro z hz','have hw := R.map_target hz','obtain ⟨B,hB⟩ := hU (hs hw).2','R.contDiffAt_symm','(R.symm z)','contMDiffOn_toFun := hc.contMDiffOn','contMDiffOn_invFun := hi.contMDiffOn','⟨P,hR,(fun z hz => (hs hz).1),fun _ => rfl⟩']:
 assert x in core,('lost actual inverse proof step',x)
assert 'ActualDoublePointNormalForm.smooth_inverse_on_open' not in core
model=next(x for x in providers if x['module']=='ManifoldRelativeTarget')
assert 'abbrev IPlane := 𝓘(ℝ,ℂ)' in pathlib.Path(model['source']).read_text()
pvpath=pathlib.Path(base['parent_environment']).parent.parent/'VERIFICATION.json'
parent_v=read(pvpath) if pvpath.is_file() else {}
parent_context=dict(path=str(pvpath),sha256=sha(pvpath) if pvpath.is_file() else None,preserved_legacy_alias=parent_v.get('preserved_legacy_alias'),fresh_source_receipts_for_inherited_libraries_claimed=parent_v.get('fresh_source_receipts_for_inherited_libraries_claimed'),note='Current inherited parent verification context pinned, not a fresh whole-parent rebuild or independent review; no ancestor counters merged.')
attempts=[]
for p in sorted((r/'build').glob('*-*.json')):
 if not re.fullmatch(r'[A-Za-z][A-Za-z0-9_]*-[0-9]{3,}\.json',p.name):continue
 d=read(p);log=pathlib.Path(d['log_path']).read_text()
 assert sha(d['source_snapshot'])==d['source_snapshot_sha256']==d['source_sha256']==d['source_sha256_after']
 assert sha(d['log_path'])==d['log_sha256']
 assert sha(d['environment_snapshot'])==d['environment_sha256']==d['environment_sha256_after']==sha(r/'environment/environment.json')
 assert d['wrapper_sha256']==sha(r/'environment/build.py')
 attempts.append(dict(receipt=str(p),receipt_sha256=sha(p),exit_code=d['exit_code'],watchdog_reason=d['watchdog_reason'],warning_count=len(re.findall(r'(?m)^.*\.lean:\d+:\d+: warning:',log)),heartbeat_timeout_diagnostics=len(re.findall('maximum number of heartbeats',log)),accepted_current=any(x['receipt']==str(p) for x in accepted)))
v=dict(status='ACTUAL_REAL_COMPLEX_TWO_ARBITRARY_OPEN_DOMAIN_SMOOTH_INVERSE_SOURCE_BOUND_STD3',task='CX-COMPLEX-TWO-OPEN-INVERSE-20261105',at=datetime.datetime.now(datetime.timezone.utc).isoformat(),accepted=accepted,owned=int(g[1]),private=int(g[2]),generated=int(g[3]),actual_closure=int(g[4]),suppliers=uses,exact_targets=1,full_literals=1,standard_axioms=['propext','Classical.choice','Quot.sound'],inherited_runtime_whitelist=sorted(allowed),actual_runtime_mappings=runtime,selected_providers=providers,selected_library_pins=libraries,alias_pins=aliases,parent_baseline=base,parent_environment_sha256=sha(r/'environment/parent_environment.json'),environment_sha256=sha(r/'environment/environment.json'),driver_sha256=sha(r/'environment/build.py'),lean_binary_sha256=sha(env['lean']),raw_freeze_root_reported='d15b8906af5d51eeee07f575d60bc57bc4d078cc',raw_source_commit_root_reported='509726c4901133be10618c792cf5aff5396f430a',raw_source_sha256=sha(r/'source/ComplexTwoOpenInverseTarget.lean'),watchdog=env['watchdog'],official_compiler_calls=len(attempts),failed_attempts=sum(x['exit_code']!=0 for x in attempts),guard_hits=sum(bool(x['watchdog_reason']) for x in attempts),heartbeat_limited_attempts=sum(x['heartbeat_timeout_diagnostics']>0 for x in attempts),attempts_preserved=attempts,complete_raw_literal_whitespace_match=True,source_semantics_hooks=dict(actual_real_complex_two_model=True,arbitrary_x_open_V=True,actual_normed_inverse_used=True,actual_invertible_derivative_neighborhood=True,source_subset_V=True,global_forward_formula=True,full_open_source_and_target_smoothness=True,actual_inverse_identities_via_PartialDiffeomorph=True,old_Ambient4D_theorem_not_in_actual_closure=True,no_inverse_success_input=True,note='Exact source hooks and Kernel-checked raw/literal and full safe actual closure; computational source validation, not independent review.'),inherited_parent_context=parent_context,whole_parent_preserved=True,new_provider_append=False,SmoothInverse_unchanged_and_not_shadowed=True,Git_operations=False,new_models=False,whole_library_rebuild=False,independent_review_claimed=False,original_theorem_complete=False,scope_boundary='Actual real-two complex plane smooth local inverse at arbitrary point in arbitrary open smooth domain, with source contained in V and smooth inverse on full open target. No ambient4D substitution, new inverse axiom, mixed-hit/global topological theorem or original theorem claimed.',source_binder=dict(file=str(pathlib.Path(__file__).resolve()),sha256=sha(__file__),operations='No subprocess/compiler/Git/network; validates exact own source/object/receipt/log/snapshot/env/driver, unchanged whole parent/aliases/first SmoothInverse, exact raw/literal, actual model and normed-inverse suppliers; writes own verification only.'))
(r/'VERIFICATION.json').write_text(json.dumps(v,indent=2)+'\n')
print(json.dumps({k:v[k] for k in ['status','owned','private','generated','actual_closure','official_compiler_calls','failed_attempts','guard_hits']},indent=2))
