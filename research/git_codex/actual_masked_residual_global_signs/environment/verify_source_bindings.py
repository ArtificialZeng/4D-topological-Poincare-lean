#!/usr/bin/env python3
"""Exact local source/receipt/first-provider binding; no compiler/Git/network."""
import datetime,hashlib,json,pathlib,re
r=pathlib.Path(__file__).resolve().parent.parent
sha=lambda p:hashlib.sha256(pathlib.Path(p).read_bytes()).hexdigest()
read=lambda p:json.loads(pathlib.Path(p).read_text())
e=read(r/'environment/environment.json');b=read(r/'environment/BASELINE.json')
parentpath=pathlib.Path(e['parent_environment']['path']);parent=read(r/'environment/parent_environment.json')
paths=[pathlib.Path(p) for p in e['LEAN_PATH'].split(':')];pp=[pathlib.Path(p) for p in parent['LEAN_PATH'].split(':')]
assert sha(parentpath)==sha(r/'environment/parent_environment.json')==b['parent_environment_sha256']=='f4baeac076c5c3b0b7c9f9b355b122c03125c67334b6465e34b795e1ef9b816b'
suffix=[]
assert e['explicit_after_parent_paths']==[]
assert paths==[r/'objects',r/'source']+pp
assert e['watchdog']==parent['watchdog'] and e['explicit_module_aliases']==parent['explicit_module_aliases']
assert e['watchdog']['timeout_seconds']==240 and e['watchdog']['rss_limit_bytes']==8589934592
assert sha(r/'environment/build.py')==b['driver_sha256']=='cc8227c4866850cc34fb638246c831ed4f67434ffff170114c96ed60c1aca557'
assert sha(r/'environment/environment.json')==b['environment_sha256']=='c50ef2f7d80e424446ab192ac9e1582448172392563172c903ce16bac2c9c342'
assert b['raw_frozen']
for x in b['selected_raw']:
 assert sha(r/'source'/(x['module']+'.lean'))==x['source_sha256']
 assert sha(r/'objects'/(x['module']+'.olean'))==x['object_sha256']
 assert sha(x['receipt'])==x['receipt_sha256']
def first(m,ps=paths):
 f=m.replace('.','/')+'.olean'
 return next(p/f for p in ps if (p/f).is_file())
def bind(m,s,o,own=False):
 candidates=[]
 for p in (s.parent.parent/'build' if s.parent.name=='source' else s.parent/'build').glob(m+'-*.json'):
  d=read(p)
  if d.get('exit_code')==0 and d.get('source_sha256')==sha(s) and d.get('olean_sha256')==sha(o):candidates.append((p,d))
 assert candidates,('no exact selected source/object successful receipt',m,str(s),str(o))
 p,d=max(candidates,key=lambda x:x[0].name)
 assert sha(s)==d['source_sha256']==d['source_sha256_after']==d['source_snapshot_sha256']==sha(d['source_snapshot'])
 assert pathlib.Path(d['source_snapshot']).read_bytes()==s.read_bytes()
 assert sha(d['log_path'])==d['log_sha256']
 legacy=[]
 if 'environment_snapshot' in d:
  assert sha(d['environment_snapshot'])==d['environment_sha256']==d['environment_sha256_after']
  assert d['raw_exit_code']==0 and not d['watchdog_reason'] and '-DmaxHeartbeats=8000000' in d['command']
 else:
  assert not own and m=='ActualIntersectionSignAlgebra'
  assert d['source_stable'] and d['exit_code']==0
  legacy=['This exact inherited old algebra receipt binds current source/object/log/source-snapshot, but has no archived environment snapshot, after-environment digest, raw-exit, driver or watchdog metadata. Its command has no explicit eight-million-heartbeat flag. Current legacy environment is separately pinned; no historical environment/driver/guard equivalence or fresh rebuild is claimed.']
 log=pathlib.Path(d['log_path']).read_text();warnings=log.count('warning:')
 assert not re.search(r'error:|sorryAx',log)
 if own:
  assert warnings==0 and d['environment_sha256']==sha(r/'environment/environment.json')
  assert d['wrapper_sha256']==sha(r/'environment/build.py')
 ep=pathlib.Path(d['environment']);ep=ep if ep.is_absolute() else pathlib.Path(d['cwd'])/ep
 return dict(module=m,source=str(s),source_sha256=sha(s),first_object=str(o),object_sha256=sha(o),receipt=str(p),receipt_sha256=sha(p),source_snapshot=d['source_snapshot'],source_snapshot_sha256=sha(d['source_snapshot']),log=d['log_path'],log_sha256=d['log_sha256'],environment_snapshot=d.get('environment_snapshot'),historical_environment_sha256=d['environment_sha256'],current_provider_environment=str(ep),current_provider_environment_sha256=sha(ep) if ep.is_file() else None,wrapper_sha256=d.get('wrapper_sha256'),warnings=warnings,exact_historical_source_object_digest=True,legacy_limits=legacy,rebuilt_by_this_scope=own)
owned=sorted(p.stem for p in (r/'source').glob('*.lean'))
assert owned==['AuditMaskedResidualGlobalSigns','MaskedResidualGlobalSignsCore','MaskedResidualGlobalSignsGauge','MaskedResidualGlobalSignsLiteral','MaskedResidualGlobalSignsMain','MaskedResidualGlobalSignsTarget']
accepted=[]
for m in owned:
 s=r/'source'/(m+'.lean');o=first(m)
 assert o==r/'objects'/(m+'.olean') and not any((p/(m+'.olean')).is_file() or (p/(m+'.lean')).is_file() for p in pp+suffix),('own module collision',m)
 accepted.append(bind(m,s,o,True))
gate=next(p for p in accepted if p['module']=='AuditMaskedResidualGlobalSigns');log=pathlib.Path(gate['log']).read_text()
g=re.search(r'ALL (\d+) private (\d+) generated (\d+) CLOSURE (\d+) SUPPLIERS (\d+) EXACT_TARGETS (\d+) LITERALS (\d+) STD3',log);assert g
assert int(g[6])==int(g[7])==1
assert len(re.findall(r'^SUPPLIED ',log,re.M))==len(re.findall(r'^LITERAL ',log,re.M))==1
uses=re.findall(r'^USES (.+)$',log,re.M);assert len(set(uses))==len(uses)==int(g[5])==9
markers=['ENTIRE_OLD_NATIVE_RESULT_SAME_ETA_CHARTS_NU_ACTUAL_GAMMA_CONTINUOUS_IN_FIXED_CHART_BRIDGE_LOCAL_GAUGE_PULLBACK_CONNECTED_BALL_COMPUTED_DELTA_MU_BEFORE_ALL_V_PROFILES','SAME_SPHERE_QLOWER_QUPPER_HL_HU_NATIVE_AND_ACTUAL_ORIENTED_COEFFICIENTS_LOWER_MINUS_MU_UPPER_PLUS_MU_ALL_POSITIVE_FRAMES_TRUE_OX_INPUT_NO_CONSTANCY_PREMISE_OR_WHITNEY_ZERO']
assert all(x in log for x in markers)
allowed={'Lean.Name.anonymous','Lean.Name.str','Nat.repr','List.attachWith','Array.foldlM'}
runtime=[dict(constant=a,implementation=b) for a,b in re.findall(r'^INHERITED_CORE_IMPLEMENTATION (\S+) (\S+)$',log,re.M)]
assert all(x['constant'] in allowed for x in runtime)
audit=(r/'source/AuditMaskedResidualGlobalSigns.lean').read_text()
assert 'if ci.isUnsafe || ci.isPartial then' in audit
assert 'unless coreRuntime.contains n do throwError "Replaced mathematical closure {n} {imp}"' in audit
assert all('`'+n in audit for n in allowed)
providers=[]
for m in sorted(set(re.findall(r'^PROVIDER (\S+) ',log,re.M))-set(owned)):
 o=first(m);assert first(m,pp+suffix)==o
 s=o.resolve().parent.parent/'source'/(m+'.lean')
 if not s.is_file():
  assert m=='ActualIntersectionSignAlgebra'
  s=o.resolve().parent.parent/(m+'.lean')
 assert s.is_file(),('missing exact selected primary source',m,str(o))
 providers.append(bind(m,s,o))
raw=(r/'source/MaskedResidualGlobalSignsTarget.lean').read_text();literal=(r/'source/MaskedResidualGlobalSignsLiteral.lean').read_text();main=(r/'source/MaskedResidualGlobalSignsMain.lean').read_text();core=(r/'source/MaskedResidualGlobalSignsCore.lean').read_text();gauge=(r/'source/MaskedResidualGlobalSignsGauge.lean').read_text()
norm=lambda x:re.sub(r'\s+','',x)
rbody=raw.split('def maskedResidualGlobalSignsTarget : Prop :=\n',1)[1].split('\n\nend ',1)[0]
lbody=literal.split('def maskedResidualGlobalSignsFullLiteral : Prop :=\n',1)[1].split('\n\ntheorem maskedResidualGlobalSigns_full_literal',1)[0]
mbody=main.split('theorem actual_masked_residual_global_signs_literal :\n',1)[1].split(' := actual_masked_residual_global_signs',1)[0]
assert norm(rbody)==norm(lbody)==norm(mbody) and 'Iff.rfl' in literal
oldScope=pathlib.Path('/Users/zeng/Lean4D-worktrees/codex-desk/research/git_codex/actual_masked_residual_native_signs')
oldRaw=(oldScope/'source/MaskedResidualNativeSignsTarget.lean').read_text()
oldBody=oldRaw.split('def maskedResidualNativeSignsTarget : Prop :=\n',1)[1].split('\n\nend ',1)[0]
needle='    ∃ nu : oldMixed cap g C → ℤ,\n';oldPre,oldOut=oldBody.split(needle,1);newPre,newRest=rbody.split(needle,1)
assert newPre.replace('  (oX : DifferentialGeometry.ManifoldOrientation JFour X 4)\n','')==oldPre
start=newRest.index('(');depth=0
for k in range(start,len(newRest)):
 depth+=(newRest[k]=='(')-(newRest[k]==')')
 if depth==0:end=k+1;break
assert norm(newRest[start+1:end-1])==norm(oldOut)
for x in ['let gamma : oldMixed cap g C → ball (0:ℂ) eta → X','∃ delta mu : oldMixed cap g C → ℤ','delta j=actualChartOrientationGauge oX (charts j)','mu j=delta j*nu j','Continuous (gamma j)','actualChartOrientationGauge oX (charts j) (gamma j v)=delta j','orientedSpherePlaneCoefficient oX S g qL','orientedSpherePlaneCoefficient oX S g qU','hL u w= -mu j','hU u w=mu j']:
 assert x in raw,('lost actual global orientation/gamma/coefficient field',x)
for x in ['actual_masked_residual_native_signs','have hData := hOld','hg.continuous.comp (continuous_snd.comp hs)','he.comp ((continuous_parameter_restriction hlt).prodMk continuous_const)','computed_chart_gauge_on_ball oX (charts j)','eta,heta,hlt,charts,nu,hOld,delta,mu','hEndpoint ao κ hao hao1','actual_native_chart_global_sign_bridge X oX (charts j)','hphysical.symm ▸ hSource','congrArg (actualChartOrientationGauge oX (charts j)) hL','congrArg (actualChartOrientationGauge oX (charts j)) hU','hBridge.2.2 S g qL','hBridge.2.2 S g qU']:
 assert x in core,('lost actual old-data/global-gauge/oriented coefficient proof step',x)
assert core.count(':= actual_masked_residual_native_signs')==1
for x in ['Subtype.preconnectedSpace (convex_ball','let liftGamma','hgamma.subtype_mk','actual_native_chart_global_sign_bridge X oX c','hBridge.2.1.comp_continuous hLift','hPull.apply_eq_of_preconnectedSpace']:
 assert x in gauge,('lost actual fixed-chart continuous pullback/connected proof',x)
absent=['NativeTubeRoleCoefficientTarget','NativeTubeRoleLocalHomology','NativeTubeRoleNormalDictionary','NativeTubeRoleOrientationDictionary']
for m in absent:
 assert not any((p/(m+'.olean')).is_file() for p in paths)
 assert not any(('import '+m) in (r/'source'/(q+'.lean')).read_text() for q in owned)
for m in owned:
 code=(r/'source'/(m+'.lean')).read_text();code=re.sub(r'/\-.*?\-/','',code,flags=re.S);code=re.sub(r'--[^\n]*','',code);code=re.sub(r'#print axioms[^\n]*','',code);code=re.sub(r'"[^"]*"','',code)
 assert not re.search(r'\b(?:sorry|admit|sorryAx|axiom|unsafe|partial|implemented_by)\b',code),('unsafe selected code token',m)
parentV=parentpath.parent.parent/'VERIFICATION.json';assert parentV.is_file();pv=read(parentV)
oldV=oldScope/'VERIFICATION.json';assert oldV.is_file()
assert sha(oldV)=='edaec4fc77151d0be57aad2767df8efe297ee9f173064235ba2987c0db3fbf8d'
assert sha(parentV)=='79f3d66b5d9e31096eceed2aa427a5d0ca9462f7b3454fd2175d734f1c7c0a49'
attempts=[]
for p in sorted((r/'build').glob('*-*.json')):
 if not re.fullmatch(r'[A-Za-z][A-Za-z0-9_]*-[0-9]{3,}\.json',p.name):continue
 d=read(p);lg=pathlib.Path(d['log_path']).read_text()
 assert sha(d['source_snapshot'])==d['source_snapshot_sha256']==d['source_sha256']==d['source_sha256_after']
 assert sha(d['log_path'])==d['log_sha256'] and sha(d['environment_snapshot'])==d['environment_sha256']==d['environment_sha256_after']==sha(r/'environment/environment.json')
 assert d['wrapper_sha256']==sha(r/'environment/build.py')
 attempts.append(dict(receipt=str(p),receipt_sha256=sha(p),source_sha256=d['source_sha256'],exit_code=d['exit_code'],watchdog_reason=d['watchdog_reason'],warnings=lg.count('warning:'),accepted_current=any(a['receipt']==str(p) for a in accepted)))
v=dict(status='ACTUAL_MASKED_RESIDUAL_GLOBAL_SIGNS_SOURCE_BOUND_STD3',task='CX-MASKED-RESIDUAL-GLOBAL-SIGNS-20261106',at=datetime.datetime.now(datetime.timezone.utc).isoformat(),accepted=accepted,owned=int(g[1]),private=int(g[2]),generated=int(g[3]),actual_closure=int(g[4]),suppliers=uses,exact_targets=1,full_literals=1,entire_old_native_and_global_strengthening=True,standard_axioms=['propext','Classical.choice','Quot.sound'],actual_runtime_mappings=runtime,runtime_whitelist=sorted(allowed),selected_providers=providers,parent_verification=str(parentV),parent_verification_sha256=sha(parentV),parent_status=pv.get('status'),old_native_signs_verification=str(oldV),old_native_signs_verification_sha256=sha(oldV),parent_historical_provenance_limits_preserved=True,parent_environment_sha256=sha(r/'environment/parent_environment.json'),environment_sha256=sha(r/'environment/environment.json'),driver_sha256=sha(r/'environment/build.py'),own_two_plus_entire_parent_and_authorized_suffix_exact=True,explicit_after_parent_paths=list(map(str,suffix)),authorized_nonshadowing_suffix_only=True,aliases_unchanged=True,raw_freeze_root_reported=b['root_freeze_proof'],raw_source_integration_root_reported=b['root_freeze_source_integration'],raw_source_sha256=sha(r/'source/MaskedResidualGlobalSignsTarget.lean'),complete_raw_literal_whitespace_match=True,watchdog=e['watchdog'],lean_binary_sha256=sha(e['lean']),official_compiler_calls=len(attempts),failed_attempts=sum(a['exit_code']!=0 for a in attempts),guard_hits=sum(bool(a['watchdog_reason']) for a in attempts),historical_warnings=sum(a['warnings'] for a in attempts),attempts_preserved=attempts,absent_reference_modules=absent,source_semantics_hooks=dict(entire_old_native_input_interface_exact_plus_only_oX=True,entire_old_native_output_whitespace_identical=True,same_eta_charts_nu_and_old_producer_consumed_once=True,actual_gamma_from_same_e_he_and_hg=True,actual_gamma_fixed_chart_source_from_old_result=True,actual_global_bridge_local_gauge_pulled_back_continuously=True,connected_same_complex_ball_proves_gauge_constancy=True,computed_delta_at_actual_gamma_zero=True,mu_is_delta_times_same_nu=True,delta_mu_units_before_all_v_profiles=True,same_sphere_qLower_qUpper_hL_hU_coupled_native_oriented_coefficients=True,every_outward_positive_frame_lower_minus_mu_upper_plus_mu=True,empty_labels_supported=True,no_wanted_constancy_or_preferred_frame_continuity_premise=True,no_new_physical_endpoint_reflection_or_Whitney_zero=True),Git_operations=False,new_models=False,whole_library_rebuilt=False,independent_review_claimed=False,original_theorem_complete=False,scope_boundary='With one genuine ambient orientation input, preserve the entire old native result and same eta/charts/nu; derive continuous actual gamma, computed locally constant gauge delta and mu=delta*nu, and actual oriented sphere/plane lower-minus-mu/upper-plus-mu for identical q/hL/hU. No desired constancy premise, original-only assertion, group-ring labels, clean arcs, Whitneyzero/DET/Casson or full theorem completion.',binder_sha256=sha(__file__))
(r/'VERIFICATION.json').write_text(json.dumps(v,indent=2)+'\n')
print(json.dumps({k:v[k] for k in ['status','owned','private','generated','actual_closure','official_compiler_calls','failed_attempts','guard_hits']},indent=2))
