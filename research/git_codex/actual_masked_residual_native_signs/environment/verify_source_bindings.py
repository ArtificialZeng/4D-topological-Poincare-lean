#!/usr/bin/env python3
"""Exact local source/receipt/first-provider binding; no compiler/Git/network."""
import datetime,hashlib,json,pathlib,re
r=pathlib.Path(__file__).resolve().parent.parent
sha=lambda p:hashlib.sha256(pathlib.Path(p).read_bytes()).hexdigest()
read=lambda p:json.loads(pathlib.Path(p).read_text())
e=read(r/'environment/environment.json');b=read(r/'environment/BASELINE.json')
parentpath=pathlib.Path(e['parent_environment']['path']);parent=read(r/'environment/parent_environment.json')
paths=[pathlib.Path(p) for p in e['LEAN_PATH'].split(':')];pp=[pathlib.Path(p) for p in parent['LEAN_PATH'].split(':')]
assert sha(parentpath)==sha(r/'environment/parent_environment.json')==b['parent_environment_sha256']=='b540c3aca476d93c96f74d26e1f5586c113735c63da684ddb7727f0c88175b69'
suffix=[pathlib.Path('/Users/zeng/Lean4D-worktrees/codex-desk/research/git_codex/actual_masked_finite_chart_control')/x for x in ['objects','source']]
assert e['explicit_after_parent_paths']==list(map(str,suffix))
assert paths==[r/'objects',r/'source']+pp+suffix
assert e['watchdog']==parent['watchdog'] and e['explicit_module_aliases']==parent['explicit_module_aliases']
assert e['watchdog']['timeout_seconds']==240 and e['watchdog']['rss_limit_bytes']==8589934592
assert sha(r/'environment/build.py')==b['driver_sha256']=='cc8227c4866850cc34fb638246c831ed4f67434ffff170114c96ed60c1aca557'
assert sha(r/'environment/environment.json')==b['environment_sha256']=='c3d58e0d725e1e8a446dd0bfb8423213b1b99bbe354533f633d1523caae916a6'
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
assert owned==['AuditMaskedResidualNativeSigns','MaskedResidualNativeSignsConstancy','MaskedResidualNativeSignsCore','MaskedResidualNativeSignsGerms','MaskedResidualNativeSignsLiteral','MaskedResidualNativeSignsMain','MaskedResidualNativeSignsTarget']
accepted=[]
for m in owned:
 s=r/'source'/(m+'.lean');o=first(m)
 assert o==r/'objects'/(m+'.olean') and not any((p/(m+'.olean')).is_file() or (p/(m+'.lean')).is_file() for p in pp+suffix),('own module collision',m)
 accepted.append(bind(m,s,o,True))
gate=next(p for p in accepted if p['module']=='AuditMaskedResidualNativeSigns');log=pathlib.Path(gate['log']).read_text()
g=re.search(r'ALL (\d+) private (\d+) generated (\d+) CLOSURE (\d+) SUPPLIERS (\d+) EXACT_TARGETS (\d+) LITERALS (\d+) STD3',log);assert g
assert int(g[6])==int(g[7])==1
assert len(re.findall(r'^SUPPLIED ',log,re.M))==len(re.findall(r'^LITERAL ',log,re.M))==1
uses=re.findall(r'^USES (.+)$',log,re.M);assert len(set(uses))==len(uses)==int(g[5])==19
markers=['OLD_CHI_E_G_Q_ACTUAL_FIXED_CHARTS_UNITS_BEFORE_ALL_PARAMETERS_TRUE_NATIVE_POINT_NONSINGULAR_WRITTEN_DERIVATIVE_C0_CONNECTED_BALL_CONSTANCY','TRUE_HEMISPHERE_INVERSE_SOURCES_OPEN_DEEP_CAP_SOURCE_GERMS_REAL_PHYSICAL_HITS_ARBITRARY_OUTWARD_POSITIVE_FRAME_LOWER_MINUS_NU_UPPER_PLUS_NU_NOT_GLOBAL_ORIENTATION_WHITNEY_ZERO']
assert all(x in log for x in markers)
allowed={'Lean.Name.anonymous','Lean.Name.str','Nat.repr','List.attachWith','Array.foldlM'}
runtime=[dict(constant=a,implementation=b) for a,b in re.findall(r'^INHERITED_CORE_IMPLEMENTATION (\S+) (\S+)$',log,re.M)]
assert all(x['constant'] in allowed for x in runtime)
audit=(r/'source/AuditMaskedResidualNativeSigns.lean').read_text()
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
raw=(r/'source/MaskedResidualNativeSignsTarget.lean').read_text();literal=(r/'source/MaskedResidualNativeSignsLiteral.lean').read_text();main=(r/'source/MaskedResidualNativeSignsMain.lean').read_text();core=(r/'source/MaskedResidualNativeSignsCore.lean').read_text();germs=(r/'source/MaskedResidualNativeSignsGerms.lean').read_text();constancy=(r/'source/MaskedResidualNativeSignsConstancy.lean').read_text()
norm=lambda x:re.sub(r'\s+','',x)
rbody=raw.split('def maskedResidualNativeSignsTarget : Prop :=\n',1)[1].split('\n\nend ',1)[0]
lbody=literal.split('def maskedResidualNativeSignsFullLiteral : Prop :=\n',1)[1].split('\n\ntheorem maskedResidualNativeSigns_full_literal',1)[0]
mbody=main.split('theorem actual_masked_residual_native_signs_literal :\n',1)[1].split(' := actual_masked_residual_native_signs',1)[0]
assert norm(rbody)==norm(lbody)==norm(mbody) and 'Iff.rfl' in literal
for x in ['(ActualCapCoordHemisphereIdentification.lowerHomeomorph.symm','(ActualCapCoordHemisphereIdentification.upperHomeomorph.symm','e (negParameter v)','(_Q : FiniteMixedPlumbingFamily','(_hχrange : ∀ z : ℂ,χ z∈Icc (0:ℝ) 1)','∃ charts : oldMixed cap g C','∃ nu : oldMixed cap g C → ℤ','(∀ j,nu j=1 ∨ nu j= -1)','nativeChartPlaneCoefficient (charts j) (maskedParallel G χ v.val) g','nativeChartPlaneCoefficient (charts j) (maskedParallel G χ (-v.val)) g','Continuous (fun v : ball (0:ℂ) eta=>','S =ᶠ[𝓝 qL]','S =ᶠ[𝓝 qU]','ActualCompressionCapSign.positiveFrame qL u w','ActualCompressionCapSign.positiveFrame qU u w','hL u w= -nu j','hU u w=nu j']:
 assert x in raw,('lost actual old-data/native/true-source/output field',x)
assert raw.index('∃ nu :')<raw.index('(∀ (ao κ : ℝ)')
for x in ['actual_masked_finite_chart_control X cap g C hC P G Q','maskedParallel_smooth hcap G χ hχ hχrange hsupport','actual_native_chart_mixed_nonsingular X (charts j)','writtenDet_continuous (B j) (hDg j)','(hrank v j).2.2','nativeChartPlaneCoefficient_eq_written','let nu (j : oldMixed cap g C) : ℤ := ((SignType.sign (D j zero) : SignType) : ℤ)','(hrank zero j).2.1','ball_nonzero_sign_eq (D j)','selected_foot_deep G χ ao hprotected','actual_inverse_sources es v j','selectedSphere_lower_germ','selectedSphere_upper_germ','actual_native_chart_mixed_coefficient.2 X','nativeCoefficient_source_eq (charts j)']:
 assert x in core,('lost actual supplied-geometry/native/constancy proof step',x)
for x in ['isOpen_lt original_sh_smooth.continuous','original_capCoord_smooth.continuous.norm','filter_upwards [ho.mem_nhds ⟨hp,hz⟩]','selectedSphere_lower_value','selectedSphere_upper_value','lowerHomeomorph_inverse_coordinate','upperHomeomorph_inverse_coordinate','hemisphere_inverse_strict']:
 assert x in germs,('lost actual source-neighborhood/inverse proof',x)
for x in ['hB.clm_apply continuous_const','Continuous.matrix_det','intermediate_value_univ x y hD','hne z hz','Subtype.preconnectedSpace (convex_ball','continuous_nonzero_sign_eq D hD hne a b']:
 assert x in constancy,('lost actual written-continuity/connected-ball proof',x)
absent=['NativeTubeRoleCoefficientTarget','NativeTubeRoleLocalHomology','NativeTubeRoleNormalDictionary','NativeTubeRoleOrientationDictionary']
for m in absent:
 assert not any((p/(m+'.olean')).is_file() for p in paths)
 assert not any(('import '+m) in (r/'source'/(q+'.lean')).read_text() for q in owned)
for m in owned:
 code=(r/'source'/(m+'.lean')).read_text();code=re.sub(r'/\-.*?\-/','',code,flags=re.S);code=re.sub(r'--[^\n]*','',code);code=re.sub(r'#print axioms[^\n]*','',code);code=re.sub(r'"[^"]*"','',code)
 assert not re.search(r'\b(?:sorry|admit|sorryAx|axiom|unsafe|partial|implemented_by)\b',code),('unsafe selected code token',m)
parentV=parentpath.parent.parent/'VERIFICATION.json';assert parentV.is_file();pv=read(parentV)
donorV=suffix[0].parent/'VERIFICATION.json';assert donorV.is_file()
assert sha(donorV)=='bc1895d0c87bd89c0748f387e8b11af514c0fda7b60edf8a89003c065aa673ad'
attempts=[]
for p in sorted((r/'build').glob('*-*.json')):
 if not re.fullmatch(r'[A-Za-z][A-Za-z0-9_]*-[0-9]{3,}\.json',p.name):continue
 d=read(p);lg=pathlib.Path(d['log_path']).read_text()
 assert sha(d['source_snapshot'])==d['source_snapshot_sha256']==d['source_sha256']==d['source_sha256_after']
 assert sha(d['log_path'])==d['log_sha256'] and sha(d['environment_snapshot'])==d['environment_sha256']==d['environment_sha256_after']==sha(r/'environment/environment.json')
 assert d['wrapper_sha256']==sha(r/'environment/build.py')
 attempts.append(dict(receipt=str(p),receipt_sha256=sha(p),source_sha256=d['source_sha256'],exit_code=d['exit_code'],watchdog_reason=d['watchdog_reason'],warnings=lg.count('warning:'),accepted_current=any(a['receipt']==str(p) for a in accepted)))
v=dict(status='ACTUAL_MASKED_RESIDUAL_NATIVE_SIGNS_SOURCE_BOUND_STD3',task='CX-MASKED-RESIDUAL-NATIVE-SIGNS-20261106',at=datetime.datetime.now(datetime.timezone.utc).isoformat(),accepted=accepted,owned=int(g[1]),private=int(g[2]),generated=int(g[3]),actual_closure=int(g[4]),suppliers=uses,exact_targets=1,full_literals=1,combined_plane_and_sphere_endpoint_contract=True,standard_axioms=['propext','Classical.choice','Quot.sound'],actual_runtime_mappings=runtime,runtime_whitelist=sorted(allowed),selected_providers=providers,parent_verification=str(parentV),parent_verification_sha256=sha(parentV),parent_status=pv.get('status'),corrected_finite_chart_verification=str(donorV),corrected_finite_chart_verification_sha256=sha(donorV),parent_historical_provenance_limits_preserved=True,parent_environment_sha256=sha(r/'environment/parent_environment.json'),environment_sha256=sha(r/'environment/environment.json'),driver_sha256=sha(r/'environment/build.py'),own_two_plus_entire_parent_and_authorized_suffix_exact=True,explicit_after_parent_paths=list(map(str,suffix)),authorized_nonshadowing_suffix_only=True,aliases_unchanged=True,raw_freeze_root_reported=b['root_freeze_proof'],raw_source_integration_root_reported=b['root_freeze_source_integration'],raw_source_sha256=sha(r/'source/MaskedResidualNativeSignsTarget.lean'),complete_raw_literal_whitespace_match=True,watchdog=e['watchdog'],lean_binary_sha256=sha(e['lean']),official_compiler_calls=len(attempts),failed_attempts=sum(a['exit_code']!=0 for a in attempts),guard_hits=sum(bool(a['watchdog_reason']) for a in attempts),historical_warnings=sum(a['warnings'] for a in attempts),attempts_preserved=attempts,absent_reference_modules=absent,source_semantics_hooks=dict(actual_old_chi_e_G_Q_retained=True,charts_and_computed_units_before_all_v=True,actual_fixed_finite_chart_producer_consumed=True,actual_native_point_nonsingularity_consumed=True,written_derivative_C0_internally_from_fixed_chart_producer=True,determinant_nonzero_and_units_from_true_native_mixed_transversality=True,connected_complex_ball_IVT_actually_instantiated=True,nu_is_computed_sign_D_at_zero=True,empty_old_label_family_supported=True,true_hemisphere_inverse_sources=True,protected_support_gives_strict_deep_foot_norm=True,genuine_open_source_neighborhood_cap_germs=True,actual_L1_native_fiber_transport_dictionary=True,every_outward_positive_frame_lower_minus_nu_upper_plus_nu=True,no_new_physical_endpoint_reflection=True,no_global_orientation_frame_continuity_or_Whitney_zero_assumption=True),Git_operations=False,new_models=False,whole_library_rebuilt=False,independent_review_claimed=False,original_theorem_complete=False,scope_boundary='Actual same-chi/e/G old-data fixed-chart native sign constancy and genuine sphere-times-complex lower-minus-nu/upper-plus-nu endpoint opposition on true inverse sources and source germs; no global orientation, physical endpoint reflection, labels, clean arcs, Whitney/DET/Casson or original theorem completion.',binder_sha256=sha(__file__))
(r/'VERIFICATION.json').write_text(json.dumps(v,indent=2)+'\n')
print(json.dumps({k:v[k] for k in ['status','owned','private','generated','actual_closure','official_compiler_calls','failed_attempts','guard_hits']},indent=2))
