#!/usr/bin/env python3
"""Exact local source/receipt/first-provider binding; no compiler/Git/network."""
import datetime,hashlib,json,pathlib,re
r=pathlib.Path(__file__).resolve().parent.parent
sha=lambda p:hashlib.sha256(pathlib.Path(p).read_bytes()).hexdigest()
read=lambda p:json.loads(pathlib.Path(p).read_text())
e=read(r/'environment/environment.json');b=read(r/'environment/BASELINE.json')
parentpath=pathlib.Path(e['parent_environment']['path']);parent=read(r/'environment/parent_environment.json')
paths=[pathlib.Path(p) for p in e['LEAN_PATH'].split(':')];pp=[pathlib.Path(p) for p in parent['LEAN_PATH'].split(':')]
assert sha(parentpath)==sha(r/'environment/parent_environment.json')==b['parent_environment_sha256']=='46e55ddf4b6b4a186c4bc95cee9cf73e206db10a3553d22e1c77709c43716875'
assert paths==[r/'objects',r/'source']+pp
assert e['watchdog']==parent['watchdog'] and e['explicit_module_aliases']==parent['explicit_module_aliases']
assert e['watchdog']['timeout_seconds']==240 and e['watchdog']['rss_limit_bytes']==8589934592
assert sha(r/'environment/build.py')==b['driver_sha256']=='cc8227c4866850cc34fb638246c831ed4f67434ffff170114c96ed60c1aca557'
assert sha(r/'environment/environment.json')==b['environment_sha256']=='5c4a18a701123069c6689cab871a3b8e2482b35c64b7f0fdfe5c61c8083e01b4'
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
assert owned==['AuditNativeChartMixedCoefficient','NativeChartMixedCoefficientCore','NativeChartMixedCoefficientFrames','NativeChartMixedCoefficientLiteral','NativeChartMixedCoefficientMain','NativeChartMixedCoefficientTarget']
accepted=[]
for m in owned:
 s=r/'source'/(m+'.lean');o=first(m)
 assert o==r/'objects'/(m+'.olean') and not any((p/(m+'.olean')).is_file() or (p/(m+'.lean')).is_file() for p in pp),('own module collision',m)
 accepted.append(bind(m,s,o,True))
gate=next(p for p in accepted if p['module']=='AuditNativeChartMixedCoefficient');log=pathlib.Path(gate['log']).read_text()
g=re.search(r'ALL (\d+) private (\d+) generated (\d+) CLOSURE (\d+) SUPPLIERS (\d+) EXACT_TARGETS (\d+) LITERALS (\d+) STD3',log);assert g
assert int(g[6])==int(g[7])==1
assert len(re.findall(r'^SUPPLIED ',log,re.M))==len(re.findall(r'^LITERAL ',log,re.M))==1
uses=re.findall(r'^USES (.+)$',log,re.M);assert len(set(uses))==len(uses)==int(g[5])==19
markers=['ACTUAL_NATIVE_MFDERIV_FIXED_PARTIAL_CHART_SAME_PHYSICAL_FIBER_TRANSPORT_WRITTEN_FRECHET_BRIDGE','ARBITRARY_OUTWARD_POSITIVE_NATIVE_SPHERE_FRAME_REAL_CAP_GERM_LOWER_MINUS_UPPER_PLUS_NOT_PHYSICAL_REFLECTION_GLOBAL_ORIENTATION_WHITNEY']
assert all(x in log for x in markers)
allowed={'Lean.Name.anonymous','Lean.Name.str','Nat.repr','List.attachWith','Array.foldlM'}
runtime=[dict(constant=a,implementation=b) for a,b in re.findall(r'^INHERITED_CORE_IMPLEMENTATION (\S+) (\S+)$',log,re.M)]
assert all(x['constant'] in allowed for x in runtime)
audit=(r/'source/AuditNativeChartMixedCoefficient.lean').read_text()
assert 'if ci.isUnsafe || ci.isPartial then' in audit
assert 'unless coreRuntime.contains n do throwError "Replaced mathematical closure {n} {imp}"' in audit
assert all('`'+n in audit for n in allowed)
providers=[]
for m in sorted(set(re.findall(r'^PROVIDER (\S+) ',log,re.M))-set(owned)):
 o=first(m);assert first(m,pp)==o
 s=o.resolve().parent.parent/'source'/(m+'.lean')
 if not s.is_file():
  assert m=='ActualIntersectionSignAlgebra'
  s=o.resolve().parent.parent/(m+'.lean')
 assert s.is_file(),('missing exact selected primary source',m,str(o))
 providers.append(bind(m,s,o))
raw=(r/'source/NativeChartMixedCoefficientTarget.lean').read_text();literal=(r/'source/NativeChartMixedCoefficientLiteral.lean').read_text();main=(r/'source/NativeChartMixedCoefficientMain.lean').read_text();core=(r/'source/NativeChartMixedCoefficientCore.lean').read_text();frames=(r/'source/NativeChartMixedCoefficientFrames.lean').read_text()
norm=lambda x:re.sub(r'\s+','',x)
rbody=raw.split('def nativeChartMixedCoefficientTarget : Prop :=\n',1)[1].split('\n\nend ',1)[0]
lbody=literal.split('def nativeChartMixedCoefficientFullLiteral : Prop :=\n',1)[1].split('\n\ntheorem nativeChartMixedCoefficient_full_literal',1)[0]
mbody=main.split('theorem actual_native_chart_mixed_coefficient_literal :\n',1)[1].split(' := actual_native_chart_mixed_coefficient',1)[0]
assert norm(rbody)==norm(lbody)==norm(mbody) and 'Iff.rfl' in literal
for x in ['![z.1.re,z.1.im,z.2.re,z.2.im]','(if j=0 then 1 else Complex.I)','(mfderiv JFour ICoord c (f x)).comp','ActualImmersionSelfPairs.tangentTransport h.symm','(mfderiv SphereModel JFour S p)','ActualCompressionCapSign.positiveFrame p u w','S =ᶠ[𝓝 p] f ∘ CompressionSphere.capCoord','(if CompressionSphere.sh p<0 then (-1:ℤ) else 1) *']:
 assert x in raw,('lost actual native definition/closed output',x)
for x in ['chart_tangentTransport c h.symm','c.contMDiffOn.contMDiffAt (c.open_source.mem_nhds hc)','mfderiv_comp x hdc','rw [mfderiv_eq_fderiv] at hd','cap_germ_derivative S f hf p hGerm','capCoordinateFrame_det_sign p hp u w hpositive','ActualIntersectionSign.localSign_sources_pos','ActualIntersectionSign.localSign_first_reversing','nativeChartMixedCoefficientTarget_holds']:
 assert x in core,('lost actual native/written or cap proof step',x)
for x in ['paired_positive_frames p hn','capD_of_X p r hr','capD_of_Y p s hs','coordinate_outward_cross','outwardDet_source_factor','complexCoordinateFrame_source_mul']:
 assert x in frames,('lost actual native outward frame/jet proof',x)
absent=['NativeTubeRoleCoefficientTarget','NativeTubeRoleLocalHomology','NativeTubeRoleNormalDictionary','NativeTubeRoleOrientationDictionary']
for m in absent:
 assert not any((p/(m+'.olean')).is_file() for p in paths)
 assert not any(('import '+m) in (r/'source'/(q+'.lean')).read_text() for q in owned)
for m in owned:
 code=(r/'source'/(m+'.lean')).read_text();code=re.sub(r'/\-.*?\-/','',code,flags=re.S);code=re.sub(r'--[^\n]*','',code);code=re.sub(r'#print axioms[^\n]*','',code);code=re.sub(r'"[^"]*"','',code)
 assert not re.search(r'\b(?:sorry|admit|sorryAx|axiom|unsafe|partial|implemented_by)\b',code),('unsafe selected code token',m)
parentV=parentpath.parent.parent/'VERIFICATION.json';assert parentV.is_file();pv=read(parentV)
attempts=[]
for p in sorted((r/'build').glob('*-*.json')):
 if not re.fullmatch(r'[A-Za-z][A-Za-z0-9_]*-[0-9]{3,}\.json',p.name):continue
 d=read(p);lg=pathlib.Path(d['log_path']).read_text()
 assert sha(d['source_snapshot'])==d['source_snapshot_sha256']==d['source_sha256']==d['source_sha256_after']
 assert sha(d['log_path'])==d['log_sha256'] and sha(d['environment_snapshot'])==d['environment_sha256']==d['environment_sha256_after']==sha(r/'environment/environment.json')
 assert d['wrapper_sha256']==sha(r/'environment/build.py')
 attempts.append(dict(receipt=str(p),receipt_sha256=sha(p),source_sha256=d['source_sha256'],exit_code=d['exit_code'],watchdog_reason=d['watchdog_reason'],warnings=lg.count('warning:'),accepted_current=any(a['receipt']==str(p) for a in accepted)))
v=dict(status='ACTUAL_NATIVE_CHART_MIXED_COEFFICIENT_SOURCE_BOUND_STD3',task='CX-NATIVE-CHART-MIXED-COEFFICIENT-20261106',at=datetime.datetime.now(datetime.timezone.utc).isoformat(),accepted=accepted,owned=int(g[1]),private=int(g[2]),generated=int(g[3]),actual_closure=int(g[4]),suppliers=uses,exact_targets=1,full_literals=1,raw_conjunction_clauses=2,standard_axioms=['propext','Classical.choice','Quot.sound'],actual_runtime_mappings=runtime,runtime_whitelist=sorted(allowed),selected_providers=providers,parent_verification=str(parentV),parent_verification_sha256=sha(parentV),parent_status=pv.get('status'),parent_historical_provenance_limits_preserved=True,parent_environment_sha256=sha(r/'environment/parent_environment.json'),environment_sha256=sha(r/'environment/environment.json'),driver_sha256=sha(r/'environment/build.py'),own_two_plus_entire_parent_exact=True,new_provider_paths=False,aliases_unchanged=True,raw_freeze_root_reported=b['root_freeze_proof'],raw_source_integration_root_reported=b['root_freeze_source_integration'],raw_source_sha256=sha(r/'source/NativeChartMixedCoefficientTarget.lean'),complete_raw_literal_whitespace_match=True,watchdog=e['watchdog'],lean_binary_sha256=sha(e['lean']),official_compiler_calls=len(attempts),failed_attempts=sum(a['exit_code']!=0 for a in attempts),guard_hits=sum(bool(a['watchdog_reason']) for a in attempts),historical_warnings=sum(a['warnings'] for a in attempts),attempts_preserved=attempts,absent_reference_modules=absent,source_semantics_hooks=dict(real_coordinate_order_re1_im1_re2_im2=True,complex_source_basis_1_i=True,actual_native_mfderiv_and_chart_derivative=True,physical_equality_same_fiber_transport=True,written_frechet_derivatives_proved_internally=True,only_actual_partial_chart_source_hit_required=True,actual_cap_source_germ_chain_rule=True,every_outward_positive_frame=True,lower_minus_one_upper_plus_one=True,paired_positive_frames_and_native_cap_jets_reused=True,source_change_sign_algebra_reused=True,no_physical_reflection_of_new_endpoints=True,no_global_orientation_or_frame_continuity_premise=True),Git_operations=False,new_models=False,whole_library_rebuilt=False,independent_review_claimed=False,original_theorem_complete=False,scope_boundary='Actual native sphere-times-complex local fixed-chart coefficient dictionary and all-outward-positive-frame cap comparison; no global orientation, pair sign continuation, physical endpoint reflection, Whitney/DET/Casson or original theorem completion.',binder_sha256=sha(__file__))
(r/'VERIFICATION.json').write_text(json.dumps(v,indent=2)+'\n')
print(json.dumps({k:v[k] for k in ['status','owned','private','generated','actual_closure','official_compiler_calls','failed_attempts','guard_hits']},indent=2))
