#!/usr/bin/env python3
"""Exact local source/receipt/first-provider binding; no compiler/Git/network."""
import datetime,hashlib,json,pathlib,re
r=pathlib.Path(__file__).resolve().parent.parent
sha=lambda p:hashlib.sha256(pathlib.Path(p).read_bytes()).hexdigest()
read=lambda p:json.loads(pathlib.Path(p).read_text())
e=read(r/'environment/environment.json');b=read(r/'environment/BASELINE.json')
parentpath=pathlib.Path(e['parent_environment']['path']);parent=read(r/'environment/parent_environment.json')
paths=[pathlib.Path(p) for p in e['LEAN_PATH'].split(':')];pp=[pathlib.Path(p) for p in parent['LEAN_PATH'].split(':')]
assert sha(parentpath)==sha(r/'environment/parent_environment.json')==b['parent_environment_sha256']=='c50ef2f7d80e424446ab192ac9e1582448172392563172c903ce16bac2c9c342'
suffix=[]
assert e['explicit_after_parent_paths']==[]
assert paths==[r/'objects',r/'source']+pp
assert e['watchdog']==parent['watchdog'] and e['explicit_module_aliases']==parent['explicit_module_aliases']
assert e['watchdog']['timeout_seconds']==240 and e['watchdog']['rss_limit_bytes']==8589934592
assert sha(r/'environment/build.py')==b['driver_sha256']=='cc8227c4866850cc34fb638246c831ed4f67434ffff170114c96ed60c1aca557'
assert sha(r/'environment/environment.json')==b['environment_sha256']=='b723f3073eb7eac24f22c121eb941cea786da4406076d5729c40bb410d8e096d'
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
assert owned==['AuditNativeSpherePlaneCoefficientUnit','NativeSpherePlaneCoefficientUnitCore','NativeSpherePlaneCoefficientUnitLiteral','NativeSpherePlaneCoefficientUnitMain','NativeSpherePlaneCoefficientUnitTarget']
accepted=[]
for m in owned:
 s=r/'source'/(m+'.lean');o=first(m)
 assert o==r/'objects'/(m+'.olean') and not any((p/(m+'.olean')).is_file() or (p/(m+'.lean')).is_file() for p in pp+suffix),('own module collision',m)
 accepted.append(bind(m,s,o,True))
gate=next(p for p in accepted if p['module']=='AuditNativeSpherePlaneCoefficientUnit');log=pathlib.Path(gate['log']).read_text()
g=re.search(r'ALL (\d+) private (\d+) generated (\d+) CLOSURE (\d+) SUPPLIERS (\d+) EXACT_TARGETS (\d+) LITERALS (\d+) STD3',log);assert g
assert int(g[6])==int(g[7])==1
assert len(re.findall(r'^SUPPLIED ',log,re.M))==len(re.findall(r'^LITERAL ',log,re.M))==1
uses=re.findall(r'^USES (.+)$',log,re.M);assert len(set(uses))==len(uses)==int(g[5])==13
markers=['ACTUAL_NATIVE_PRODUCT_DIFFERENCE_SURJECTIVE_POSITIVE_FRAME_SPANS_SAME_PHYSICAL_TANGENT_TRANSPORT_NATIVE_JOINT_MATRIX_DET_NONZERO','EVERY_OUTWARD_POSITIVE_FRAME_EXISTING_GLOBAL_ORIENTATION_COEFFICIENT_ONE_OR_MINUS_ONE_NO_DEEP_CAP_GERM_OR_DESIRED_DET_INPUT']
assert all(x in log for x in markers)
allowed={'Lean.Name.anonymous','Lean.Name.str','Nat.repr','List.attachWith','Array.foldlM'}
runtime=[dict(constant=a,implementation=b) for a,b in re.findall(r'^INHERITED_CORE_IMPLEMENTATION (\S+) (\S+)$',log,re.M)]
assert all(x['constant'] in allowed for x in runtime)
audit=(r/'source/AuditNativeSpherePlaneCoefficientUnit.lean').read_text()
assert 'if ci.isUnsafe || ci.isPartial then' in audit
assert 'unless coreRuntime.contains n do throwError "Replaced mathematical closure {n} {imp}"' in audit
assert all('`'+n in audit for n in allowed)
providers=[]
for m in sorted((set(re.findall(r'^PROVIDER (\S+) ',log,re.M)) | {'NativeChartGlobalSignBridgeMain'}) - set(owned)):
 o=first(m);assert first(m,pp+suffix)==o
 s=o.resolve().parent.parent/'source'/(m+'.lean')
 if not s.is_file():
  assert m=='ActualIntersectionSignAlgebra'
  s=o.resolve().parent.parent/(m+'.lean')
 assert s.is_file(),('missing exact selected primary source',m,str(o))
 providers.append(bind(m,s,o))

ns='NativeSpherePlaneCoefficientUnit'
raw=(r/'source'/(ns+'Target.lean')).read_text()
literal=(r/'source'/(ns+'Literal.lean')).read_text()
main=(r/'source'/(ns+'Main.lean')).read_text()
core=(r/'source'/(ns+'Core.lean')).read_text()
target='nativeSpherePlaneCoefficientUnitTarget'
producer='actual_native_sphere_plane_coefficient_unit'
body=raw.split(f'def {target} : Prop :=\n',1)[1].split('\n\n#print',1)[0]
literal_body=literal.split(f'{target} ↔\n      (',1)[1].split(') := Iff.rfl',1)[0]
main_body=main.split(f'theorem {producer}_literal :\n',1)[1].split(f' := {producer}',1)[0]
assert body==literal_body==main_body
assert all(t in body for t in (
    'ManifoldOrientation JFour X 4', 'h : S p = g y', 'MDifferentiableAt SphereModel JFour S p',
    'MDifferentiableAt IPlane JFour g y', 'NativeMixedSurjectiveOn g S ({(y, p)} : Set MixedSpace)',
    'positiveFrame p u w', 'orientedSpherePlaneCoefficient oX S g p y h u w = 1 ∨',
    'orientedSpherePlaneCoefficient oX S g p y h u w = -1'))
assert all(t in core for t in (
    'outwardDet_source_factor', 'Matrix.mulVec_surjective_iff_isUnit', 'mfderiv_comp (y, p) hg',
    'mfderiv_comp (y, p) hS', 'hmix (y, p) (by simp) h.symm', 'tangentTransport_apply_native h.symm',
    'positive_frame_spans p u w hframe (-b)', 'jointMatrix (sphereNativeColumns S p u w) (planeNativeColumns S g p y h)',
    'nativeOrientationCorrection_unit oX (S p)', 'localSign_eq_one_or_neg_one'))
for m in owned:
    code=(r/'source'/(m+'.lean')).read_text()
    code=re.sub(r'/\-.*?\-/','',code,flags=re.S)
    code=re.sub(r'--[^\n]*|#print axioms[^\n]*|"[^"]*"','',code)
    assert not re.search(r'\b(?:sorry|admit|sorryAx|axiom|unsafe|partial|implemented_by)\b',code),m

parent_v=parentpath.parent.parent/'VERIFICATION.json'
assert sha(parent_v)==b['parent_verification_sha256']=='7ed33174931517597b5910094145dabc8d8850eff166cf0936d1b3cb5876c301'
attempts=[]
for p in sorted((r/'build').glob('*-*.json')):
    if not re.fullmatch(r'[A-Za-z][A-Za-z0-9_]*-[0-9]{3,}\.json',p.name):
        continue
    d=read(p)
    assert sha(d['source_snapshot'])==d['source_snapshot_sha256']==d['source_sha256']==d['source_sha256_after']
    assert sha(d['log_path'])==d['log_sha256']
    assert sha(d['environment_snapshot'])==d['environment_sha256']==d['environment_sha256_after']==sha(r/'environment/environment.json')
    assert d['wrapper_sha256']==sha(r/'environment/build.py')
    assert d['command'][0]==e['lean'] and '-DmaxHeartbeats=8000000' in d['command']
    attempts.append(dict(receipt=str(p),receipt_sha256=sha(p),source_sha256=d['source_sha256'],
        exit_code=d['exit_code'],watchdog_reason=d['watchdog_reason'],
        warnings=pathlib.Path(d['log_path']).read_text().count('warning:'),
        accepted_current=any(a['receipt']==str(p) for a in accepted)))
assert len(accepted)==len(owned)==5
assert all(a['warnings']==0 for a in accepted)
v=dict(status='ACTUAL_NATIVE_SPHERE_PLANE_COEFFICIENT_UNIT_SOURCE_BOUND_STD3',
    task=b['task'],at=datetime.datetime.now(datetime.timezone.utc).isoformat(),accepted=accepted,
    owned=int(g[1]),private=int(g[2]),generated=int(g[3]),actual_closure=int(g[4]),
    suppliers=uses,exact_targets=1,full_literals=1,
    standard_axioms=['propext','Classical.choice','Quot.sound'],
    actual_runtime_mappings=runtime,runtime_whitelist=sorted(allowed),selected_providers=providers,
    parent_verification=str(parent_v),parent_verification_sha256=sha(parent_v),
    parent_status=read(parent_v)['status'],parent_historical_provenance_limits_preserved=True,
    parent_environment_sha256=sha(r/'environment/parent_environment.json'),
    environment_sha256=sha(r/'environment/environment.json'),driver_sha256=sha(r/'environment/build.py'),
    own_two_plus_entire_parent_exact=True,explicit_after_parent_paths=[],aliases_unchanged=True,
    raw_freeze_root_reported=b['root_freeze_proof'],raw_source_integration_root_reported=b['root_freeze_source_integration'],
    raw_source_sha256=sha(r/'source'/(ns+'Target.lean')),complete_raw_literal_byte_match=True,
    watchdog=e['watchdog'],lean_binary_sha256=sha(e['lean']),official_compiler_calls=len(attempts),
    failed_attempts=sum(a['exit_code']!=0 for a in attempts),
    guard_hits=sum(bool(a['watchdog_reason']) for a in attempts),
    historical_warnings=sum(a['warnings'] for a in attempts),attempts_preserved=attempts,
    source_semantics_hooks=dict(actual_native_product_difference=True,outward_positive_frame_spans=True,
        same_physical_tangent_transport=True,actual_native_joint_matrix_det_nonzero=True,
        same_global_orientation_coefficient_unit_for_every_positive_frame=True,
        no_desired_determinant_compatibility_or_deep_cap_germ_input=True),
    Git_operations=False,new_models=False,whole_library_rebuilt=False,independent_review_claimed=False,
    original_theorem_complete=False,binder_sha256=sha(__file__))
(r/'VERIFICATION.json').write_text(json.dumps(v,indent=2)+'\n')
print(json.dumps({k:v[k] for k in ['status','owned','private','generated','actual_closure','official_compiler_calls','failed_attempts','guard_hits']},indent=2))
