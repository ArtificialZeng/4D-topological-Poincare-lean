#!/usr/bin/env python3
"""Exact source, receipt and first-provider binding; no compiler/Git/subprocess/network."""
import datetime,hashlib,json,pathlib,re
r=pathlib.Path(__file__).resolve().parent.parent
sha=lambda p:hashlib.sha256(pathlib.Path(p).read_bytes()).hexdigest()
read=lambda p:json.loads(pathlib.Path(p).read_text())
e=read(r/'environment/environment.json');b=read(r/'environment/BASELINE.json')
parent=read(r/'environment/parent_environment.json');paths=[pathlib.Path(p) for p in e['LEAN_PATH'].split(':')];pp=[pathlib.Path(p) for p in parent['LEAN_PATH'].split(':')]
assert sha(b['parent_environment'])==sha(r/'environment/parent_environment.json')==b['parent_environment_sha256']=='6955bbd80bcf30697358a4f20898ba9db70cd2baa06a4ff632c02187d90b12d1'
assert paths==[r/'objects',r/'source']+pp
assert e['watchdog']==parent['watchdog'] and e['explicit_module_aliases']==parent['explicit_module_aliases']
assert e['watchdog']['timeout_seconds']==240 and e['watchdog']['rss_limit_bytes']==8589934592
assert sha(r/'environment/build.py')==b['official_driver_sha256']=='cc8227c4866850cc34fb638246c831ed4f67434ffff170114c96ed60c1aca557'
assert sha(r/'environment/environment.json')==b['environment_sha256']=='1cd6924044d4840b385817a681ca8994e3ffadea6d7b481dede32db212643bc3'
assert sha(r/'source/OriginalTwoCapUnitNativeTarget.lean')==b['raw_source_sha256']=='516e59b65de07c0902a0a739e2478c97a8b07a45361a3e1085ebca7ddd2c71b2'
assert sha(r/'objects/OriginalTwoCapUnitNativeTarget.olean')==b['raw_object_sha256']=='d06cc63208fccc2facba56c423aed2260bb8c76d5d350023efe9c97bde12283d'
assert sha(r/'source/OriginalTwoCapUnitNativeLiteral.lean')==b['literal_source_sha256']=='640e07a9087b151efdbd52b1ce05c39d56df86a799054415302c126e7e808e33'
assert sha(r/'objects/OriginalTwoCapUnitNativeLiteral.olean')==b['literal_object_sha256']=='32ab33bfb0913d6ddc0a43c98b6c637dc4dfb4a8cfc94bd4696b1b576508a940'
def first(m,ps=paths):
 f=m.replace('.','/')+'.olean'
 return next(p/f for p in ps if (p/f).is_file())
def bind(m,s,o,own=False):
 candidates=[]
 for p in (s.parent.parent/'build').glob(m+'-*.json'):
  d=read(p)
  if d.get('exit_code')==0 and d.get('source_sha256')==sha(s) and d.get('olean_sha256')==sha(o):candidates.append((p,d))
 assert candidates,('missing selected exact source/object successful receipt',m,str(s),str(o))
 p,d=max(candidates,key=lambda x:x[0].name)
 assert sha(s)==d['source_sha256']==d['source_sha256_after']==d['source_snapshot_sha256']==sha(d['source_snapshot'])
 assert pathlib.Path(d['source_snapshot']).read_bytes()==s.read_bytes()
 assert sha(d['log_path'])==d['log_sha256']
 legacy=[]
 if 'environment_snapshot' in d:
  assert sha(d['environment_snapshot'])==d['environment_sha256']==d['environment_sha256_after']
  assert d['raw_exit_code']==0 and not d['watchdog_reason'] and '-DmaxHeartbeats=8000000' in d['command']
 else:
  assert not own and m in {'CompressionSphere','CompressionSphereTarget','IncomingMarkedChartConsumer'}
  assert d['exit_code']==0 and d['watchdog_kill'] is None and '-DmaxHeartbeats=8000000' in d['command']
  legacy=['Historical receipt has exact source/object/log/source-snapshot digests, but no archived environment snapshot, after-environment digest, raw-exit field or official-driver digest. Current legacy environment is pinned separately; no historical environment/driver equivalence or fresh rebuild is claimed.']
 log=pathlib.Path(d['log_path']).read_text();warnings=log.count('warning:')
 assert not re.search(r'error:|sorryAx',log)
 if own:
  assert warnings==0 and d['environment_sha256']==sha(r/'environment/environment.json')
  assert d['wrapper_sha256']==sha(r/'environment/build.py')
 return dict(module=m,source=str(s),source_sha256=sha(s),first_object=str(o),object_sha256=sha(o),receipt=str(p),receipt_sha256=sha(p),source_snapshot=d['source_snapshot'],source_snapshot_sha256=sha(d['source_snapshot']),log=d['log_path'],log_sha256=d['log_sha256'],environment_snapshot=d.get('environment_snapshot'),environment_sha256=d['environment_sha256'],current_provider_environment_sha256=sha(d['environment']) if pathlib.Path(d['environment']).is_file() else None,wrapper_sha256=d.get('wrapper_sha256'),warnings=warnings,exact_historical_source_object_digest=True,legacy_limits=legacy,rebuilt_by_this_scope=own)
owned=sorted(p.stem for p in (r/'source').glob('*.lean'));assert owned==['AuditOriginalTwoCapUnitNative','OriginalTwoCapUnitNativeCore','OriginalTwoCapUnitNativeLiteral','OriginalTwoCapUnitNativeMain','OriginalTwoCapUnitNativeTarget']
accepted=[]
for m in owned:
 s=r/'source'/(m+'.lean');o=first(m)
 assert o==r/'objects'/(m+'.olean') and not any((p/(m+'.olean')).is_file() for p in pp),('own module shadowing',m)
 accepted.append(bind(m,s,o,True))
gate=next(p for p in accepted if p['module']=='AuditOriginalTwoCapUnitNative');log=pathlib.Path(gate['log']).read_text()
g=re.search(r'ALL (\d+) private (\d+) generated (\d+) CLOSURE (\d+) SUPPLIERS (\d+) EXACT_TARGETS (\d+) LITERALS (\d+) STD3',log);assert g
assert int(g[6])==int(g[7])==2
assert len(re.findall(r'^SUPPLIED ',log,re.M))==len(re.findall(r'^LITERAL ',log,re.M))==2
uses=re.findall(r'^USES (.+)$',log,re.M);assert len(set(uses))==len(uses)==int(g[5])==14
markers=['SAME_ORIGINAL_FULL_F_G_WITNESS_ACTUAL_PSI_ENDPOINT_NATIVE_TORUS_BETA_CONVERSION_EXPANDED_SOURCE_SAME_FIXED_PROFILE_ALL_CAPS_ACTUAL_SPHERE_G_NATIVE_UNIT','REAL_NONCAP_LEDGER_TRUE_NATIVE_KERNEL_TRANSPORT_NOT_RADIAL_CONCLUSION_NOT_SMALL_C_SOURCE_NEW_FILLING_PROFILES_SIGNS_WHITNEY_OR_FULL_THEOREM']
assert all(x in log for x in markers)
allowed={'Lean.Name.anonymous','Lean.Name.str','Nat.repr','List.attachWith','Array.foldlM'}
runtime=[dict(constant=a,implementation=b) for a,b in re.findall(r'^INHERITED_CORE_IMPLEMENTATION (\S+) (\S+)$',log,re.M)]
assert all(x['constant'] in allowed for x in runtime)
audit=(r/'source/AuditOriginalTwoCapUnitNative.lean').read_text()
assert 'if ci.isUnsafe || ci.isPartial then' in audit
assert 'unless coreRuntime.contains n do throwError "Replaced mathematical closure {n} {imp}"' in audit
assert all('`'+n in audit for n in allowed)
providers=[];libraries=[]
primary=pathlib.Path('/Users/zeng/.codex/.chatgpt-projects/g-p-6ad1415d97d4819196422fe58fd19182/stable435')
for m in sorted(set(re.findall(r'^PROVIDER (\S+) ',log,re.M))-set(owned)):
 o=first(m);assert first(m,pp)==o
 if m.startswith(('DifferentialGeometry.','Mathlib.')):
  s=primary/('differential-geometry' if m.startswith('DifferentialGeometry.') else 'formal/.lake/packages/mathlib')/(m.replace('.','/')+'.lean');assert s.is_file()
  libraries.append(dict(module=m,current_primary_source=str(s),source_sha256=sha(s),actual_first_object=str(o),object_sha256=sha(o),limitation='Current primary source and inherited object pinned separately. No fresh library compilation or historical source-object equivalence claimed.'))
 else:
  s=o.resolve().parent.parent/'source'/(m+'.lean');assert s.is_file(),('missing selected primary source',m,str(o))
  providers.append(bind(m,s,o))
raw=(r/'source/OriginalTwoCapUnitNativeTarget.lean').read_text();literal=(r/'source/OriginalTwoCapUnitNativeLiteral.lean').read_text();main=(r/'source/OriginalTwoCapUnitNativeMain.lean').read_text();core=(r/'source/OriginalTwoCapUnitNativeCore.lean').read_text()
norm=lambda x:re.sub(r'\s+','',x)
prop=raw.split('(ψ : OpenPartialHomeomorph (ℝ × ℝ) (OriginalExpandedDisk T w)) : Prop :=\n',1)[1].split('\n\n/-- Internal',1)[0]
sel=raw.split('def selectedTwoCapUnitNativeTarget : Prop :=\n',1)[1].split('\n\n/-- The SAME',1)[0]
orig=raw.split('def originalTwoCapUnitNativeFromWitnessTarget : Prop :=\n',1)[1].split('\n\nend ',1)[0]
expand=lambda body:body.replace('selectedUnitNativeProperty T hT w g ψ','(\n'+''.join('        '+line+'\n' for line in prop.splitlines())+'      )')
sl=literal.split('def selectedTwoCapUnitNativeLiteral : Prop :=\n',1)[1].split('\n\ndef originalTwoCapUnitNativeFromWitnessLiteral',1)[0]
ol=literal.split('def originalTwoCapUnitNativeFromWitnessLiteral : Prop :=\n',1)[1].split('\n\ntheorem selectedTwoCapUnitNative_full_expansion',1)[0]
sm=main.split('theorem actual_selected_two_cap_unit_native_literal :\n',1)[1].split(' :=\n  actual_selected_two_cap_unit_native',1)[0]
om=main.split('theorem actual_original_two_cap_unit_native_literal :\n',1)[1].split(' :=\n  actual_original_two_cap_unit_native',1)[0]
assert norm(expand(sel))==norm(sl)==norm(sm)
assert norm(expand(orig))==norm(ol)==norm(om)
assert 'Iff.rfl' in literal
for x in ['OriginalImmersionWitness T hT w F g →','OriginalImmersionWitness T hT w F g ∧','(1/8,7/36)∈ψ.source','sourcePlaneDet','nativeTrack c neg','MDifferentiableAt 𝓘(ℝ,E2) JFour','OriginalSingleTorusIncidence c','selectedUnitNativeProperty T hT w g ψ']:
 assert x in orig,('lost full original endpoint/witness field',x)
for x in ['ContMDiff SphereModel JFour ∞ S','Injective (mfderiv SphereModel JFour S p)','NativeSheetTransverse SphereModel 𝓘(ℝ,E2) S','diskChartedC3 T w (fun y : OriginalExpandedDisk T w=>g (y:ℂ)) ψ','p nativeCrossing','∀ (q : CellBoundary 3) (y : OriginalExpandedDisk T w)']:
 assert x in prop,('lost actual selected sphere/g-native output',x)
for x in ['actual_fixed_profile_cap_rank','two_cap_sphere_smooth','two_cap_sphere_rank','two_cap_middle_eq','actual_selected_two_cap_noncap_ledger','native_opposing_transverse_from_central','have hshape := hWitness','rcases hshape with','hinc,ψ,hψsrc,hψcross,hψform,hpos,hgerm,hmd,hNative','rw [←ActualImmersedOpposingCapPreparation.betaPt_eq_neg_crossing] at hincβ hNativeβ','⟨ψ,hψsrc,hψcross,hψform,hpos,hgerm,hmd,hNativeβ,hincβ,?_⟩','selectedTwoCapUnitNativeTarget_holds T hT w g hgcont ψ hincβ hNativeβ']:
 assert x in core,('lost actual native-unit proof step',x)
assert 'twoLiftOpposingTransverseTarget_holds' not in core and 'actualTwoLiftCompressionTarget_holds' not in core
for m in owned:
 code=(r/'source'/(m+'.lean')).read_text();code=re.sub(r'/\-.*?\-/','',code,flags=re.S);code=re.sub(r'--[^\n]*','',code);code=re.sub(r'#print axioms[^\n]*','',code)
 code=re.sub(r'"[^"]*"','',code)
 assert not re.search(r'\b(?:sorry|admit|sorryAx|axiom|unsafe|partial|implemented_by)\b',code),('unsafe selected code token',m)
parentV=pathlib.Path(b['parent_environment']).parent.parent/'VERIFICATION.json';assert parentV.is_file()
pv=read(parentV)
attempts=[]
for p in sorted((r/'build').glob('*-*.json')):
 if not re.fullmatch(r'[A-Za-z][A-Za-z0-9_]*-[0-9]{3,}\.json',p.name):continue
 d=read(p);lg=pathlib.Path(d['log_path']).read_text()
 assert sha(d['source_snapshot'])==d['source_snapshot_sha256']==d['source_sha256']==d['source_sha256_after']
 assert sha(d['log_path'])==d['log_sha256'] and sha(d['environment_snapshot'])==d['environment_sha256']==d['environment_sha256_after']==sha(r/'environment/environment.json')
 assert d['wrapper_sha256']==sha(r/'environment/build.py')
 attempts.append(dict(receipt=str(p),receipt_sha256=sha(p),source_sha256=d['source_sha256'],exit_code=d['exit_code'],watchdog_reason=d['watchdog_reason'],warnings=lg.count('warning:'),accepted_current=any(a['receipt']==str(p) for a in accepted)))
v=dict(status='ACTUAL_SAME_ORIGINAL_TWO_CAP_UNIT_NATIVE_SOURCE_BOUND_STD3',task='CX-ORIGINAL-TWO-CAP-UNIT-NATIVE-20261106',at=datetime.datetime.now(datetime.timezone.utc).isoformat(),accepted=accepted,owned=int(g[1]),private=int(g[2]),generated=int(g[3]),actual_closure=int(g[4]),suppliers=uses,exact_targets=2,full_literals=2,standard_axioms=['propext','Classical.choice','Quot.sound'],actual_runtime_mappings=runtime,runtime_whitelist=sorted(allowed),selected_providers=providers,selected_library_pins=libraries,parent_verification=str(parentV),parent_verification_sha256=sha(parentV),parent_status=pv.get('status'),parent_historical_provenance_limits_preserved=True,parent_environment_sha256=sha(r/'environment/parent_environment.json'),environment_sha256=sha(r/'environment/environment.json'),driver_sha256=sha(r/'environment/build.py'),own_two_plus_entire_parent_exact=True,new_provider_paths=False,aliases_unchanged=True,raw_freeze_root_reported=b['raw_freeze_proof_git_root_reported'],raw_source_integration_root_reported=b['raw_source_integration_git_root_reported'],raw_source_sha256=sha(r/'source/OriginalTwoCapUnitNativeTarget.lean'),complete_raw_literal_whitespace_match=True,watchdog=e['watchdog'],lean_binary_sha256=sha(e['lean']),official_compiler_calls=len(attempts),failed_attempts=sum(a['exit_code']!=0 for a in attempts),guard_hits=sum(bool(a['watchdog_reason']) for a in attempts),historical_warnings=sum(a['warnings'] for a in attempts),attempts_preserved=attempts,source_semantics_hooks=dict(same_full_OriginalImmersionWitness_returned=True,actual_endpoint_psi_extracted_once=True,all_endpoint_source_value_positiveDet_germ_mdiff_native_fields_retained=True,real_beta_conversion=True,singleton_and_native_torus_inputs_eliminated_from_same_witness=True,actual_expanded_source_not_smaller_cut=True,same_fixed_profiles_all_independent_caps=True,sphere_smooth_rank_central_marks_from_real_baseline=True,actual_noncap_ledger_reused=True,actual_g_diskChartedC3_native_unit=True,generic_native_kernel_transport_reused=True,no_new_filling_or_profile=True,no_wanted_sphere_transversality_input=True),Git_operations=False,new_models=False,whole_library_rebuilt=False,independent_review_claimed=False,original_theorem_complete=False,scope_boundary='Internal selected-old-torus interface plus actual SAME full OriginalImmersionWitness adapter, preserving F/g/psi and deriving native reserved unit transversality of the fixed-profile two-cap sphere to actual diskChartedC3(g,psi) on expanded original source. No new filling/profiles/small-cut source, residual signs/labels/Whitney or full original theorem.',binder_sha256=sha(__file__))
(r/'VERIFICATION.json').write_text(json.dumps(v,indent=2)+'\n')
print(json.dumps({k:v[k] for k in ['status','owned','private','generated','actual_closure','official_compiler_calls','failed_attempts','guard_hits']},indent=2))
