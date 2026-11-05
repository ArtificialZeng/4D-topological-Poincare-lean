#!/usr/bin/env python3
"""Exact source, receipt and first-provider binding; no compiler/Git/subprocess/network."""
import datetime,hashlib,json,pathlib,re
r=pathlib.Path(__file__).resolve().parent.parent
sha=lambda p:hashlib.sha256(pathlib.Path(p).read_bytes()).hexdigest()
read=lambda p:json.loads(pathlib.Path(p).read_text())
e=read(r/'environment/environment.json');b=read(r/'environment/BASELINE.json')
parent=read(r/'environment/parent_environment.json');paths=[pathlib.Path(p) for p in e['LEAN_PATH'].split(':')];pp=[pathlib.Path(p) for p in parent['LEAN_PATH'].split(':')]
assert sha(b['parent_environment'])==sha(r/'environment/parent_environment.json')==b['parent_environment_sha256']=='c4956c2b1cd8fc24b442e70211018da31945362c93081bd0cfbaa1e30c519558'
donor=read(r/'environment/DONOR_MANIFEST.json');dp=pathlib.Path(donor['donor'])
assert paths==[r/'objects',r/'source']+pp+[dp/'objects',dp/'source']
assert sha(dp/'VERIFICATION.json')==donor['verification_sha256']
for a in donor['accepted']:
 assert not any((p/(a['module']+'.olean')).is_file() for p in pp)
 assert sha(a['source'])==a['source_sha256'] and sha(a['first_object'])==a['object_sha256']
assert e['watchdog']==parent['watchdog'] and e['explicit_module_aliases']==parent['explicit_module_aliases']
assert e['watchdog']['timeout_seconds']==240 and e['watchdog']['rss_limit_bytes']==8589934592
assert sha(r/'environment/build.py')==b['official_driver_sha256']=='cc8227c4866850cc34fb638246c831ed4f67434ffff170114c96ed60c1aca557'
assert sha(r/'environment/environment.json')==b['environment_sha256']=='46e55ddf4b6b4a186c4bc95cee9cf73e206db10a3553d22e1c77709c43716875'
assert sha(r/'source/MaskedCapSphereFeetTarget.lean')==b['raw_source_sha256']=='c9702fb1f94a69f00a21bbfef028451d786ac451f5cdede8a828918c01eb272f'
assert sha(r/'objects/MaskedCapSphereFeetTarget.olean')==b['raw_object_sha256']=='3421d0edcc5574986b985fb7927182073ca19a68ec3631b355ccb75282ad9d36'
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
  assert not own and m in {'CompressionSphere','CompressionSphereTarget'}
  assert d['exit_code']==0 and d['watchdog_kill'] is None
  legacy=['Historical receipt has exact source/object/log/source-snapshot digests, but no archived environment snapshot, after-environment digest, raw-exit field or official-driver digest. Current legacy environment is pinned separately; no historical environment/driver equivalence or fresh rebuild is claimed.']
 log=pathlib.Path(d['log_path']).read_text();warnings=log.count('warning:')
 assert not re.search(r'error:|sorryAx',log)
 if own:
  assert warnings==0 and d['environment_sha256']==sha(r/'environment/environment.json')
  assert d['wrapper_sha256']==sha(r/'environment/build.py')
 return dict(module=m,source=str(s),source_sha256=sha(s),first_object=str(o),object_sha256=sha(o),receipt=str(p),receipt_sha256=sha(p),source_snapshot=d['source_snapshot'],source_snapshot_sha256=sha(d['source_snapshot']),log=d['log_path'],log_sha256=d['log_sha256'],environment_snapshot=d.get('environment_snapshot'),environment_sha256=d['environment_sha256'],current_provider_environment_sha256=sha(d['environment']) if pathlib.Path(d['environment']).is_file() else None,wrapper_sha256=d.get('wrapper_sha256'),warnings=warnings,exact_historical_source_object_digest=True,legacy_limits=legacy,rebuilt_by_this_scope=own)
owned=sorted(p.stem for p in (r/'source').glob('*.lean'));assert owned==['AuditMaskedCapSphereFeet','MaskedCapSphereFeetCore','MaskedCapSphereFeetMain','MaskedCapSphereFeetTarget']
accepted=[]
for m in owned:
 s=r/'source'/(m+'.lean');o=first(m)
 assert o==r/'objects'/(m+'.olean') and not any((p/(m+'.olean')).is_file() for p in pp+[dp/'objects',dp/'source']),('own module shadowing',m)
 accepted.append(bind(m,s,o,True))
gate=next(p for p in accepted if p['module']=='AuditMaskedCapSphereFeet');log=pathlib.Path(gate['log']).read_text()
g=re.search(r'ALL (\d+) private (\d+) generated (\d+) CLOSURE (\d+) SUPPLIERS (\d+) EXACT_TARGETS (\d+) LITERALS (\d+) STD3',log);assert g
assert int(g[6])==int(g[7])==1
assert len(re.findall(r'^SUPPLIED ',log,re.M))==len(re.findall(r'^LITERAL ',log,re.M))==1
uses=re.findall(r'^USES (.+)$',log,re.M);assert len(set(uses))==len(uses)==int(g[5])==19
markers=['ACTUAL_SELECTED_CHI_ETA_E_FIXED_PROFILES_DEEP_FEET_TRUE_LOWER_UPPER_SPHERICAL_SOURCES_JOINT_CONTINUITY_LITERAL_CHANGED_CAP_VALUES_SOURCE_SUM_INJECTIVE','ACTUAL_NONZERO_PARAMETER_PHYSICAL_SUM_INJECTIVITY_NOT_ZERO_PARAMETER_SEPARATION_NOT_NONCAP_UNIT_LEDGER_OR_RESERVED_AVOIDANCE_SIGNS_WHITNEY_OR_ORIGINAL_ONLY']
assert all(x in log for x in markers)
allowed={'Lean.Name.anonymous','Lean.Name.str','Nat.repr','List.attachWith','Array.foldlM'}
runtime=[dict(constant=a,implementation=b) for a,b in re.findall(r'^INHERITED_CORE_IMPLEMENTATION (\S+) (\S+)$',log,re.M)]
assert all(x['constant'] in allowed for x in runtime)
audit=(r/'source/AuditMaskedCapSphereFeet.lean').read_text()
assert 'if ci.isUnsafe || ci.isPartial then' in audit
assert 'unless coreRuntime.contains n do throwError "Replaced mathematical closure {n} {imp}"' in audit
assert all('`'+n in audit for n in allowed)
providers=[];libraries=[]
primary=pathlib.Path('/Users/zeng/.codex/.chatgpt-projects/g-p-6ad1415d97d4819196422fe58fd19182/stable435')
for m in sorted(set(re.findall(r'^PROVIDER (\S+) ',log,re.M))-set(owned)):
 o=first(m);assert first(m,pp+[dp/'objects',dp/'source'])==o
 if m.startswith(('DifferentialGeometry.','Mathlib.')):
  s=primary/('differential-geometry' if m.startswith('DifferentialGeometry.') else 'formal/.lake/packages/mathlib')/(m.replace('.','/')+'.lean');assert s.is_file()
  libraries.append(dict(module=m,current_primary_source=str(s),source_sha256=sha(s),actual_first_object=str(o),object_sha256=sha(o),limitation='Current primary source and inherited object pinned separately. No fresh library compilation or historical source-object equivalence claimed.'))
 else:
  s=o.resolve().parent.parent/'source'/(m+'.lean');assert s.is_file(),('missing selected primary source',m,str(o))
  providers.append(bind(m,s,o))
for a in donor['accepted']:
 m=a['module'];o=first(m);assert o==pathlib.Path(a['first_object'])
 assert not (r/'source'/(m+'.lean')).exists() and not (r/'objects'/(m+'.olean')).exists()
 if m not in {a['module'] for a in providers}:providers.append(bind(m,pathlib.Path(a['source']),o))
raw=(r/'source/MaskedCapSphereFeetTarget.lean').read_text();main=(r/'source/MaskedCapSphereFeetMain.lean').read_text();core=(r/'source/MaskedCapSphereFeetCore.lean').read_text()
norm=lambda x:re.sub(r'\s+','',x)
rt=raw.split('def maskedCapSphereFeetTarget : Prop :=\n',1)[1].split('\n\nend ',1)[0]
lt=main.split('theorem actual_masked_cap_sphere_feet_literal :\n',1)[1].split(' :=\n  actual_masked_cap_sphere_feet',1)[0]
assert norm(rt)==norm(lt)
for x in ['∃ qLower qUpper','lowerHomeomorph.symm','upperHomeomorph.symm','Continuous (fun p','‖(e v j).val.1‖<1-ao','selectedSphere c G χ','Injective (Sum.elim','v.val≠0','mfderiv SphereModel IPlane']:
 assert x in rt,('lost exact raw feet output',x)
for x in ['#check @maskedCapSphereFeetTarget','mem_protectedSource_iff ao z','selected_foot_deep G χ ao hsupp','jointCap_deep_value','hfoot.comp hν','lowerHomeomorph_inverse_coordinate','upperHomeomorph_inverse_coordinate','hemisphere_inverse_strict','hemisphere_inverse_native_rank','parameter_ne_neg v hv','hphysical v (negParameter v)']:
 assert x in core,('lost actual selected-feet proof step',x)
clog=pathlib.Path(next(a['log'] for a in accepted if a['module']=='MaskedCapSphereFeetCore')).read_text()
assert '[T2Space X]' in clog and '[IsManifold JFour ∞ X]' in clog and 'ChartedSpace (EuclideanHalfSpace 4) X' in clog
assert 'variable {X : Type} [TopologicalSpace X] [T2Space X]' in main and '[IsManifold JFour ∞ X]' in main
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
v=dict(status='ACTUAL_SELECTED_MASKED_CAP_SPHERICAL_FEET_SOURCE_BOUND_STD3',task='CX-MASKED-CAP-SPHERE-FEET-20261106',at=datetime.datetime.now(datetime.timezone.utc).isoformat(),accepted=accepted,owned=int(g[1]),private=int(g[2]),generated=int(g[3]),actual_closure=int(g[4]),suppliers=uses,exact_targets=1,full_literals=1,standard_axioms=['propext','Classical.choice','Quot.sound'],actual_runtime_mappings=runtime,runtime_whitelist=sorted(allowed),selected_providers=providers,selected_library_pins=libraries,parent_verification=str(parentV),parent_verification_sha256=sha(parentV),parent_status=pv.get('status'),donor_manifest=donor,parent_historical_provenance_limits_preserved=True,parent_environment_sha256=sha(r/'environment/parent_environment.json'),environment_sha256=sha(r/'environment/environment.json'),driver_sha256=sha(r/'environment/build.py'),own_two_plus_entire_parent_exact=True,new_provider_paths=donor['appended_paths'],provider_append_absence_checked=True,aliases_unchanged=True,raw_freeze_root_reported=b['raw_freeze_proof_git_root_reported'],raw_source_integration_root_reported=b['raw_freeze_source_integration_git_root_reported'],raw_source_sha256=sha(r/'source/MaskedCapSphereFeetTarget.lean'),complete_raw_literal_whitespace_match=True,watchdog=e['watchdog'],lean_binary_sha256=sha(e['lean']),official_compiler_calls=len(attempts),failed_attempts=sum(a['exit_code']!=0 for a in attempts),guard_hits=sum(bool(a['watchdog_reason']) for a in attempts),historical_warnings=sum(a['warnings'] for a in attempts),attempts_preserved=attempts,source_semantics_hooks=dict(actual_selected_chi_eta_e_fixed_profiles=True,true_original_spherical_sources=True,deep_norm_law_from_actual_closed_band=True,true_joint_q_continuity=True,literal_changed_cap_and_opposing_source_values=True,strict_heights_deep_cores=True,hemisphere_native_rank_reused=True,all_source_label_sum_injective=True,physical_sum_injective_only_nonzero=True,all_intended_ambient_binders_retained=True,no_wanted_sphere_mark_input=True,original_only=False),Git_operations=False,new_models=False,whole_library_rebuilt=False,independent_review_claimed=False,original_theorem_complete=False,scope_boundary='Selected-family auxiliary with real old spherical source feet, deep norms/cores, true joint q continuity, exact selected-sphere physical source values, native cap-coordinate rank reuse and nonzero physical Sum label injection. No whole-source residual surjectivity/noncap unit, reserved avoidance, sphere embedding, signs, Whitney or original-only theorem.',binder_sha256=sha(__file__))
(r/'VERIFICATION.json').write_text(json.dumps(v,indent=2)+'\n')
print(json.dumps({k:v[k] for k in ['status','owned','private','generated','actual_closure','official_compiler_calls','failed_attempts','guard_hits']},indent=2))
