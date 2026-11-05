from pathlib import Path
import json,hashlib,re,datetime
r=Path('/Users/zeng/Lean4D-worktrees/codex-desk/research/git_codex/actual_two_cap_compression_sphere')
sha=lambda p:hashlib.sha256(Path(p).read_bytes()).hexdigest()
ep=r/'environment/environment.json';env=json.loads(ep.read_text());pp=Path(env['parent_environment']['path']);pd=json.loads(pp.read_text())
assert sha(pp)==env['parent_environment']['sha256']=='0084ec44a947b74ca62f5651c03e913ac7ed18b0fcfdd1e9a78be7593e9fe3d2'
assert env['LEAN_PATH'].split(':')==[str(r/'objects'),str(r/'source'),*pd['LEAN_PATH'].split(':')]
assert env['watchdog']==pd['watchdog'] and env['explicit_module_aliases']==pd['explicit_module_aliases']
assert env['watchdog']['timeout_seconds']==240 and env['watchdog']['rss_limit_bytes']==8589934592
assert sha(r/'environment/build.py')=='cc8227c4866850cc34fb638246c831ed4f67434ffff170114c96ed60c1aca557'
modules=['TwoCapSphereTarget','TwoCapSphereContracts','TwoCapSphereGerms','TwoCapSphereRank','TwoCapSphereSmooth','TwoCapSphereCore','TwoCapSphereMain','TwoCapSphereFamilyPaste','TwoCapSphereFamily','TwoCapSphereFamilyMain','AuditTwoCapSphere']
accepted=[];paths=[Path(x) for x in env['LEAN_PATH'].split(':')]
for m in modules:
 s=r/'source'/(m+'.lean');o=r/'objects'/(m+'.olean');rows=[]
 assert next(p/(m+'.olean') for p in paths if (p/(m+'.olean')).exists())==o
 assert not any((p/(m+'.olean')).exists() for p in paths[2:]),('own shadows inherited',m)
 for rp in sorted((r/'build').glob(m+'-*.json')):
  d=json.loads(rp.read_text())
  if d['exit_code']==0 and d['source_sha256']==sha(s) and d.get('olean_sha256')==sha(o):rows.append((rp,d))
 assert rows,('No successful final exact bound receipt',m)
 rp,d=rows[-1];snap=Path(d['source_snapshot']);log=Path(d['log_path']);es=Path(d['environment_snapshot'])
 assert sha(s)==sha(snap)==d['source_sha256']==d['source_sha256_after']==d['source_snapshot_sha256']
 assert sha(o)==d['olean_sha256'] and sha(log)==d['log_sha256'] and sha(es)==d['environment_sha256']==d['environment_sha256_after']==sha(ep)
 assert not d['watchdog_reason'] and d['raw_exit_code']==0 and d['wrapper_sha256']==sha(r/'environment/build.py')
 assert '-DmaxHeartbeats=8000000' in d['command'] and Path(d['command'][0])==Path(env['lean'])
 assert not any(x in log.read_text() for x in ['warning:','error:','sorryAx','SELF_WATCHDOG'])
 accepted.append(dict(module=m,source=str(s),source_sha256=sha(s),first_object=str(o),object_sha256=sha(o),receipt=str(rp),receipt_sha256=sha(rp),source_snapshot=str(snap),log=str(log),log_sha256=sha(log),environment_snapshot=str(es),environment_sha256=sha(es),warnings=0,actual_source_bound=True))
for m,n,sh in [('TwoCapSphereTarget','001','aa78721dcfb802d9f7af3742103a64ecd395c61caf7674c8a5280ef62b8d9449'),('TwoCapSphereContracts','001','fdb99dff9080baf18ad839ee04cef756a77f250f7f7da45f3233be610948813b')]:
 assert sha(r/'source'/(m+'.lean'))==sh==sha(r/'build'/(m+'-'+n+'.source.lean.txt'))
assert (r/'source/TwoCapSphereRank.lean').read_bytes().startswith((r/'build/TwoCapSphereRank-001.source.lean.txt').read_bytes())
raw=(r/'source/TwoCapSphereTarget.lean').read_text();contracts=(r/'source/TwoCapSphereContracts.lean').read_text();main=(r/'source/TwoCapSphereMain.lean').read_text();family=(r/'source/TwoCapSphereFamilyMain.lean').read_text()
extract=lambda s,a,b:s.split(a,1)[1].split(b,1)[0].strip()
profile=extract(raw,'def fixedProfileFacts (ε δ a b : ℝ) : Prop :=','/-- Profile choices')
ctx='∀ (X : Type) [TopologicalSpace X] [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold JFour ∞ X],'
for name,body,src in [('actual_two_cap_compression_sphere',extract(raw,'def twoCapCompressionSphereTarget : Prop :=','/-- Genuine joint'),main),('actual_two_cap_compression_shouldered',extract(contracts,'def twoCapCompressionShoulderedTarget : Prop :=','/-- Explicitly closed'),main),('actual_two_cap_compression_joint_family',extract(raw,'def twoCapCompressionFamilyTarget : Prop :=','end Poincare4D'),family)]:
 expected=ctx+body.replace('fixedProfileFacts ε δ a b','(\n'+profile+'\n)')
 actual=extract(src,'theorem '+name+'_literal :',' := '+name)
 assert re.sub(r'\s+','',expected)==re.sub(r'\s+','',actual),('Full literal text changed',name)
log=Path(accepted[-1]['log']).read_text();mt=re.search(r'ALL (\d+) private (\d+) generated (\d+) CLOSURE (\d+) SUPPLIERS (\d+) EXACT_TARGETS 3 FULL_LITERALS 3 SPHERE_TARGETS 2 JOINT_FAMILY_TARGETS 1 ORIGINAL_TARGETS 0 STD3',log);assert mt
assert 'GENUINE_DISTINCT_CAPS_SAME_SOURCE_CLOCK_PROFILES_CHOSEN_BEFORE_ALL' in log
pv=pp.parent.parent/'VERIFICATION.json';assert sha(pv)=='6c60b1d4112bc83f68e65fc0f3f14532c90a1375ee7d8bc53102da89ed46a61f'
# Current parent packet's accepted byte bindings only, not an independent parent rebuild.
for row in json.loads(pv.read_text())['accepted']:
 rr=json.loads(Path(row['receipt']).read_text());assert sha(row['source'])==sha(row['source_snapshot'])==rr['source_sha256'];assert sha(row['first_object'])==row['object_sha256'];assert sha(row['log'])==row['log_sha256']
providers=[]
for m in ['TwoLiftSmooth','ControlledRounding','CompressionMarkings','JointCollarTarget','JointCollarGeometry','JointCollarScalar','RoundedCompressionProfilesMain','CompressionHemisphereRankTarget']:
 objs=[p/(m+'.olean') for p in paths if (p/(m+'.olean')).exists()]
 if not objs: continue
 o=objs[0];sources=[q for p in paths for q in [p/(m+'.lean'),p.parent/'source'/(m+'.lean')] if q.exists()];assert sources
 s=sources[0];matches=[]
 for rp in (s.parent.parent/'build').glob(m+'-*.json'):
  d=json.loads(rp.read_text())
  if d.get('exit_code')==0 and d.get('source_sha256')==sha(s):matches.append((rp,d))
 exact=[(rp,d) for rp,d in matches if d.get('olean_sha256',d.get('object_sha256'))==sha(o)]
 providers.append(dict(module=m,current_source=str(s),current_source_sha256=sha(s),first_object=str(o),object_sha256=sha(o),matching_historical_source_object_receipt=str(exact[-1][0]) if exact else None,limit='Inherited current source and first object pinned independently; exact source-object historical receipt only where present. No independent parent or whole-library rebuild claimed.'))
attempts=[]
for rp in sorted((r/'build').glob('*.json')):
 if not re.fullmatch(r'[A-Za-z][A-Za-z0-9_]*-[0-9]{3,}\.json',rp.name):continue
 d=json.loads(rp.read_text());assert sha(d['source_snapshot'])==d['source_sha256']==d['source_snapshot_sha256'];assert sha(d['log_path'])==d['log_sha256'];assert sha(d['environment_snapshot'])==d['environment_sha256'];assert d['wrapper_sha256']==sha(r/'environment/build.py')
 attempts.append(dict(path=str(rp),sha256=sha(rp),exit_code=d['exit_code'],watchdog_reason=d['watchdog_reason'],source_changed_during_build=d['source_sha256']!=d['source_sha256_after']))
v=dict(status='AUTHOR_COMPILED_SOURCE_BOUND_STD3_REAL_TWO_CAP_SPHERE_AND_GENUINE_JOINT_FAMILY_NOT_ORIGINAL_ONLY_OR_EMBEDDING',task='CX-TWO-CAP-COMPRESSION-SPHERE-20261105',at=datetime.datetime.now(datetime.timezone.utc).isoformat(),accepted=accepted,owned=int(mt[1]),private=int(mt[2]),generated=int(mt[3]),actual_closure=int(mt[4]),suppliers=int(mt[5]),exact_targets=3,literal_consumers=3,sphere_targets_supplied=2,joint_family_targets_supplied=1,original_targets_supplied=0,official_compiler_calls=len(attempts),failed_attempts=sum(a['exit_code']!=0 for a in attempts),guard_hits=sum(bool(a['watchdog_reason']) for a in attempts),attempts_observed=attempts,standard_axioms=['propext','Classical.choice','Quot.sound'],parent_environment=str(pp),parent_environment_sha256=sha(pp),parent_verification_sha256=sha(pv),current_environment_sha256=sha(ep),selected_provider_pins=providers,finite_limits_preserved=env['watchdog'],explicit_aliases_preserved=True,driver_sha256=sha(r/'environment/build.py'),actual_official_lean=env['lean'],lean_binary_sha256=sha(env['lean']),all_three_public_types_explicitly_include_intended_IsManifold=True,section_only_raw_context_omission_not_misrepresented=True,weak_profiles_unchanged_stronger_shoulders_separate=True,whole_library_rebuilt=False,independent_review_claimed=False,original_theorem_complete=False,binder_source_sha256=sha(__file__))
(r/'VERIFICATION.json').write_text(json.dumps(v,indent=2)+'\n');print('ACTUAL_TWO_CAP_SPHERE_SOURCE_BINDING_PASS',mt.groups(),'3EXACT_3LITERAL_2SPHERE_1JOINT_0ORIGINAL',len(attempts),v['failed_attempts'],v['guard_hits'])
