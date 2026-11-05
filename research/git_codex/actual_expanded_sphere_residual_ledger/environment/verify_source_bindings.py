from pathlib import Path
import json,hashlib,re,datetime
r=Path('/Users/zeng/Lean4D-worktrees/codex-desk/research/git_codex/actual_expanded_sphere_residual_ledger')
sha=lambda p:hashlib.sha256(Path(p).read_bytes()).hexdigest()
ep=r/'environment/environment.json';env=json.loads(ep.read_text());pp=Path(env['parent_environment']['path']);pd=json.loads(pp.read_text())
assert sha(pp)==env['parent_environment']['sha256']=='46e55ddf4b6b4a186c4bc95cee9cf73e206db10a3553d22e1c77709c43716875'
assert env['LEAN_PATH'].split(':')==[str(r/'objects'),str(r/'source'),*pd['LEAN_PATH'].split(':'),*env['explicit_after_parent_paths']]
assert env['watchdog']==pd['watchdog'] and env['explicit_module_aliases']==pd['explicit_module_aliases']
assert env['watchdog']['timeout_seconds']==240 and env['watchdog']['rss_limit_bytes']==8589934592
assert sha(r/'environment/build.py')=='cc8227c4866850cc34fb638246c831ed4f67434ffff170114c96ed60c1aca557'
modules=['ExpandedSphereResidualTarget','ExpandedSphereCapValues','ExpandedSphereBranchEquiv','ExpandedSpherePartition','ExpandedSphereControls','ExpandedSphereResidualCore','ExpandedSphereResidualMain','AuditExpandedSphereResidual']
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
assert (r/'source/ExpandedSphereResidualTarget.lean').read_bytes()==(r/'build/ExpandedSphereResidualTarget-002.source.lean.txt').read_bytes()
raw=(r/'source/ExpandedSphereResidualTarget.lean').read_text().split('def expandedSphereResidualLedgerTarget : Prop :=',1)[1].split('end Poincare4D',1)[0].strip()
main=(r/'source/ExpandedSphereResidualMain.lean').read_text();literal=main.split('theorem actual_expanded_sphere_residual_ledger_literal :',1)[1].split(' := actual_expanded_sphere_residual_ledger',1)[0].strip()
assert raw==literal
log=Path(accepted[-1]['log']).read_text();mt=re.search(r'ALL (\d+) private (\d+) generated (\d+) CLOSURE (\d+) SUPPLIERS (\d+) EXACT_TARGETS 1 FULL_LITERALS 1 WHOLE_SPHERE_LEDGER_TARGETS 1 ORIGINAL_TARGETS 0 STD3',log);assert mt
assert 'ENTIRE_ACTUAL_SPHERE_X_EXPANDED_OPPOSING_SOURCE_OPTION_SUM_BIJECTION' in log
pv=pp.parent.parent/'VERIFICATION.json';assert sha(pv)=='450372c4e571ff902964ed0349063a0b146012c673857139b806b5cca14ebb7c'
# Current parent packet's accepted byte bindings only, not an independent parent rebuild.
for row in json.loads(pv.read_text())['accepted']:
 rr=json.loads(Path(row['receipt']).read_text());assert sha(row['source'])==sha(row['source_snapshot'])==rr['source_sha256'];assert sha(row.get('first_object',row.get('object','')))==row['object_sha256'];assert sha(row['log'])==rr['log_sha256']
providers=[]
for m in ['MaskedCapSphereFeetMain','CapCoordHemisphereMain','SelectedTwoCapNoncapMain','ReservedUnitAvoidanceMain','ExpandedOpposingAnnulusMain','MaskedTwoCapSphereGeometry','SameGMixedHitFamily']:
 objs=[p/(m+'.olean') for p in paths if (p/(m+'.olean')).exists()]
 if not objs: continue
 o=objs[0];sources=[q for p in paths for q in [p/(m+'.lean'),p.parent/'source'/(m+'.lean')] if q.exists()];assert sources
 s=sources[0];matches=[]
 for rp in (s.parent.parent/'build').glob(m+'-*.json'):
  d=json.loads(rp.read_text())
  if d.get('exit_code')==0 and d.get('source_sha256')==sha(s):matches.append((rp,d))
 exact=[(rp,d) for rp,d in matches if d.get('olean_sha256',d.get('object_sha256'))==sha(o)]
 providers.append(dict(module=m,current_source=str(s),current_source_sha256=sha(s),first_object=str(o),object_sha256=sha(o),matching_historical_source_object_receipt=str(exact[-1][0]) if exact else None,limit='Inherited current source and first object pinned independently; exact source-object historical receipt only where present. No independent parent or whole-library rebuild claimed.'))
supplements=[]
expected={'actual_masked_two_cap_sphere':'2e14eb5612c4bffd76630a0dc32222d2978b2cbc989ec8e16e9ea0a33e822e1d','actual_selected_two_cap_noncap_ledger':'f4b4a81d10fcefca8d9015b9256c903eeda1a7d7a71b3ca21e5aefd2430b253c','actual_reserved_unit_physical_avoidance':'28246dc5fd4ce665c288928dd3d98ed13e0598f5674668732e69043250dbe8db','actual_expanded_opposing_annulus':'694de5555e6d09c3a9eca56ac5da35f84c8aabb2e01866e9d7b0971dc2e515a8'}
assert env['explicit_after_parent_paths']==[str(q) for scope in expected for q in [r.parent/scope/'objects',r.parent/scope/'source']]
for scope,h in expected.items():
 vp=r.parent/scope/'VERIFICATION.json';assert sha(vp)==h
 sd=json.loads(vp.read_text())
 for row in sd['accepted']:
  rr=json.loads(Path(row['receipt']).read_text());assert sha(row['source'])==sha(row['source_snapshot'])==rr['source_sha256'];assert sha(row.get('first_object',row.get('object','')))==row['object_sha256'];assert sha(row['log'])==rr['log_sha256']
  assert not any((Path(q)/(row['module']+'.olean')).exists() for q in pd['LEAN_PATH'].split(':')),('supplement would shadow parent',row['module'])
 supplements.append({'scope':scope,'verification_sha256':h,'limits':'Current accepted modern source/object/log/snapshot pins checked; parent historical limits retained, no fresh rebuild or independent review'})
attempts=[]
for rp in sorted((r/'build').glob('*.json')):
 if not re.fullmatch(r'[A-Za-z][A-Za-z0-9_]*-[0-9]{3,}\.json',rp.name):continue
 d=json.loads(rp.read_text());assert sha(d['source_snapshot'])==d['source_sha256']==d['source_snapshot_sha256'];assert sha(d['log_path'])==d['log_sha256'];assert sha(d['environment_snapshot'])==d['environment_sha256'];assert d['wrapper_sha256']==sha(r/'environment/build.py')
 attempts.append(dict(path=str(rp),sha256=sha(rp),exit_code=d['exit_code'],watchdog_reason=d['watchdog_reason'],source_changed_during_build=d['source_sha256']!=d['source_sha256_after']))
v=dict(status='AUTHOR_COMPILED_SOURCE_BOUND_STD3_ENTIRE_SPHERE_EXPANDED_SOURCE_LEDGER_FIXED_UNIT_NONZERO_PHYSICAL_INJECTION_NOT_ORIGINAL_ONLY_OR_EMBEDDING',task='CX-EXPANDED-SPHERE-RESIDUAL-LEDGER-20261106',at=datetime.datetime.now(datetime.timezone.utc).isoformat(),accepted=accepted,owned=int(mt[1]),private=int(mt[2]),generated=int(mt[3]),actual_closure=int(mt[4]),suppliers=int(mt[5]),exact_targets=1,literal_consumers=1,whole_sphere_ledger_targets_supplied=1,original_targets_supplied=0,official_compiler_calls=len(attempts),failed_attempts=sum(a['exit_code']!=0 for a in attempts),guard_hits=sum(bool(a['watchdog_reason']) for a in attempts),attempts_observed=attempts,standard_axioms=['propext','Classical.choice','Quot.sound'],parent_environment=str(pp),parent_environment_sha256=sha(pp),parent_verification_sha256=sha(pv),current_environment_sha256=sha(ep),selected_provider_pins=providers,explicit_nonshadowing_supplements=supplements,finite_limits_preserved=env['watchdog'],explicit_aliases_preserved=True,driver_sha256=sha(r/'environment/build.py'),actual_official_lean=env['lean'],lean_binary_sha256=sha(env['lean']),closed_type_explicitly_includes_intended_IsManifold=True,selected_caps_profiles_never_rechosen=True,actual_original_cut_need_not_contain_reserved_unit=True,whole_library_rebuilt=False,independent_review_claimed=False,original_theorem_complete=False,binder_source_sha256=sha(__file__))
(r/'VERIFICATION.json').write_text(json.dumps(v,indent=2)+'\n');print('ACTUAL_WHOLE_EXPANDED_SPHERE_LEDGER_SOURCE_BINDING_PASS',mt.groups(),'1EXACT_1LITERAL_1WHOLE_SPHERE_LEDGER_0ORIGINAL',len(attempts),v['failed_attempts'],v['guard_hits'])
