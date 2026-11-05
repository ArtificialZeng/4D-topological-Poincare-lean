#!/usr/bin/env python3
"""Strict author own-source binding plus honest actual first-provider history."""
from pathlib import Path
import json,hashlib,re,datetime
r=Path(__file__).resolve().parent.parent
sha=lambda p:hashlib.sha256(Path(p).read_bytes()).hexdigest()
cfg=json.loads((r/'environment/verification_config.json').read_text())
ep=r/'environment/environment.json';env=json.loads(ep.read_text())
pp=Path(env['parent_environment']['path']);parent=json.loads(pp.read_text())
assert sha(pp)==sha(r/'environment/parent_environment.json')==cfg['parent_environment_sha256']
assert env['LEAN_PATH'].split(':')==[str(r/'objects'),str(r/'source')]+parent['LEAN_PATH'].split(':')+cfg['explicit_after_parent_paths']
assert env['watchdog']==parent['watchdog'] and env['explicit_module_aliases']==parent['explicit_module_aliases']
assert env['watchdog']['timeout_seconds']==240 and env['watchdog']['rss_limit_bytes']==8589934592
paths=[Path(p) for p in env['LEAN_PATH'].split(':')];basepaths=[Path(p) for p in parent['LEAN_PATH'].split(':')]
def first(m):
 rel=m.replace('.','/')+'.olean'
 return next(p/rel for p in paths if (p/rel).is_file())
# No provider appended here: the entire actual parent is retained.
dictionary=r.parent/'actual_native_chart_mixed_coefficient'
assert cfg['explicit_after_parent_paths']==[]
accepted=[]
for m in cfg['owned']:
 s=r/'source'/(m+'.lean');o=first(m);assert o==r/'objects'/(m+'.olean')
 assert not any((p/(m+'.olean')).is_file() for p in paths[2:]),('own shadows inherited',m)
 rows=[]
 for f in sorted((r/'build').glob(m.replace('.','__')+'-*.json')):
  d=json.loads(f.read_text())
  if d['exit_code']==0 and d['source_sha256']==sha(s) and d.get('olean_sha256')==sha(o):rows.append((f,d))
 assert rows,('no bound successful final own receipt',m)
 f,d=rows[-1];sn=Path(d['source_snapshot']);lg=Path(d['log_path']);es=Path(d['environment_snapshot'])
 assert sha(s)==sha(sn)==d['source_sha256']==d['source_sha256_after']==d['source_snapshot_sha256']
 assert sha(o)==d['olean_sha256'] and sha(lg)==d['log_sha256']
 assert sha(es)==d['environment_sha256']==d['environment_sha256_after']==sha(ep)
 assert d['raw_exit_code']==0 and not d['watchdog_reason'] and not d['timed_out']
 assert d['wrapper_sha256']==sha(r/'environment/build.py')
 assert '-DmaxHeartbeats=8000000' in d['command'] and d['command'][0]==env['lean']
 assert not re.search('warning:|error:|sorryAx|SELF_WATCHDOG',lg.read_text())
 accepted.append(dict(module=m,source=str(s),source_sha256=sha(s),first_object=str(o),object_sha256=sha(o),receipt=str(f),receipt_sha256=sha(f),source_snapshot=str(sn),source_snapshot_sha256=sha(sn),log=str(lg),log_sha256=sha(lg),environment_snapshot=str(es),environment_sha256=sha(es),wrapper_sha256=d['wrapper_sha256'],warnings=0,actual_source_bound=True))
for m,h in cfg['raw_source_sha256'].items():assert sha(r/'source'/(m+'.lean'))==h
raw=(r/'source/NativeChartGlobalSignBridgeTarget.lean').read_text().split('def nativeChartGlobalSignBridgeTarget : Prop :=',1)[1].split('end Poincare4D.ActualNativeChartGlobalSignBridge',1)[0].strip()
lit=(r/'source/NativeChartGlobalSignBridgeLiteral.lean').read_text().split('def nativeChartGlobalSignBridgeLiteralTarget : Prop :=',1)[1].split('theorem nativeChartGlobalSignBridge_contract_iff',1)[0].strip()
main=(r/'source/NativeChartGlobalSignBridgeMain.lean').read_text().split('theorem actual_native_chart_global_sign_bridge_literal :',1)[1].split(' := actual_native_chart_global_sign_bridge',1)[0].strip()
norm=lambda s:re.sub(r'\s+','',s)
assert norm(raw)==norm(lit)==norm(main)
fr=json.loads((r/'environment/RAW_FREEZE_EVIDENCE.json').read_text())
ack=json.loads((r/'environment/ROOT_RAW_FREEZE_ACK.json').read_text())
assert ack['root_reported_commit']==cfg['raw_freeze_root_reported_commit']
assert sha(r/'environment/RAW_FREEZE_EVIDENCE.json')==ack['frozen_evidence_sha256']
assert not fr['supplier_proved_at_freeze'] and not fr['supplier_source_written']
for a in fr['raws']:
 assert sha(a['source'])==a['source_sha256'] and sha(a['receipt'])==a['receipt_sha256']
 d=json.loads(Path(a['receipt']).read_text())
 assert d['olean_sha256']==a['object_sha256'] and sha(d['source_snapshot'])==a['source_sha256']
gate=accepted[-1];assert gate['module']==cfg['gate'];gl=Path(gate['log']).read_text()
g=re.search(r'ALL (\d+) private (\d+) generated (\d+) CLOSURE (\d+) SUPPLIERS (\d+) EXACT_TARGETS (\d+) FULL_LITERALS (\d+) NATIVE_CHART_GLOBAL_SIGN_BRIDGE_TARGETS 1 ORIGINAL_TARGETS 0 STD3',gl);assert g
assert int(g[6])==int(g[7])==1
uses=re.findall(r'^USES (.+)$',gl,re.M);assert len(set(uses))==len(uses)==int(g[5])
assert len(re.findall(r'^SUPPLIED ',gl,re.M))==1 and len(re.findall(r'^LITERAL ',gl,re.M))==1
assert 'ACTUAL_GLOBAL_SPHERE_PLANE_NATIVE_DERIVATIVE_COEFFICIENT_REAL_CHART_CLE_COMPUTED_GAUGE_UNIT_TRUE_SMOOTH_ORIENTATION_AGREEMENT_LOCALITY_NO_PREFERRED_CHART_CONTINUITY_OR_WHITNEY_ZERO' in gl
# Preserve all calls, including failed generated placeholders in failed logs.
attempts=[]
for f in sorted((r/'build').glob('*.json')):
 if not re.fullmatch(r'[A-Za-z][A-Za-z0-9_]*-[0-9]{3,}\.json',f.name):continue
 d=json.loads(f.read_text())
 assert sha(d['source_snapshot'])==d['source_sha256']==d['source_snapshot_sha256']
 assert sha(d['log_path'])==d['log_sha256'] and sha(d['environment_snapshot'])==d['environment_sha256']
 assert d['wrapper_sha256']==sha(r/'environment/build.py')
 attempts.append(dict(path=str(f),sha256=sha(f),exit_code=d['exit_code'],watchdog_reason=d['watchdog_reason'],source_changed_during_build=d['source_sha256']!=d['source_sha256_after'],accepted_current=any(a['receipt']==str(f) for a in accepted)))
# Current frozen parent and new genuine dictionary proofs, not a library rebuild.
pvp=pp.parent.parent/'VERIFICATION.json';dvp=dictionary/'VERIFICATION.json'
assert sha(pvp)==cfg['parent_verification_sha256'] and sha(dvp)==cfg['dictionary_verification_sha256']
pv=json.loads(pvp.read_text());dv=json.loads(dvp.read_text())
known={}
for v in [pv,dv]:
 for a in v['accepted']:
  assert sha(a['source'])==a['source_sha256'] and sha(a['first_object'])==a['object_sha256'] and sha(a['receipt'])==a['receipt_sha256']
 for a in v.get('accepted',[])+v.get('selected_providers',[]):known[a['module']]=a
mods=sorted((set(cfg['direct_provider_modules'])|set(re.findall(r'^PROVIDER (\S+) ',gl,re.M)))-set(cfg['owned']))
providers=[];library=[]
for m in mods:
 o=first(m);rel=m.replace('.','/')+'.lean';candidates=[]
 if m in cfg['provider_sources']:candidates.append(Path(cfg['provider_sources'][m]))
 if m in known and known[m].get('source'):candidates.append(Path(known[m]['source']))
 for prefix in paths:candidates += [prefix/rel,prefix.parent/'source'/rel,prefix.parent/rel]
 for root in list(o.resolve().parents)[:8]:candidates += [root/rel,root/'source'/rel,root/'dependency_sources'/rel]
 s=next((a for a in dict.fromkeys(candidates) if a.is_file()),None)
 islib=m.startswith(('Mathlib.','DifferentialGeometry.','Init.','Lean.'))
 if s is None:
  assert islib,('no selected primary source mapping',m,str(o))
  library.append(dict(module=m,first_object=str(o),object_sha256=sha(o),source=None,legacy_limits=['Inherited selected library object pinned only; no exact source mapping or historical source-to-object rebuild asserted.']))
  continue
 scope=s.parent.parent if s.parent.name=='source' else s.parent
 if 'dependency_sources' in s.parts:scope=Path(*s.parts[:s.parts.index('dependency_sources')])
 rows=[]
 for f in sorted((scope/'build').glob(m.replace('.','__')+'-*.json')):
  d=json.loads(f.read_text())
  if d.get('exit_code')==0 and d.get('source_sha256')==sha(s):rows.append((f,d))
 exact=[a for a in rows if a[1].get('olean_sha256',a[1].get('object_sha256'))==sha(o)]
 if not rows:
  assert islib,('no source-stable selected provider receipt',m,str(s))
  library.append(dict(module=m,source=str(s),source_sha256=sha(s),first_object=str(o),object_sha256=sha(o),legacy_limits=['Inherited current library source and selected object pinned separately; no historical source/object equality or fresh library compilation claimed.']))
  continue
 f,d=(exact or rows)[-1];limits=list(known.get(m,{}).get('legacy_limits',[]))
 if not exact:limits.append('No historical object digest matches this current source-stable selected provider; current source and actual first object separately pinned only.')
 if 'source_sha256_after' in d:assert d['source_sha256_after']==sha(s)
 else:limits.append('Historical provider lacks post-build source hash.')
 if d.get('source_snapshot') and Path(d['source_snapshot']).exists():assert sha(d['source_snapshot'])==sha(s)
 else:limits.append('Historical provider lacks immutable source snapshot field.')
 if d.get('log_path') and Path(d['log_path']).exists():
  if d.get('log_sha256'):assert sha(d['log_path'])==d['log_sha256']
  else:limits.append('Historical provider lacks log digest.')
  assert not re.search('error:|sorryAx',Path(d['log_path']).read_text())
 else:limits.append('Historical provider lacks named retained log.')
 if d.get('environment_snapshot') and Path(d['environment_snapshot']).exists():assert sha(d['environment_snapshot'])==d['environment_sha256']
 else:limits.append('Historical provider lacks immutable environment snapshot field.')
 if not d.get('wrapper_sha256'):limits.append('Historical provider lacks exact driver hash.')
 else:
  driver=scope/'environment/build.py'
  if not driver.exists() or sha(driver)!=d['wrapper_sha256']:limits.append('Historical driver digest retained without matching current driver bytes; no current driver equivalence claimed.')
 if 'raw_exit_code' not in d:limits.append('Historical provider lacks raw-exit field.')
 if 'watchdog_reason' not in d:limits.append('Historical provider lacks watchdog metadata.')
 if '-DmaxHeartbeats=8000000' not in d.get('command',[]):limits.append('Historical provider command has no explicit8M-heartbeat flag; no old guard equivalence claimed.')
 providers.append(dict(module=m,source=str(s),source_sha256=sha(s),first_object=str(o),object_sha256=sha(o),receipt=str(f),receipt_sha256=sha(f),source_snapshot=d.get('source_snapshot'),log=d.get('log_path'),log_sha256=d.get('log_sha256'),environment_snapshot=d.get('environment_snapshot'),historical_environment_sha256=d.get('environment_sha256'),wrapper_sha256=d.get('wrapper_sha256'),exact_historical_source_object_digest=bool(exact),legacy_limits=list(dict.fromkeys(limits)),rebuilt_by_this_scope=False))
v=dict(status='AUTHOR_COMPILED_SOURCE_BOUND_STD3_ACTUAL_NATIVE_GLOBAL_SPHERE_PLANE_COEFFICIENT_AND_TRUE_COMPUTED_GAUGE_LOCALITY_NOT_INDEPENDENT_REVIEW',task=cfg['task'],at=datetime.datetime.now(datetime.timezone.utc).isoformat(),accepted=accepted,owned=int(g[1]),private=int(g[2]),generated=int(g[3]),actual_closure=int(g[4]),suppliers=uses,exact_targets=int(g[6]),full_literals=int(g[7]),native_global_chart_bridge_targets_supplied=1,original_targets_supplied=0,standard_axioms=['propext','Classical.choice','Quot.sound'],selected_providers=providers,selected_library_context_pins=library,parent_environment=str(pp),parent_environment_sha256=sha(pp),parent_verification=str(pvp),parent_verification_sha256=sha(pvp),dictionary_verification=str(dvp),dictionary_verification_sha256=sha(dvp),parent_historical_provenance_limits_preserved=pv.get('parent_historical_provenance_limits_preserved',[]),dictionary_historical_provenance_limits_preserved=dv.get('parent_historical_provenance_limits_preserved',[]),environment_sha256=sha(ep),own_two_entire_parent_plus_only_authorized_after_paths=True,authorized_after_paths=cfg['explicit_after_parent_paths'],dependency_all_module_absence_checked=True,aliases_unchanged=True,watchdog=env['watchdog'],driver_sha256=sha(r/'environment/build.py'),lean_binary_sha256=sha(env['lean']),raw_freeze_root_reported_commit=cfg['raw_freeze_root_reported_commit'],raw_source_sha256=cfg['raw_source_sha256'],raw_freeze_evidence_sha256=sha(r/'environment/RAW_FREEZE_EVIDENCE.json'),complete_raw_literal_whitespace_match=True,actual_native_sphere_plane_derivative_equality_transport_dictionary=True,actual_chart_inverse_differential_pullback_orientation_agreement=True,computed_gauge_unit_and_locally_constant_on_actual_source=True,individual_preferred_chart_correction_continuity_assumed=False,desired_det_gauge_constancy_or_coefficient_identity_input_added=False,attempts_preserved=attempts,official_compiler_calls=len(attempts),failed_attempts=sum(a['exit_code']!=0 for a in attempts),guard_hits=sum(bool(a['watchdog_reason']) for a in attempts),whole_library_rebuilt=False,independent_review_claimed=False,original_theorem_complete=False,binder_sha256=sha(__file__),verification_config_sha256=sha(r/'environment/verification_config.json'))
(r/'VERIFICATION.json').write_text(json.dumps(v,indent=2)+'\n')
print('ACTUAL_NATIVE_CHART_GLOBAL_SIGN_BRIDGE_SOURCE_BINDING_PASS',g.groups(),'1RAW1FULLLITERAL',len(attempts),v['failed_attempts'],v['guard_hits'])
print('PROVIDERS',len(providers),'LIBRARY_CONTEXT_PINS',len(library))
print('VERIFICATION',sha(r/'VERIFICATION.json'))
