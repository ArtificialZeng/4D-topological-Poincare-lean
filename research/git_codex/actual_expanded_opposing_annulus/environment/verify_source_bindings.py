#!/usr/bin/env python3
"""Author source/receipt/object binding. No compiler, Git, network or model calls."""
from pathlib import Path
import json,hashlib,re,datetime
r=Path(__file__).resolve().parent.parent
sha=lambda p:hashlib.sha256(Path(p).read_bytes()).hexdigest()
cfg=json.loads((r/'environment/verification_config.json').read_text())
ep=r/'environment/environment.json';env=json.loads(ep.read_text())
pp=Path(env['parent_environment']['path']);parent=json.loads(pp.read_text())
assert sha(pp)==sha(r/'environment/parent_environment.json')==cfg['parent_environment_sha256']
assert env['LEAN_PATH'].split(':')==[str(r/'objects'),str(r/'source')]+parent['LEAN_PATH'].split(':')
assert env['explicit_module_aliases']==parent['explicit_module_aliases'] and env['watchdog']==parent['watchdog']
assert env['watchdog']['timeout_seconds']==240 and env['watchdog']['rss_limit_bytes']==8589934592
paths=[Path(p) for p in env['LEAN_PATH'].split(':')]
first=lambda m:next(p/(m+'.olean') for p in paths if (p/(m+'.olean')).is_file())
accepted=[]
for m in cfg['owned']:
 s=r/'source'/(m+'.lean');o=first(m)
 assert o==r/'objects'/(m+'.olean')
 assert not any((p/(m+'.olean')).exists() for p in paths[2:]),('own shadows parent',m)
 rows=[]
 for f in sorted((r/'build').glob(m+'-*.json')):
  d=json.loads(f.read_text())
  if d['exit_code']==0 and d['source_sha256']==sha(s) and d.get('olean_sha256')==sha(o):rows.append((f,d))
 assert rows,('no exact current successful own receipt',m)
 f,d=rows[-1];snap=Path(d['source_snapshot']);log=Path(d['log_path']);es=Path(d['environment_snapshot'])
 assert sha(s)==sha(snap)==d['source_sha256']==d['source_sha256_after']==d['source_snapshot_sha256']
 assert sha(o)==d['olean_sha256'] and sha(log)==d['log_sha256']
 assert sha(es)==d['environment_sha256']==d['environment_sha256_after']==sha(ep)
 assert d['raw_exit_code']==0 and not d['watchdog_reason'] and not d['timed_out']
 assert d['wrapper_sha256']==sha(r/'environment/build.py')
 assert '-DmaxHeartbeats=8000000' in d['command'] and d['command'][0]==env['lean']
 assert not re.search('warning:|error:|sorryAx|SELF_WATCHDOG',log.read_text())
 accepted.append(dict(module=m,source=str(s),source_sha256=sha(s),first_object=str(o),object_sha256=sha(o),receipt=str(f),receipt_sha256=sha(f),source_snapshot=str(snap),log=str(log),log_sha256=sha(log),environment_snapshot=str(es),environment_sha256=sha(es),wrapper_sha256=d['wrapper_sha256'],warnings=0,actual_source_bound=True))
assert sha(r/'source/ExpandedOpposingAnnulusTarget.lean')==cfg['raw_source_sha256']
raw=(r/'source/ExpandedOpposingAnnulusTarget.lean').read_text()
main=(r/'source/ExpandedOpposingAnnulusMain.lean').read_text()
body=raw.split('def expandedOpposingAnnulusTarget : Prop :=',1)[1].split('end Poincare4D.ActualExpandedOpposingAnnulus',1)[0].strip()
literal=main.split('theorem actual_expanded_opposing_annulus_literal :',1)[1].split(' := actual_expanded_opposing_annulus',1)[0].strip()
assert re.sub(r'\s+','',body)==re.sub(r'\s+','',literal)
gate=accepted[-1];assert gate['module']==cfg['gate'];log=Path(gate['log']).read_text()
g=re.search(r'ALL (\d+) private (\d+) generated (\d+) CLOSURE (\d+) SUPPLIERS (\d+) EXACT_TARGETS (\d+) FULL_LITERALS (\d+) EXPANDED_ANNULUS_TARGETS 1 ORIGINAL_TARGETS 0 STD3',log);assert g
assert int(g[6])==int(g[7])==1
assert 'SAME_FAMILY_OLD_E_LITERAL_SOURCE_PAIR_LIFT_EXPANDED_STRICT_RIGHT_FOOT_JOINT_VALUE_CONTINUITY_NO_UNIT_IN_CUT_OR_R_RESELECT' in log
uses=re.findall(r'^USES (.+)$',log,re.M);assert len(set(uses))==len(uses)==int(g[5])
assert len(re.findall(r'^SUPPLIED ',log,re.M))==1 and len(re.findall(r'^LITERAL ',log,re.M))==1
# Retain every actual official attempt, not only current successful records.
attempts=[]
for f in sorted((r/'build').glob('*.json')):
 if not re.fullmatch(r'[A-Za-z][A-Za-z0-9_]*-[0-9]{3,}\.json',f.name):continue
 d=json.loads(f.read_text())
 assert sha(d['source_snapshot'])==d['source_sha256']==d['source_snapshot_sha256']
 assert sha(d['log_path'])==d['log_sha256'] and sha(d['environment_snapshot'])==d['environment_sha256']
 assert d['wrapper_sha256']==sha(r/'environment/build.py')
 attempts.append(dict(path=str(f),sha256=sha(f),exit_code=d['exit_code'],watchdog_reason=d['watchdog_reason'],source_changed_during_build=d['source_sha256']!=d['source_sha256_after'],accepted_current=any(a['receipt']==str(f) for a in accepted)))
# Pin the genuinely selected existing compact-exhaustion producer, not a donor.
m=cfg['selected_provider'];o=first(m);s=o.parent.parent/'source'/(m+'.lean');rows=[]
for f in sorted((s.parent.parent/'build').glob(m+'-*.json')):
 d=json.loads(f.read_text())
 if d.get('exit_code')==0 and d.get('source_sha256')==sha(s) and d.get('olean_sha256',d.get('object_sha256'))==sha(o):rows.append((f,d))
assert rows,('no matching selected provider historical receipt',m)
f,d=rows[-1];limits=[]
assert not d.get('watchdog_reason') and not d.get('timed_out')
if d.get('raw_exit_code') is not None:assert d['raw_exit_code']==0
if 'source_sha256_after' in d:assert d['source_sha256_after']==sha(s)
else:limits.append('historical provider receipt lacks post-build source hash')
if d.get('source_snapshot') and Path(d['source_snapshot']).is_file():assert sha(d['source_snapshot'])==sha(s)
else:limits.append('historical provider receipt lacks immutable source snapshot')
if d.get('log_path') and Path(d['log_path']).is_file():
 if d.get('log_sha256'):assert sha(d['log_path'])==d['log_sha256']
 else:limits.append('historical provider receipt lacks log digest')
 assert not re.search('warning:|error:|sorryAx',Path(d['log_path']).read_text())
else:limits.append('historical provider receipt lacks retained log')
if d.get('environment_snapshot') and Path(d['environment_snapshot']).is_file():assert sha(d['environment_snapshot'])==d['environment_sha256']
else:limits.append('historical provider receipt lacks immutable environment snapshot')
if not d.get('wrapper_sha256'):limits.append('historical provider receipt lacks exact driver hash')
else:
 driver=s.parent.parent/'environment/build.py'
 if not driver.is_file() or sha(driver)!=d['wrapper_sha256']:
  limits.append('historical provider driver digest retained; matching current driver bytes unavailable, no exact current driver claim')
provider=dict(module=m,source=str(s),source_sha256=sha(s),first_object=str(o),object_sha256=sha(o),receipt=str(f),receipt_sha256=sha(f),source_snapshot=d.get('source_snapshot'),log=d.get('log_path'),log_sha256=d.get('log_sha256'),environment_snapshot=d.get('environment_snapshot'),environment_sha256=d.get('environment_sha256'),wrapper_sha256=d.get('wrapper_sha256'),historical_limits=limits,provider_rebuilt_by_this_scope=False)
pvp=pp.parent.parent/'VERIFICATION.json';assert sha(pvp)==cfg['parent_verification_sha256']
pv=json.loads(pvp.read_text())
for a in pv['accepted']:
 assert sha(a['source'])==a['source_sha256'] and sha(a['source_snapshot'])==a['source_sha256']
 assert sha(a['first_object'])==a['object_sha256'] and sha(a['receipt'])==a['receipt_sha256'] and sha(a['log'])==a['log_sha256']
frozen=json.loads((r/'environment/RAW_FREEZE_EVIDENCE.json').read_text())
assert frozen['source_sha256']==cfg['raw_source_sha256'] and not frozen['supplier_proved_at_raw_freeze']
rawreceipt=r/'build/ExpandedOpposingAnnulusTarget-001.json'
rawdata=json.loads(rawreceipt.read_text())
assert frozen['receipt_sha256']==sha(rawreceipt) and frozen['object_sha256']==rawdata['olean_sha256']
assert frozen['environment_sha256']==rawdata['environment_sha256']
assert frozen['root_reported_raw_freeze_commit']==cfg['raw_freeze_root_reported_commit']
v=dict(status='AUTHOR_COMPILED_SOURCE_BOUND_STD3_REAL_EXPANDED_OPPOSING_EXHAUSTION_LITERAL_SAME_E_NOT_ORIGINAL_ONLY_OR_INDEPENDENT_REVIEW',task=cfg['task'],at=datetime.datetime.now(datetime.timezone.utc).isoformat(),accepted=accepted,owned=int(g[1]),private=int(g[2]),generated=int(g[3]),actual_closure=int(g[4]),suppliers=uses,exact_targets=int(g[6]),literal_consumers=int(g[7]),expanded_annulus_targets_supplied=1,original_targets_supplied=0,standard_axioms=['propext','Classical.choice','Quot.sound'],selected_provider_pins=[provider],parent_environment=str(pp),parent_environment_sha256=sha(pp),parent_verification=str(pvp),parent_verification_sha256=sha(pvp),current_environment_sha256=sha(ep),own_two_plus_entire_parent_exact=True,finite_limits_preserved=env['watchdog'],explicit_aliases_preserved=True,driver_sha256=sha(r/'environment/build.py'),actual_official_lean=env['lean'],lean_binary_sha256=sha(env['lean']),attempts_observed=attempts,official_compiler_calls=len(attempts),failed_attempts=sum(a['exit_code']!=0 for a in attempts),guard_hits=sum(bool(a['watchdog_reason']) for a in attempts),raw_freeze_root_reported_commit=cfg['raw_freeze_root_reported_commit'],raw_source_sha256=cfg['raw_source_sha256'],raw_freeze_evidence_sha256=sha(r/'environment/RAW_FREEZE_EVIDENCE.json'),full_literal_exact_whitespace_match=True,actual_uniform_mixed_hit_exhaustion_reused=True,same_family_e_r_R_preserved=True,nonempty_index_or_unit_in_cut_assumption_added=False,whole_library_rebuilt=False,independent_review_claimed=False,original_theorem_complete=False,binder_source_sha256=sha(__file__),verification_config_sha256=sha(r/'environment/verification_config.json'),inherited_parent_limits_not_erased=True)
(r/'VERIFICATION.json').write_text(json.dumps(v,indent=2)+'\n')
print('ACTUAL_EXPANDED_OPPOSING_ANNULUS_SOURCE_BINDING_PASS',g.groups(),'1RAW1LITERAL',len(attempts),v['failed_attempts'],v['guard_hits'])
print('VERIFICATION',sha(r/'VERIFICATION.json'))
