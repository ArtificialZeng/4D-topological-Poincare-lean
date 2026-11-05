#!/usr/bin/env python3
"""Bind only the genuinely completed partial-proof modules; never mark final target supplied."""
from pathlib import Path
import json,hashlib,re,datetime
root=Path(__file__).resolve().parent.parent
H=Path('/Users/zeng/.codex/.chatgpt-projects/g-p-6ad1415d97d4819196422fe58fd19182')
sha=lambda p:hashlib.sha256(p.read_bytes()).hexdigest()
parent=root.parent/'actual_original_protected_field_euler/environment/environment.json'
assert sha(parent)=='ced72375aa2e783982ebf91b82715ec4e61829ec7aa5d01e46f47e3915ee42c1'
env=json.loads((root/'environment/environment.json').read_text());pd=json.loads(parent.read_text())
child=root.parent/'actual_complex_two_open_inverse'
assert env['LEAN_PATH'].split(':')==[str(root/'objects'),str(root/'source'),*pd['LEAN_PATH'].split(':'),str(child/'objects'),str(child/'source')]
assert env['explicit_module_aliases']==pd['explicit_module_aliases']
assert env['watchdog']==pd['watchdog']
assert env['watchdog']['timeout_seconds']<=240 and env['watchdog']['rss_limit_bytes']<=8*1024**3
assert sha(root/'environment/build.py')=='cc8227c4866850cc34fb638246c831ed4f67434ffff170114c96ed60c1aca557'
assert Path(env['lean'])==H/'toolchains/lean-4.35.0-darwin_aarch64/bin/lean'
modules=['SameGMixedHitTarget','SameGMixedHitMask','SameGMixedHitFamily','SameGMixedHitCompact','SameGMixedHitChart','AuditSameGMixedHitLeaves']
accepted=[]
for m in modules:
 src=root/'source'/(m+'.lean');obj=root/'objects'/(m+'.olean')
 rows=[]
 for rpath in sorted((root/'build').glob(m+'-*.json')):
  r=json.loads(rpath.read_text())
  if r['exit_code']==0 and r['source_sha256']==sha(src) and r.get('olean_sha256')==sha(obj):rows.append((rpath,r))
 assert rows,('No exact successful source/object receipt',m)
 rp,r=rows[-1];snapshot=Path(r['source_snapshot']);log=Path(r['log_path']);es=Path(r['environment_snapshot'])
 assert sha(src)==sha(snapshot)==r['source_sha256']==r['source_sha256_after']==r['source_snapshot_sha256']
 assert sha(log)==r['log_sha256'];assert sha(es)==r['environment_sha256']==r['environment_sha256_after'];assert r['wrapper_sha256']==sha(root/'environment/build.py')
 assert r['watchdog_reason'] is None and r['command'][-2]=='-o' and r['command'][-1]==str(obj)
 assert '-DmaxHeartbeats=8000000' in r['command']; assert not any(x in log.read_text() for x in ['warning:','error:','sorryAx','SELF_WATCHDOG'])
 old=json.loads(es.read_text());assert old['lean']==env['lean'] and old['watchdog']==env['watchdog'] and old['explicit_module_aliases']==env['explicit_module_aliases']
 assert old['LEAN_PATH'] in [':'.join([str(root/'objects'),str(root/'source'),pd['LEAN_PATH']]),env['LEAN_PATH']]
 accepted.append(dict(module=m,source=str(src),source_sha256=sha(src),object=str(obj),object_sha256=sha(obj),receipt=str(rp),receipt_sha256=sha(rp),source_snapshot=str(snapshot),log=str(log),environment_snapshot=str(es),environment_sha256=sha(es),warnings=0,actual_source_bound=True))
gatelog=Path(accepted[-1]['log']).read_text();match=re.search(r'ALL (\d+) private (\d+) generated (\d+) CLOSURE (\d+) ROOTS (\d+) SUPPLIERS (\d+) EXACT_AUXILIARY_TYPES 1 FINAL_TARGETS 0 STD3',gatelog);assert match
assert 'LEAF_ONLY_ACTUAL_MASK' in gatelog
selected=[]
for m in ['GlobalPlumbingTarget','DoublePointTarget','SmoothInverse','NativeInteriorCharts','FiniteMixedPlumbingTarget','OriginalMixedTransportTarget']:
 obj=next((Path(x)/(m+'.olean') for x in env['LEAN_PATH'].split(':') if (Path(x)/(m+'.olean')).exists()),None);assert obj
 src=next((q for x in env['LEAN_PATH'].split(':') for q in [Path(x)/(m+'.lean'),Path(x).parent/'source'/(m+'.lean')] if q.exists()),None);assert src
 selected.append(dict(module=m,first_object=str(obj),object_sha256=sha(obj),current_source=str(src),current_source_sha256=sha(src),limit='Selected current source and actual first object pinned separately; no new independent parent/compiler rebuild claimed'))
allrs=[(f,json.loads(f.read_text())) for f in sorted((root/'build').glob('*.json')) if re.match(r'.*-\d+\.json$',f.name)]
record=dict(status='LEAF_ONLY_OWNED_STD3_SAFETY_SOURCE_BINDING_PASS_FINAL_RAW_UNPROVED',at=datetime.datetime.now(datetime.timezone.utc).isoformat(),accepted=accepted,owned=int(match[1]),private=int(match[2]),generated=int(match[3]),actual_closure=int(match[4]),actual_proof_roots=int(match[5]),suppliers=int(match[6]),exact_auxiliary_types=1,final_targets_supplied=0,standard_axioms=['propext','Classical.choice','Quot.sound'],parent_environment=str(parent),parent_environment_sha256=sha(parent),current_environment_sha256=sha(root/'environment/environment.json'),nonshadowing_after_parent_provider='actual_complex_two_open_inverse',explicit_aliases_preserved=True,finite_limits_preserved=env['watchdog'],driver_sha256=sha(root/'environment/build.py'),actual_official_lean=str(env['lean']),lean_binary_sha256=sha(Path(env['lean'])),selected_provider_pins=selected,attempts_observed=[{'path':str(f),'sha256':sha(f),'exit_code':r['exit_code'],'watchdog_reason':r['watchdog_reason']} for f,r in allrs],official_compiler_calls_observed=len(allrs),failed_attempts_observed=sum(r['exit_code']!=0 for f,r in allrs),guard_hits_observed=sum(bool(r['watchdog_reason']) for f,r in allrs),diagnostic_probe_modules_not_accepted=['SameGMixedHitLocalAPI','SameGMixedHitCompactAPI'],full_local_branch_proved=False,full_finite_assembly_proved=False,full_same_g_continuation_target_proved=False,original_application_proved=False,independent_review_claimed=False,whole_library_rebuilt=False,original_theorem_complete=False,binder_source_sha256=sha(Path(__file__)))
(root/'LEAF_VERIFICATION.json').write_text(json.dumps(record,indent=2)+'\n');print('LEAF_SOURCE_BINDING_PASS',match.groups(),'FINAL_TARGETS0')
