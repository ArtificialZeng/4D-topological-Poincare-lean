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
modules=['SameGMixedHitTarget','SameGMixedHitMask','SameGMixedHitFamily','SameGMixedHitCompact','SameGMixedHitChart','SameGMixedHitNative','SameGMixedHitLiteral','SameGMixedHitLocal','SameGMixedHitFinite','SameGMixedHitMain','AuditSameGMixedHitLeaves','AuditSameGMixedHit']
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
gatelog=Path(accepted[-1]['log']).read_text();match=re.search(r'ALL (\d+) private (\d+) generated (\d+) CLOSURE (\d+) SUPPLIERS (\d+) EXACT_TARGETS 4 FULL_LITERALS 2 FINAL_GENERIC_TARGETS 1 ORIGINAL_TARGETS 0 STD3',gatelog);assert match
assert 'LOCAL_PREMISE_DISCHARGED' in gatelog
assert (root/'source/SameGMixedHitTarget.lean').read_bytes()==(root/'build/SameGMixedHitTarget-002.source.lean.txt').read_bytes()
assert sha(root/'source/SameGMixedHitTarget.lean')=='a6c0c934b71be8524baa4099f9935bf367795701997ae330dc5d5f0c7fc744de'
for m,n in [('SameGMixedHitFamily','001'),('SameGMixedHitFinite','001')]:
 assert (root/'source'/(m+'.lean')).read_bytes().startswith((root/'build'/(m+'-'+n+'.source.lean.txt')).read_bytes())
local_source=(root/'source/SameGMixedHitLocal.lean').read_text()
for header in ['import SameGMixedHitChart\n','import ComplexTwoOpenInverseMain\n','import SameGMixedHitNative\n']:
 assert local_source.count(header)==1;local_source=local_source.replace(header,'',1)
assert local_source.encode().startswith((root/'build/SameGMixedHitLocal-002.source.lean.txt').read_bytes())
raw=(root/'source/SameGMixedHitTarget.lean').read_text().split('def sameGMixedHitContinuationTarget : Prop :=',1)[1].split('end Poincare4D.ActualSameGMixedHitContinuation',1)[0].strip()
full_literal=(root/'source/SameGMixedHitLiteral.lean').read_text().split('def sameGMixedHitContinuationLiteral : Prop :=',1)[1].split('theorem sameGMixedHitContinuation_full_expansion',1)[0].strip();assert raw==full_literal
main=(root/'source/SameGMixedHitMain.lean').read_text();main_literal=main.split('theorem actual_same_g_mixed_hit_continuation_literal :',1)[1].split(' := actual_same_g_mixed_hit_continuation',1)[0].strip();assert raw==main_literal
assert 'actual_finite_mixed_continuation_assembly actual_same_g_mixed_local_branch' in main
cv=child/'VERIFICATION.json';assert sha(cv)=='b78b54646cc0110c637906fe01c9e4ec18376b0ae11c78dcf9e511b271424674'
cdata=json.loads(cv.read_text())
for row in cdata['accepted']:
 rr=json.loads(Path(row['receipt']).read_text());assert rr['exit_code']==0 and sha(Path(row['source']))==rr['source_sha256']==sha(Path(row['source_snapshot']))
 assert sha(Path(row.get('first_object',row.get('object',''))))==row['object_sha256']
selected=[]
for m in ['GlobalPlumbingTarget','GlobalPlumbingLinear','DoublePointTarget','SmoothInverse','NativeInteriorCharts','FiniteMixedPlumbingTarget','OriginalMixedTransportTarget','ComplexTwoOpenInverseCore','ComplexTwoOpenInverseMain']:
 obj=next((Path(x)/(m+'.olean') for x in env['LEAN_PATH'].split(':') if (Path(x)/(m+'.olean')).exists()),None);assert obj
 src=next((q for x in env['LEAN_PATH'].split(':') for q in [Path(x)/(m+'.lean'),Path(x).parent/'source'/(m+'.lean')] if q.exists()),None);assert src
 selected.append(dict(module=m,first_object=str(obj),object_sha256=sha(obj),current_source=str(src),current_source_sha256=sha(src),limit='Selected current source and actual first object pinned separately; no new independent parent/compiler rebuild claimed'))
allrs=[(f,json.loads(f.read_text())) for f in sorted((root/'build').glob('*.json')) if re.match(r'.*-\d+\.json$',f.name)]
record=dict(status='AUTHOR_COMPILED_SOURCE_BOUND_STD3_FULL_GENERIC_TARGET_NOT_ORIGINAL_ONLY_OR_INDEPENDENT_FRESH_REBUILD',at=datetime.datetime.now(datetime.timezone.utc).isoformat(),accepted=accepted,owned=int(match[1]),private=int(match[2]),generated=int(match[3]),actual_closure=int(match[4]),suppliers=int(match[5]),exact_targets=4,literal_consumers=2,final_generic_targets_supplied=1,original_targets_supplied=0,standard_axioms=['propext','Classical.choice','Quot.sound'],parent_environment=str(parent),parent_environment_sha256=sha(parent),current_environment_sha256=sha(root/'environment/environment.json'),nonshadowing_after_parent_provider='actual_complex_two_open_inverse',explicit_aliases_preserved=True,finite_limits_preserved=env['watchdog'],driver_sha256=sha(root/'environment/build.py'),actual_official_lean=str(env['lean']),lean_binary_sha256=sha(Path(env['lean'])),selected_provider_pins=selected,attempts_observed=[{'path':str(f),'sha256':sha(f),'exit_code':r['exit_code'],'watchdog_reason':r['watchdog_reason']} for f,r in allrs],official_compiler_calls=len(allrs),failed_attempts=sum(r['exit_code']!=0 for f,r in allrs),guard_hits=sum(bool(r['watchdog_reason']) for f,r in allrs),diagnostic_probe_modules_not_accepted=['SameGMixedHitLocalAPI','SameGMixedHitCompactAPI'],full_local_branch_proved=True,full_finite_assembly_proved=True,full_same_g_continuation_target_proved=True,original_application_proved=False,independent_review_claimed=False,whole_library_rebuilt=False,original_theorem_complete=False,binder_source_sha256=sha(Path(__file__)))
(root/'VERIFICATION.json').write_text(json.dumps(record,indent=2)+'\n');print('FULL_GENERIC_SOURCE_BINDING_PASS',match.groups(),'4EXACT_2FULLLITERAL_FINALGENERIC1_ORIGINAL0')
