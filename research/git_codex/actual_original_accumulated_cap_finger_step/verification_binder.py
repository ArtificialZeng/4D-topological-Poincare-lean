#!/usr/bin/env python3
"""Bind phase-2 sources, official receipts, actual suppliers and frozen phase-1 files."""
from pathlib import Path
from datetime import datetime,timezone
import json,hashlib,re,subprocess
r=Path(__file__).resolve().parent
h=lambda p:hashlib.sha256(Path(p).read_bytes()).hexdigest()
read=lambda p:json.loads(Path(p).read_text())
frozen=['OriginalAccumulatedCapFingerStepTarget','OriginalAccumulatedCapFingerStepLiteral','OriginalAccumulatedCapFingerIterationTarget']
new=['CapFingerTypes','CapFingerWindow','CapFingerUpdate','CapFingerFinish','CapFingerCore','CapFingerMain','CapFingerFiniteWalk','CapFingerIteration','CapFingerAuditOwned','CapFingerAuditContracts','CapFingerAuditConsumption','CapFingerAudit']
mods=frozen+new
initial=read(r/'dev/probe/phase2/INITIAL_FILES.json')
for name,sha in initial.items():
 if name in ('HANDOFF.md','HANDOFF.sha256'):
  assert h(r/'dev/probe/phase2'/name)==sha
 else:assert h(r/name)==sha,('phase-1 file changed',name)
for line in (r/'TARGET_FREEZE.sha256').read_text().splitlines():
 sha,name=line.split('  ',1);assert h(r/name)==sha
assert {p.stem for p in (r/'source').glob('*.lean')}==set(mods)
env=read(r/'environment/environment.json');cfg=r/'environment/environment.json';driver=r/'environment/build.py'
assert env['watchdog']['timeout_seconds']==240 and env['watchdog']['rss_limit_bytes']==8589934592
paths=list(map(Path,env['LEAN_PATH'].split(':')))
assert len(paths)==1740
lib=Path(env['lean']).parent.parent/'lib/lean'
def first(m):
 pkg=m.split('.')[0];p=next(p for p in paths+[lib] if (p/pkg).is_dir() or (p/(pkg+'.olean')).is_file())
 o=p/(m.replace('.','/')+'.olean');assert o.is_file(),o;return o

def bind(a):
 assert a['source_sha256']==a['source_sha256_after']==a['source_snapshot_sha256']==h(a['source_snapshot'])
 assert a['log_sha256']==h(a['log_path'])
 assert a['environment_sha256']==a['environment_sha256_after']==h(a['environment_snapshot'])

def success(a,src,obj):
 assert a['exit_code']==a['raw_exit_code']==0 and not a['watchdog_reason'] and not a['timed_out']
 assert a['source_sha256']==h(src) and a['olean_sha256']==h(obj) and Path(a['olean_path'])==obj
 assert not re.search(r'\b(?:warning:|error:|sorryAx\b)',Path(a['log_path']).read_text())

attempts=[];accepted={};failures={m:0 for m in mods}
for p in sorted((r/'build').glob('*.json')):
 a=read(p);bind(a);m=a['module'];assert m in mods
 src=r/'source'/(m+'.lean');obj=r/'objects'/(m+'.olean')
 assert a['command']==[env['lean'],'-DautoImplicit=false','-DmaxHeartbeats=8000000','--root='+str(r/'source'),str(src),'-o',str(obj)]
 assert a['cwd']==str(r) and a['wrapper_sha256']==h(driver) and a['environment_sha256']==h(cfg)
 row=dict(receipt=str(p),receipt_sha256=h(p),**a);attempts.append(row)
 if a['exit_code']!=0:failures[m]+=1
 elif a['source_sha256']==h(src):
  success(a,src,obj);assert first(m)==obj;accepted[m]=row
assert set(accepted)==set(mods) and all(n<3 for n in failures.values())
probes=[];probe_fail={}
for p in sorted((r/'dev/probe').glob('*-*.json')):
 a=read(p);bind(a);probes.append(dict(receipt=str(p),receipt_sha256=h(p),**a))
 if a['exit_code']!=0:probe_fail[a['module']]=probe_fail.get(a['module'],0)+1
assert all(n<15 for n in probe_fail.values())
for m in new:
 a=accepted[m]
 assert any(p['module']==m and p['exit_code']==0 and p['source_sha256']==a['source_sha256'] and p['finished_at']<=a['started_at'] for p in probes),('no passing prior probe',m)
for a,b in zip(new,new[1:]):assert accepted[a]['finished_at']<=accepted[b]['started_at'],('module order',a,b)
assert accepted['CapFingerIteration']['finished_at']<=datetime.fromtimestamp((r/'INITIAL_STATE.md').stat().st_mtime,timezone.utc).isoformat()
assert datetime.fromtimestamp((r/'INITIAL_STATE.md').stat().st_mtime,timezone.utc).isoformat()<=accepted['CapFingerAuditOwned']['started_at']
log='\n'.join(Path(accepted[m]['log_path']).read_text() for m in new[-4:])
mt=re.search(r'ALL (\d+) private (\d+) generated (\d+) CLOSURE (\d+) SUPPLIERS (\d+) EXACT_TARGETS (\d+) LITERALS (\d+) STD3',log)
assert mt
counts=dict(zip(['owned','private','generated','closure','suppliers','exact_targets','literals'],map(int,mt.groups())))
assert counts['suppliers']==13 and counts['exact_targets']==3 and counts['literals']==1
assert 'FROZEN_RAW_LITERAL_ITERATION_EXACT LITERAL_CONSUMPTION_PASS' in log
assert 'ITERATION_ONLY_STEP_HYPOTHESIS_PASS' in log
assert 'AUDIT_AGGREGATE_PASS CONDITIONAL_MIXED_CLEARING CAP_DOUBLES_ADDED INITIAL_STATE_ASSUMED' in log
calls=re.findall(r'^SINGLE_CALL (\S+) (\S+) (\d+) AUX_CLOSURE (\d+)$',log,re.M)
assert len(calls)==13 and all(c[2]=='1' for c in calls)
providers=re.findall(r'^PROVIDER (\S+) (\S+)$',log,re.M);assert len(providers)==13
bindings=[]
for m,name in providers:
 obj=first(m);scope=obj.parent.parent;src=scope/'source'/(m+'.lean');assert src.is_file()
 rs=[]
 for p in sorted((scope/'build').glob(m+'-*.json')):
  a=read(p)
  if a.get('exit_code')==0 and a.get('source_sha256')==h(src) and a.get('olean_sha256')==h(obj):
   bind(a);success(a,src,obj);rs.append((p,a))
 assert rs,('no source-bound supplier receipt',m)
 p,a=rs[-1];row=dict(module=m,name=name,source=str(src),source_sha256=h(src),object=str(obj),object_sha256=h(obj),receipt=str(p),receipt_sha256=h(p),environment_sha256=a['environment_sha256'])
 if m not in mods:
  repo=next(p for p in src.parents if (p/'.git').exists())
  pin=subprocess.check_output(['git','-C',str(repo),'log','-1','--format=%H','--',str(src.relative_to(repo))]).decode().strip()
  assert subprocess.check_output(['git','-C',str(repo),'show',pin+':'+str(src.relative_to(repo))])==src.read_bytes()
  row['source_commit']=pin
 bindings.append(row)
by_name={b['name']:b for b in bindings}
# One source invocation as well as one consuming proof declaration through generated auxiliaries.
readers={
'originalAccumulatedCapFingerStepTarget_holds':'CapFingerCore',
'cap_finger_original_window':'CapFingerWindow','cap_finger_original_finish':'CapFingerFinish',
'cap_finger_state_update':'CapFingerUpdate','actual_second_cap_finger_native':'OriginalQtProtectedSecondCapFingerMoveNative',
'originalAccumulatedCapFingerIterationTarget_holds':'CapFingerIteration','finite_walk':'CapFingerFiniteWalk'}
for reader,supplier,_,_ in calls:
 short=reader.rsplit('.',1)[1];mod=readers[short]
 obj=first(mod);src=obj.parent.parent/'source'/(mod+'.lean');text=src.read_text()
 marker='theorem '+short
 assert marker in text
 body=text.split(marker,1)[1].split(' := by',1)[1]
 # Limit generic-walk source before its print command; all other readers are the final theorem in their module.
 body=body.split('#print axioms',1)[0]
 token=supplier.rsplit('.',1)[1]
 assert len(re.findall(r'\b'+re.escape(token)+r'\b',body))==1,('source call count',reader,supplier)

out=dict(status='AUTHOR_COMPILED_SOURCE_BOUND_STD3_CONDITIONAL_MIXED_CLEARING',at=datetime.now(timezone.utc).isoformat(),scope=str(r),
 step_supplier_proved=True,literal_consumer_proved=True,iteration_supplier_proved=True,initial_state_supplied=False,
 unconditional_original_application=False,original_theorem_complete=False,final_simultaneous_signed_chart_ledger=False,
 clears_remaining_interior_lens_cap_mixed_pairs=True,cap_double_images_added_per_step=2,ordered_cap_self_pairs_added_per_step=4,
 counts=counts,standard_axioms=['propext','Classical.choice','Quot.sound'],accepted=[accepted[m] for m in mods],all_official_attempts=attempts,
 official_failed_per_module=failures,probe_failed_per_module=probe_fail,probes=probes,guard_hits=sum(bool(p['watchdog_reason']) for p in attempts+probes),
 actual_suppliers=bindings,single_call_edges=calls,environment_sha256=h(cfg),driver_sha256=h(driver),lean_path_entries=len(paths),
 frozen_phase1_commit='8d09c6ff2',initial_files_checked=len(initial),raw_review=str(r.parent/'lead_review_cap_finger_step/REVIEW.md'),
 raw_review_sha256=h(r.parent/'lead_review_cap_finger_step/REVIEW.md'),initial_state_accounting_sha256=h(r/'INITIAL_STATE.md'),
 independent_implementation_review=False,no_git_mutation=True,no_environment_repair=True)
p=r/'PHASE2_VERIFICATION.json'
if p.exists():
 old=read(p);old.pop('at');check=dict(out);check.pop('at');assert old==check,'verification drift'
else:p.write_text(json.dumps(out,indent=2,ensure_ascii=False)+'\n')
print(json.dumps(dict(status='PASS',verification_sha256=h(p),counts=counts,official_builds=len(attempts),failed_official=sum(failures.values()),failed_probes=sum(probe_fail.values())),indent=2))
