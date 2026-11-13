#!/usr/bin/env python3
"""Read-only evidence checks; writes only VERIFICATION.json inside this scope."""
from pathlib import Path
import datetime,hashlib,json,re,subprocess
R=Path(__file__).resolve().parent
H=lambda p:hashlib.sha256(Path(p).read_bytes()).hexdigest()
config=R/'environment/environment.json'
e=json.loads(config.read_text())
assert e['max_seconds']==240 and e['max_rss_gb']==8
assert Path(e['scope'])==R and e['LEAN_PATH'].split(':')[0]==str(R/'objects')
assert e['LEAN_PATH'].split(':')[1]==str(R.parent/'actual_original_cap_finger_initial_state/objects')
prior=R.parent/'actual_original_cap_finger_initial_state'
pj=json.loads((prior/'environment/environment.json').read_text())
assert e['LEAN_PATH'].split(':')[1:]==pj['LEAN_PATH'].split(':')
assert e['lean']==pj['lean'] and H(R/'environment/build.py')==H(prior/'environment/build.py')
assert H(R/'dev/probe/run.py')==H(prior/'dev/probe/run.py')
modules=['OriginalJointDataTarget','ProtectedMidpointTarget','ProtectedMidpointCore',
 'JointPreparationTarget','JointCorrectionCore','ThickenedPreparationTarget','ThickenedPairTarget',
 'ThickenedPreparationCore','JointMixedTarget','JointDataCore','JointDataIteration',
 'GPDimensionObstruction','JointAuditOwned','JointAuditContracts','JointDataAudit']
results=[]
last_finish=None
for m in modules:
 src=R/'source'/(m+'.lean')
 receipts=sorted((R/'build').glob(m+'-*.json'))
 assert receipts,m
 failed=0
 for p in receipts:
  j=json.loads(p.read_text())
  assert j['module']==m and j['environment_sha256']==H(config)
  assert H(j['source_snapshot'])==j['source_snapshot_sha256']==j['source_sha256']
  assert H(j['log_path'])==j['log_sha256']
  failed+=j['exit_code']!=0
 assert failed<3,(m,failed)
 j=json.loads(receipts[-1].read_text())
 assert j['exit_code']==0 and j['watchdog_kill'] is None
 assert j['peak_rss_kb']<=8*1048576
 assert j['source_sha256']==j['source_sha256_after']==H(src)
 assert j['command']==[e['lean'],'-DautoImplicit=false','-DmaxHeartbeats=8000000',
  '--root='+str(R/'source'),str(src),'-o',str(R/'objects'/(m+'.olean'))]
 assert j['cwd']==str(R) and H(j['olean_path'])==j['olean_sha256']
 start=datetime.datetime.fromisoformat(j['started_at'])
 finish=datetime.datetime.fromisoformat(j['finished_at'])
 assert (finish-start).total_seconds()<245
 if last_finish is not None:assert start>=last_finish,(m,'official module order')
 last_finish=finish
 probes=[]; bad=[]
 for run in sorted((R/'dev/probe/runs').glob('*-'+m)):
  snap=run/(m+'.lean.txt');log=run/'log.txt'
  text=log.read_text()
  passed='exit=0 killed=None ' in text
  if not passed: bad.append(str(run.relative_to(R)))
  if passed and H(snap)==H(src) and snap.stat().st_mtime<=start.timestamp():probes.append(str(run.relative_to(R)))
 assert probes,(m,'no passing identical pre-official probe')
 assert len(bad)<15,(m,'probe strike threshold')
 results.append(dict(module=m,receipt=str(receipts[-1].relative_to(R)),exit_code=j['exit_code'],
  failed_official=failed,failed_probes=bad,passing_probe=probes[-1],source_sha256=H(src),
  receipt_sha256=H(receipts[-1]),olean_sha256=j['olean_sha256']))
freeze=[]
for line in (R/'TARGET_FREEZE.sha256').read_text().splitlines():
 h,p=line.split('  ',1);assert H(R/p)==h,(p,'frozen statement changed');freeze.append(p)
assert freeze==['source/OriginalJointDataTarget.lean','source/ProtectedMidpointTarget.lean',
 'source/JointPreparationTarget.lean','source/ThickenedPreparationTarget.lean',
 'source/ThickenedPairTarget.lean','source/JointMixedTarget.lean']
suppliers=[]
consumed={'NativeWhitneyLowerTwistProtectedRoomCore','NativeWhitneyTwistCorrectPrescribedMain',
 'InitialStateAssembly','OriginalWhitneyThickenedAtTarget'}
for pin in json.loads((R/'dev/supplier_pins.json').read_text()):
 p=Path(pin['source']);assert H(p)==pin['sha256']
 repo=Path('/Users/zeng/Lean4D-worktrees/claude-q') if '/claude-q/' in str(p) else R.parents[2]
 rel=p.relative_to(repo)
 blob=subprocess.run(['git','show',pin['commit']+':'+str(rel)],cwd=repo,
  check=True,capture_output=True).stdout
 assert hashlib.sha256(blob).hexdigest()==pin['sha256']
 record=dict(**pin)
 if pin['module'] in consumed:
  obj=next(Path(q)/(pin['module']+'.olean') for q in e['LEAN_PATH'].split(':')
   if (Path(q)/(pin['module']+'.olean')).exists())
  candidates=[]
  for root in {p.parent.parent,obj.parent.parent}:
   for rp in (root/'build').glob(pin['module']+'-*.json'):
    j=json.loads(rp.read_text())
    if j.get('exit_code')==0 and j.get('source_sha256')==pin['sha256'] and j.get('olean_sha256')==H(obj):
     assert H(j['log_path'])==j['log_sha256'];candidates.append(rp)
  assert candidates,(pin['module'],'unbound consumed supplier object')
  record.update(resolved_object=str(obj),olean_sha256=H(obj),receipt=str(sorted(candidates)[-1]))
 suppliers.append(record)
owned=(R/'build/JointAuditOwned-001.log').read_text()
contracts=(R/'build/JointAuditContracts-001.log').read_text()
audit=(R/'build/JointDataAudit-001.log').read_text()
assert re.search(r'ALL \d+ private \d+ generated \d+ CLOSURE \d+ .*STD3',owned)
assert 'JOINT_CONTRACTS_PASS EXACT_6 RESIDUALS_2 ORIGINS_3 SINGLE_CALLS_7 RAW_R1_R2_R3_UNCHANGED' in contracts
assert 'JOINT_DATA_AUDIT_PASS' in audit
closures=[]
for gate_log in [owned,contracts,audit]:
 match=re.search(r'ROOT_CLOSURE_PASS ROOTS (\d+) CONSTANTS (\d+) UNKNOWN_THROWS',gate_log)
 assert match,'missing explicit delivered-root closure audit'
 closures.append(tuple(map(int,match.groups())))
assert len(set(closures))==1 and closures[0]==(108,100597),closures
for m in modules[:12]:
 s=(R/'source'/(m+'.lean')).read_text()
 assert not re.search(r'\b(sorry|admit|sorryAx|unsafe|partial|implemented_by|native_decide|axiom)\b',s),m
v=dict(status='PASS',original_theorem='INCOMPLETE',unconditional_original_initialization=False,
 residual_packets=['originalPairPreparationTarget','originalSelectedMixedPacket'],R3='proved on same produced D, conditional on preparation',
 all_audits_check_unknown_constants=True,root_closures=closures,
 fixed_original_joint_tuple_is_input=False,conditional_joint_existence=True,environment_sha256=H(config),
 build_driver_sha256=H(R/'environment/build.py'),probe_driver_sha256=H(R/'dev/probe/run.py'),
 freeze=freeze,official=results,suppliers=suppliers)
(R/'VERIFICATION.json').write_text(json.dumps(v,indent=2)+'\n')
print('VERIFICATION PASS: frozen statements, 15 official modules, prior probes, source/object pins, throwing audits.')
