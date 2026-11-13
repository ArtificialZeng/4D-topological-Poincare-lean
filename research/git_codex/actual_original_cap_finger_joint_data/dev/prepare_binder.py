from pathlib import Path
r=Path(__file__).resolve().parent.parent;b=r.parent
s=(b/'actual_original_cap_finger_initial_state/verification_binder.py').read_text()
a=s.index("modules=[");e=s.index('\nresults=[]',a)
s=s[:a]+'''modules=['OriginalJointDataTarget','ProtectedMidpointTarget','ProtectedMidpointCore',
 'JointPreparationTarget','JointCorrectionCore','ThickenedPreparationTarget','ThickenedPairTarget',
 'ThickenedPreparationCore','JointMixedTarget','JointDataCore','JointDataIteration',
 'GPDimensionObstruction','JointAuditOwned','JointAuditContracts','JointDataAudit']'''+s[e:]
s=s.replace("actual_original_accumulated_cap_finger_step/objects","actual_original_cap_finger_initial_state/objects")
a=s.index('assert freeze==');e=s.index('\nsuppliers=[]',a)
s=s[:a]+'''assert freeze==['source/OriginalJointDataTarget.lean','source/ProtectedMidpointTarget.lean',
 'source/JointPreparationTarget.lean','source/ThickenedPreparationTarget.lean',
 'source/ThickenedPairTarget.lean','source/JointMixedTarget.lean']'''+s[e:]
a=s.index('for pin in json.loads');e=s.index("owned=(R/",a)
s=s[:a]+'''consumed={'NativeWhitneyLowerTwistProtectedRoomCore','NativeWhitneyTwistCorrectPrescribedMain',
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
'''+s[e:]
s=s.replace('InitialAuditOwned-001','JointAuditOwned-001').replace('InitialAuditContracts-001','JointAuditContracts-001').replace('InitialStateAudit-001','JointDataAudit-001')
s=s.replace('FROZEN_TYPES_7 RESIDUAL_HYPOTHESES_3 SUPPLIER_ORIGINS_9 SINGLE_CALLS_6 PASS','JOINT_CONTRACTS_PASS EXACT_6 RESIDUALS_2 ORIGINS_3 SINGLE_CALLS_7 RAW_R1_R2_R3_UNCHANGED')
s=s.replace('INITIAL_STATE_AUDIT_PASS','JOINT_DATA_AUDIT_PASS').replace('modules[:9]','modules[:12]')
s=s.replace("residual_packets=['initialMarkPacket','initialMixedPacket','initialExitPacket']", "residual_packets=['originalPairPreparationTarget','originalSelectedMixedPacket'],R3='proved on same produced D, conditional on preparation'")
s=s.replace('fixed_original_joint_tuple_is_input=True','fixed_original_joint_tuple_is_input=False,conditional_joint_existence=True')
s=s.replace('12 official modules','15 official modules')
(r/'verification_binder.py').write_text(s)
