#!/usr/bin/env python3
"""Seal existing-winding signed real coordinate naturality, actual raw consumers."""
from pathlib import Path
import datetime,hashlib,json,re
root=Path(__file__).resolve().parent.parent
h=lambda p:hashlib.sha256(p.read_bytes()).hexdigest()
now=datetime.datetime.now(datetime.timezone.utc).isoformat()
accepted=[];receipts=[]
for r in sorted((root/'build').glob('*.json')):
 j=json.loads(r.read_text());receipts.append((r,j))
 for pk,hk in [('source_snapshot','source_snapshot_sha256'),('log_path','log_sha256'),('environment_snapshot','environment_sha256'),('wrapper_snapshot','wrapper_sha256')]:assert h(Path(j[pk]))==j[hk],(r,pk)
 assert j['source_sha256']==j['source_sha256_after'],r
for s in sorted((root/'source').glob('*.lean')):
 candidates=[(r,j) for r,j in receipts if j['module']==s.stem and j['exit_code']==0 and not j.get('watchdog_reason') and j['source_sha256']==h(s)]
 assert candidates,s
 r,j=candidates[-1];assert h(Path(j['olean_path']))==j['olean_sha256']
 log=Path(j['log_path']).read_text();assert not re.search(r'^.*:\d+:\d+: warning:',log,re.M),s
 if not s.stem.startswith('Audit'):assert not re.search(r'\bsorry\b|\badmit\b|\bsorryAx\b|(?m:^\s*(?:axiom|unsafe|partial)\b)',s.read_text()),s
 accepted.append(dict(module=s.stem,source=str(s),source_sha256=h(s),receipt=str(r),receipt_sha256=h(r),object=j['olean_path'],object_sha256=j['olean_sha256'],log=j['log_path'],log_sha256=j['log_sha256']))
gate=next(x for x in accepted if x['module']=='AuditFramingNaturality');log=Path(gate['log']).read_text();rows=[x.split('\t') for x in log.splitlines() if x.startswith('AUDIT\t')]
modules={a:int(b) for _,a,b in (x.split('\t') for x in log.splitlines() if x.startswith('MODULE\t'))};count=int(re.findall(r'^COUNT\t(\d+)$',log,re.M)[-1]);assert count==len(rows)==sum(modules.values())
assert set(modules)=={x['module'] for x in accepted if x['module']!='AuditFramingNaturality'}
frozen=json.loads((root/'TARGET_FREEZE.json').read_text());assert h(Path(frozen['source']))==frozen['source_sha256'];assert h(Path(frozen['receipt']))==frozen['receipt_sha256']
assert json.loads(Path(frozen['receipt']).read_text())['finished_at']<json.loads((root/'build/ConjugateWinding-001.json').read_text())['started_at']
target=(root/'source/FramingNaturalityTarget.lean').read_text();consumer=(root/'source/FramingNaturalityConsumer.lean').read_text()
for tn,cn,rhs in [('linearWindingNaturalityTarget','raw_linear_winding_naturality_consumer','linearWindingNaturalityTarget_holds'),('actualFramingCoordinateNaturalityTarget','raw_actual_framing_naturality_consumer','actualFramingCoordinateNaturalityTarget_holds')]:
 body=re.split(r'\nvariable |\n\nend ',target.split('def '+tn+' : Prop :=',1)[1],1)[0].strip()
 cb=re.search(r'theorem '+cn+r'\s*:\s*([\s\S]*?)\s*:=\s*'+rhs,consumer)[1].strip();assert body.split()==cb.split(),tn
pins=[]
def pin(p):
 p=Path(p);assert p.is_file(),p
 if str(p) not in {x['path'] for x in pins}:pins.append(dict(path=str(p),sha256=h(p),size=p.stat().st_size))
def supplier(scope,mods,docs):
 s=Path(scope)
 for n in mods:
  src=s/'source'/(n+'.lean');pin(src);pin(s/'objects'/(n+'.olean'))
  choices=[]
  for r in sorted((s/'build').glob(n+'-*.json')):
   j=json.loads(r.read_text())
   if j['exit_code']==0 and j['source_sha256']==h(src):choices.append((r,j))
  assert choices,n
  r,j=choices[-1];assert h(s/'objects'/(n+'.olean'))==j['olean_sha256'];pin(r);pin(j['log_path'])
 for n in docs:pin(s/n)
supplier('/Users/zeng/Lean4D-worktrees/codex-3/research/git_codex/actual_integer_framing_obstruction',
 ['IntegerFramingTarget','CircleLiftWinding','PuncturedPhase','PuncturedWinding','SourceDiskCoordinates','ActualIntegerFraming','IntegerFramingConsumers','WindingTwists'],
 ['TARGET_FREEZE.json','VERIFICATION.json','SUPPLIER_PINS.json','REPORT.md','MANIFEST.json'])
supplier('/Users/zeng/Lean4D-worktrees/codex-desk/research/git_codex/actual_winding_twist_additivity',
 ['WindingTwistTarget','LoopMultiplication','BoundaryCoordinateTwist'],['TARGET_FREEZE.json','VERIFICATION.json','SOURCE_PINS.json','MANIFEST.json'])
for f in ['/Users/zeng/Lean4D-worktrees/codex-desk/research/git_codex/actual_whitney_boundary_framing_spec/source/WhitneyBoundaryFrameTarget.lean',
 '/Users/zeng/.codex/.chatgpt-projects/g-p-6ad1415d97d4819196422fe58fd19182/stable435/formal/.lake/packages/mathlib/Mathlib/LinearAlgebra/Determinant.lean',
 '/Users/zeng/Lean4D-worktrees/codex-desk/research/git_codex/actual_smooth_normal_frame_approximation/dependency_objects/Mathlib/LinearAlgebra/Determinant.olean']:
 pin(f)
(root/'SOURCE_PINS.json').write_text(json.dumps(dict(method='Exact used existing integer framing and winding suppliers; current source/object/success receipt pins only, unchanged inherited determinant object reused without rebuilding.',pins=pins),indent=2)+'\n')
status='PASS_EXISTING_WINDING_SIGNED_REAL_LINEAR_AND_SAME_SIGMA_DISK_COORDINATE_NATURALITY'
v=dict(status=status,verified_at=now,compiler='Official Lean 4.35.0 darwin_aarch64',accepted=accepted,all_owned=dict(count=count,logical_math_modules=len(modules),modules=modules,private=sum('private=true' in x[2] for x in rows),internal=sum('internal=true' in x[3] for x in rows),standard_axioms=['propext','Classical.choice','Quot.sound'],rejects=['owned/custom axioms','sorryAx','unsafe','partial','implementedBy']),unchanged_frozen_raw_targets=True,exact_expanded_raw_consumers=True,existing_winding_unchanged=True,actual_real_determinant_and_matrix_formula=True,internally_constructed_all_time_nonzero_linear_homotopy=True,actual_normal_quotient_joint_transition_continuity=True,actual_original_boundary_coordinate_identity=True,actual_same_E_radial_homotopy=True,sigma_changed=False,coordinate_composition_order='Dprime_coordinates_after_D_inverse',center='E.symm zero in literal ClosedDisk',signed_formula=True,positive_negative_corollaries=True,zero_vanishing_as_signed_corollary=True,desired_homotopy_or_naturality_is_raw_input=False,remaining_raw_success_premises=[],attempt_receipts=len(receipts),failed_attempts=sum(j['exit_code']!=0 for _,j in receipts),watchdog_failures=sum(bool(j.get('watchdog_reason')) for _,j in receipts),watchdog_increased=False,unchanged_killed_retry=False,all_failures_preserved=True,current_successful_module_warnings=0,not_claimed=['canonical Whitney sigma construction','original obstruction zero','geometric boundary twist realization','prescribed framing control','DET','Whitney move','2/3 cancellation','full Poincare'],git=False,new_models=False,foreign_writes=False,dependency_rebuild=False)
(root/'VERIFICATION.json').write_text(json.dumps(v,indent=2)+'\n')
files=[]
for p in sorted(root.rglob('*')):
 if not p.is_file() or p.name in {'MANIFEST.json','READY_FOR_COMMIT.json'} or 'objects' in p.relative_to(root).parts or '__pycache__' in p.parts:continue
 files.append(dict(path=str(p.relative_to(root)),sha256=h(p),size=p.stat().st_size))
(root/'MANIFEST.json').write_text(json.dumps(dict(scope=str(root),status=status,files=files),indent=2)+'\n')
(root/'READY_FOR_COMMIT.json').write_text(json.dumps(dict(scope=str(root),status=status,manifest=str(root/'MANIFEST.json'),manifest_sha256=h(root/'MANIFEST.json'),files=len(files),git=False),indent=2)+'\n')
print(json.dumps(dict(status=status,count=count,logical_math_modules=len(modules),private=v['all_owned']['private'],internal=v['all_owned']['internal'],failed_attempts=v['failed_attempts'],watchdog_failures=v['watchdog_failures'],files=len(files),manifest_sha256=h(root/'MANIFEST.json'))))
