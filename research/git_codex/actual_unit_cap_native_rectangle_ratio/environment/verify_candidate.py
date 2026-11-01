#!/usr/bin/env python3
from pathlib import Path
import hashlib,json,datetime,subprocess
root=Path(__file__).resolve().parent.parent;repo=root.parents[2]
h=lambda p:hashlib.sha256(Path(p).read_bytes()).hexdigest()
envp=root/'environment/environment.json';env=json.loads(envp.read_text())
mods=['UnitRectangleRatioTarget', 'UnitRatioOldGeometry', 'UnitRatioNewReading', 'UnitRatioOldReading', 'UnitRatioOldBottom', 'UnitRatioSides', 'UnitRatioFrontier', 'UnitRectangleRatioCore', 'UnitRectangleRatioMain', 'UnitRectangleRatioConsumer'];rows=[]
for m in mods:
 src=root/'source'/(m+'.lean');obj=root/'objects'/(m+'.olean');found=[]
 for rp in (root/'build').glob(m+'-*.json'):
  d=json.loads(rp.read_text())
  if d['exit_code']==0 and d['source_sha256']==h(src)==d['source_sha256_after'] and d.get('olean_sha256')==h(obj):found.append((rp,d))
 assert found,m
 rp,d=max(found,key=lambda x:x[0].name)
 assert h(d['source_snapshot'])==d['source_snapshot_sha256']==h(src)
 assert h(d['log_path'])==d['log_sha256'] and 'warning:' not in Path(d['log_path']).read_text()
 assert h(envp)==d['environment_sha256']==d['environment_sha256_after']==h(d['environment_snapshot'])
 assert h(root/'environment/build.py')==d['wrapper_sha256'] and not d['watchdog_reason']
 first=next(Path(p)/(m+'.olean') for p in env['LEAN_PATH'].split(':') if (Path(p)/(m+'.olean')).exists())
 assert first==obj and h(first)==d['olean_sha256']
 rows.append(dict(module=m,source=str(src),source_sha256=h(src),receipt=str(rp),receipt_sha256=h(rp),source_snapshot=d['source_snapshot'],log=d['log_path'],log_sha256=h(d['log_path']),object=str(obj),object_sha256=h(obj),exit_code=0,warning_count=0))
freeze='e745ef2178c7747fd055f22215238a80c2a4372e';s=root/'source/UnitRectangleRatioTarget.lean'
assert subprocess.check_output(['git','show',freeze+':'+str(s.relative_to(repo))],cwd=repo)==s.read_bytes()
r=dict(status='AUTHOR_MAIN_COMPILED_STABLE_SOURCE_BOUND_CANDIDATE_FULL_GATE_PENDING',task='CX-UNIT-CAP-NATIVE-RECTANGLE-RATIO-20261101',checked_at=datetime.datetime.now(datetime.timezone.utc).isoformat(),raw_freeze_commit=freeze,raw_git_bytes_match=True,accepted=rows,public_supplier='Poincare4D.ActualUnitCapNativeRectangleRatio.actual_unit_rectangle_ratio',environment_sha256=h(envp),full_gate_pending=True,full_original_theorem_proved=False,same_old_M_Dold_and_chosen_L_Sec_Match_R=True,actual_old_denominator_nonzero_on_entire_rectangle=True,actual_new_transition_every_vector_and_joint_continuity=True,literal_frontier_ratio_three_sides_one_and_bottom_global_loop_quotient=True,integer_shift_zero_or_Whitney_identity_claimed=False)
(root/'CANDIDATE.json').write_text(json.dumps(r,indent=2)+'\n')
files=[]
for row in rows:
 for k in ['source','receipt','source_snapshot','log']:files.append(str(Path(row[k]).relative_to(repo)))
for f in (root/'environment').rglob('*'):
 if f.is_file() and '__pycache__' not in f.parts:files.append(str(f.relative_to(repo)))
files.append(str((root/'CANDIDATE.json').relative_to(repo)));files.append(str((root/'CANDIDATE_COMMIT_FILES.json').relative_to(repo)))
(root/'CANDIDATE_COMMIT_FILES.json').write_text(json.dumps(dict(scope=str(root),status=r['status'],full_gate_pending=True,files=sorted(set(files)),force_add_logs=[p for p in sorted(set(files)) if p.endswith('.log')],exclude_objects=True,mathematical_sources_fixed=True),indent=2)+'\n')
print(json.dumps(dict(status=r['status'],zero_modules=len(rows),main=rows[-1],candidate_files=len(set(files))),indent=2))
