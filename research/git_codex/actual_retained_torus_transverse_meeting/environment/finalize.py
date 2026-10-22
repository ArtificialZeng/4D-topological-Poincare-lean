#!/usr/bin/env python3
"""Exact owned source/receipt/object validation; no recompilation of suppliers."""
from pathlib import Path
import datetime,json,hashlib,re
r=Path(__file__).resolve().parent.parent
now=datetime.datetime.now(datetime.timezone.utc).isoformat()
hashof=lambda p:hashlib.sha256(p.read_bytes()).hexdigest()
write=lambda p,j:p.write_text(json.dumps(j,indent=2)+'\n')
config=json.loads((r/'environment/environment.json').read_text());paths=list(map(Path,config['LEAN_PATH'].split(':')))
resolve=lambda m:next(p/(m.replace('.','/')+'.olean') for p in paths if (p/(m.replace('.','/')+'.olean')).exists())
modules=['RetainedMeetingTarget','RetainedTorusParameter','RetainedCylinderRange','RetainedMeetingCore','RetainedMeetingConsumer','RetainedMeetingAudit']
owned=[];warnings=0
for m in modules:
 source=r/'source'/(m+'.lean');obj=r/'objects'/(m+'.olean')
 accepted=[]
 for p in sorted((r/'build').glob(m+'-*.json')):
  j=json.loads(p.read_text())
  if j['exit_code']==0 and j['source_sha256']==hashof(source):accepted.append((p,j))
 assert accepted,m
 receipt,j=accepted[-1];log=Path(j['log_path'])
 assert j['source_sha256']==j['source_sha256_after']==hashof(source)
 assert j['environment_sha256']==j['environment_sha256_after']==hashof(Path(j['environment_snapshot']))
 assert j['olean_sha256']==hashof(obj) and resolve(m)==obj
 assert j['log_sha256']==hashof(log) and j['source_snapshot_sha256']==hashof(Path(j['source_snapshot']))
 assert j['watchdog_reason'] is None and not j['timed_out']
 nw=len(re.findall(r'^.*warning:',log.read_text(),re.M));warnings+=nw
 owned.append(dict(module=m,source=str(source),source_sha256=hashof(source),object=str(obj),object_sha256=hashof(obj),receipt=str(receipt),receipt_sha256=hashof(receipt),accepted_warnings=nw,first_resolution=True))
freeze=json.loads((r/'TARGET_FREEZE.json').read_text());assert freeze['sha256']==hashof(r/'source/RetainedMeetingTarget.lean')
s=(r/'source/RetainedMeetingTarget.lean').read_text();body=s.split('def originalRetainedTorusMeetingTarget : Prop :=',1)[1].split('\nend ',1)[0].strip();cs=(r/'source/RetainedMeetingConsumer.lean').read_text().split('theorem original_retained_torus_meeting_literal_raw_consumer :\n',1)[1].split(' := by',1)[0].strip();assert body==cs
log=(r/'build/RetainedMeetingAudit-001.log').read_text();assert 'ACTUAL_ORIGINAL_RETAINED_TORUS_TRANSVERSE_MEETING_ALL_OWNED_STD3_SAFETY_PASS' in log
entries=[l.split('\t') for l in log.splitlines() if l.startswith('OWNED\t')];counts={v[1]:int(v[2]) for v in (l.split('\t') for l in log.splitlines() if l.startswith('MODULE\t'))};assert sum(counts.values())==len(entries)
suppliers=[]
for scope,m,receiptname,commit in [
 (r.parent/'actual_rounded_retained_torus_patch','RetainedMain','RetainedMain-001.json','b9913d11e9b5445e5d5ae9c241e267befb5681f2'),
 (r.parent/'actual_rounded_retained_torus_patch','RetainedPhase','RetainedPhase-002.json','b9913d11e9b5445e5d5ae9c241e267befb5681f2'),
 (r.parent/'actual_incoming_rounded_compression_sphere','RoundedCompressionMain','RoundedCompressionMain-001.json','b3f30fd21f631a52dc4ba1bc7a60033318aab777'),
 (Path('/Users/zeng/Lean4D-worktrees/codex-2/research/git_codex/actual_retained_cylinder_geometry'),'NativeRetainedCylinderMain','NativeRetainedCylinderMain-001.json','6dfeefbf4f494e889eca8b64dde42e79a367a1f4')]:
 source=scope/'source'/(m+'.lean');obj=scope/'objects'/(m+'.olean');receipt=scope/'build'/receiptname;j=json.loads(receipt.read_text())
 assert j['exit_code']==0 and j['source_sha256']==hashof(source) and j['olean_sha256']==hashof(obj) and resolve(m)==obj
 suppliers.append(dict(module=m,commit=commit,source=str(source),source_sha256=hashof(source),object=str(obj),object_sha256=hashof(obj),receipt=str(receipt),receipt_sha256=hashof(receipt),first_resolution=True))
write(r/'SOURCE_PINS.json',dict(verified_at=now,owned=owned,direct_suppliers=suppliers,no_dependency_rebuild=True))
rs=[json.loads(p.read_text()) for p in (r/'build').glob('*.json')]
v=dict(status='PROVED_FULL_ORIGINAL_RETAINED_TORUS_TRANSVERSE_MEETING',verified_at=now,official_lean='4.35.0',raw_target='Poincare4D.ActualRetainedTorusMeeting.originalRetainedTorusMeetingTarget',producer='Poincare4D.ActualRetainedTorusMeeting.originalRetainedTorusMeetingTarget_holds',raw_consumer='Poincare4D.ActualRetainedTorusMeeting.original_retained_torus_meeting_literal_raw_consumer',target_source_sha256=freeze['sha256'],target_unchanged_after_freeze=True,literal_raw_body_byte_equal=True,all_owned=len(entries),math_modules=sum(v>0 for v in counts.values()),module_counts=counts,private=sum(e[3]=='true' for e in entries),generated=sum(e[4]=='true' for e in entries),accepted_warnings=warnings,compiler_attempts=len(rs),successes=sum(j['exit_code']==0 for j in rs),failed_attempts_preserved=sum(j['exit_code']!=0 for j in rs),watchdog_kills=sum(j['watchdog_reason'] is not None for j in rs),gate_receipt='build/RetainedMeetingAudit-001.json',gate_receipt_sha256=hashof(r/'build/RetainedMeetingAudit-001.json'),axiom_allowlist=['propext','Classical.choice','Quot.sound'],all_owned_safe_nonpartial_no_implementedBy_no_axiom=True,watchdog=config['watchdog'],no_dependency_rebuild=True,no_model_launch=True,not_claimed=['cap avoidance','unique ambient hit over full sphere','sphere self-transversality','orientation sign +1','geometric dual','Lemma4.2 whole double-point sign or Whitney-loop ledger','DET','Casson standardness','final Poincare'])
write(r/'VERIFICATION.json',v)
write(r/'HANDOFF.json',dict(status=v['status'],import_module='RetainedMeetingCore',namespace='Poincare4D.ActualRetainedTorusMeeting',producer='originalRetainedTorusMeetingTarget_holds',objects=str(r/'objects'),gate=v['gate_receipt'],all_owned=v['all_owned'],real_intermediate='cylinder_derivative_range: actual original sigma tangent plane equals actual original marked torus tangent plane through actual P and R derivatives',remaining='The cap/surface incidences, their signs, and original Whitney-loop/double-point ledger remain separate. No global unique hit or geometric dual follows.'))
print(json.dumps({k:v[k] for k in ['all_owned','math_modules','private','generated','accepted_warnings','compiler_attempts','failed_attempts_preserved','watchdog_kills']},indent=2))
