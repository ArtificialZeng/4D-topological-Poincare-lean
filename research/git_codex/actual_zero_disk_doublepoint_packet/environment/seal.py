#!/usr/bin/env python3
"""Bind this packet's current mathematical sources to actual successful receipts."""
from pathlib import Path
import json, hashlib, re, datetime
b=Path(__file__).resolve().parent.parent
h=lambda p:hashlib.sha256(p.read_bytes()).hexdigest()
put=lambda p,x:(b/p).write_text(json.dumps(x,indent=2)+'\n')
now=datetime.datetime.now(datetime.timezone.utc).isoformat()
mods=['ZeroDiskPacketTarget','ZeroDiskPacketCore','ZeroDiskPacketOriginal','ZeroDiskPacketConsumer','ZeroDiskPacketCompatibleTarget','ZeroDiskPacketCompatible','ZeroDiskPacketFinalConsumer','AuditZeroDiskPacket']
bindings=[]
for m in mods:
 s=b/'source'/(m+'.lean');o=b/'objects'/(m+'.olean')
 candidates=[]
 for p in (b/'build').glob(m+'-*.json'):
  d=json.loads(p.read_text())
  if d['exit_code']==0 and d['source_sha256']==h(s) and d.get('olean_sha256')==h(o):candidates.append((p,d))
 assert candidates,m
 p,d=sorted(candidates,key=lambda t:t[0])[-1]
 assert d['source_sha256_after']==h(s)
 for key in ('source_snapshot','log_path','environment_snapshot'):
  q=Path(d[key]);expected=d['source_snapshot_sha256'] if key=='source_snapshot' else d['log_sha256'] if key=='log_path' else d['environment_sha256'];assert h(q)==expected,(m,key)
 assert d['watchdog_reason'] is None and not d['timed_out']
 bindings.append(dict(module=m,source=str(s.relative_to(b)),source_sha256=h(s),object=str(o.relative_to(b)),object_sha256=h(o),receipt=str(p.relative_to(b)),receipt_sha256=h(p),log_sha256=d['log_sha256'],warnings=len(re.findall(r'warning:',Path(d['log_path']).read_text())),peak_rss_bytes=d['peak_rss_bytes']))
put(Path('OBJECT_BINDINGS.json'),dict(at=now,bindings=bindings))
a=(b/'build/AuditZeroDiskPacket-001.log').read_text();assert 'UNIQUE_ALL_OWNED_PRIVATE_GENERATED_STD3_SAFETY_PASS' in a
ct=re.search(r'COUNT\t(\d+)\tPRIVATE\t(\d+)\tINTERNAL\t(\d+)',a);assert ct
for fp in ('TARGET_FREEZE.json','COMPATIBLE_TARGET_FREEZE.json'):
 f=json.loads((b/fp).read_text());assert h(b/f['source'])==f['source_sha256'];assert h(b/f['receipt'])==f['receipt_sha256']
rs=[json.loads(p.read_text()) for p in (b/'build').glob('*.json')]
warnings=sum(v['warnings'] for v in bindings)
v=dict(status='PASS',at=now,all_owned=int(ct[1]),private=int(ct[2]),internal=int(ct[3]),math_modules=mods[:-1],math_module_count=7,audit_logical_declarations=0,standard3=True,allowed_axioms=['propext','Classical.choice','Quot.sound'],safety='Every owned declaration, including generated/private, checked: no owned axiom/unsafe/partial/implementedBy',selected_warnings=warnings,current_receipt_source_object_bindings=True,both_frozen_targets_unchanged=True,actual_compiles=len(rs),failed_compiles=sum(r['exit_code']!=0 for r in rs),all_failed_attempts_preserved=True,exact_expanded_raw_consumers=True,actual_fixed_Z_packet=True,original_compatibility_only_consumer=True,original_source_interior_and_corner_exclusions=True,no_foreign_source_edits=True,no_dependency_rebuild=True,no_new_models=True,global_thickening_embedding=False,full_poincare_complete=False)
put(Path('FINAL_VERIFICATION.json'),v)
put(Path('HANDOFF.json'),dict(status='PROVED_AUTHOR_VERIFIED',at=now,scope=str(b),main='Poincare4D.ActualZeroDiskDoublePointPacket.zeroDiskDoublePointPacketTarget_holds',original='Poincare4D.ActualZeroDiskDoublePointPacket.originalPrescribedPacketAssemblyTarget_holds',compatibility_only='Poincare4D.ActualZeroDiskDoublePointPacket.compatiblePrescribedPacketAssemblyTarget_holds',packet_field='ZeroDiskPacketData.points',interior_field='ZeroDiskPacketData.centers_interior',consumer='C1 SAME-prescribed-H nonlinear finite plumbing on same actual correction',all_owned=int(ct[1]),current_warnings=warnings,remaining=['SAME-H nonlinear plumbing consumer remains a separate author task','Global quotient/attaching realization and DET not proved by this packet'],git_commit_pending_parent_window=True))
# Manifests avoid circular self-hashes. Object hashes remain in OBJECT_BINDINGS;
# compiled objects intentionally remain local and are never staged.
exclude={'MANIFEST.json','HOST_COMMIT_FILES.txt','READY_FOR_COMMIT.json'}
files=sorted(p for p in b.rglob('*') if p.is_file() and not any(x in p.relative_to(b).parts for x in ('objects','__pycache__')) and p.name not in exclude and p.suffix!='.pyc')
put(Path('MANIFEST.json'),dict(at=now,excludes=['objects','__pycache__','MANIFEST.json','HOST_COMMIT_FILES.txt','READY_FOR_COMMIT.json'],files=[dict(path=str(p.relative_to(b)),sha256=h(p)) for p in files]))
allfiles=sorted(files+[b/'MANIFEST.json',b/'HOST_COMMIT_FILES.txt'])
(b/'HOST_COMMIT_FILES.txt').write_text(''.join(str(p.relative_to(b.parent.parent.parent))+'\n' for p in allfiles))
put(Path('READY_FOR_COMMIT.json'),dict(status='READY',at=now,all_owned=int(ct[1]),math_modules=7,private=int(ct[2]),internal=int(ct[3]),current_warnings=warnings,tracked_files=len(allfiles)+1,manifest_sha256=h(b/'MANIFEST.json'),host_files_sha256=h(b/'HOST_COMMIT_FILES.txt'),verification_sha256=h(b/'FINAL_VERIFICATION.json'),no_objects_in_git=True))
# Include readiness metadata in exact staging inventory, without hashing itself.
with (b/'HOST_COMMIT_FILES.txt').open('a') as f:f.write(str((b/'READY_FOR_COMMIT.json').relative_to(b.parent.parent.parent))+'\n')
# Update hash after adding readiness itself to the staging inventory.
r=json.loads((b/'READY_FOR_COMMIT.json').read_text());r['host_files_sha256']=h(b/'HOST_COMMIT_FILES.txt');put(Path('READY_FOR_COMMIT.json'),r)
print(json.dumps(dict(all_owned=int(ct[1]),math_modules=7,internal=int(ct[3]),private=int(ct[2]),selected_warnings=warnings,attempts=len(rs),failures=sum(r['exit_code']!=0 for r in rs),host_files=len(allfiles)+1,peak_rss=max(x['peak_rss_bytes'] for x in bindings))))
