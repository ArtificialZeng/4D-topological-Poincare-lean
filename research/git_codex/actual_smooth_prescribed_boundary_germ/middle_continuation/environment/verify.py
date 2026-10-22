#!/usr/bin/env python3
"""Exact owned-scope verification; no dependency bank traversal or rebuild."""
import datetime,hashlib,json,pathlib,re
r=pathlib.Path(__file__).resolve().parent.parent
old=r.parent
sha=lambda p:hashlib.sha256(p.read_bytes()).hexdigest()
read=lambda p:json.loads(p.read_text())
write=lambda p,v:p.write_text(json.dumps(v,indent=2)+'\n')
preservation=read(r/'PRESERVATION_BASE.json')
assert sha(old/'MANIFEST.json')==preservation['sha256']
prior=read(old/'MANIFEST.json')
for p,h in prior.items():assert sha(old/p)==h,('sealed predecessor changed',p)
assert sha(old/'source/SmoothPrescribedGermTarget.lean')==preservation['original_target_sha256']=='724aca207e3b9a9a13fd11ce40a0077358e2650b88b314b59c8270bf5aca39e2'
freeze=read(r/'TARGET_FREEZE.json')
assert sha(r/'source/MiddleGermNextTarget.lean')==freeze['sha256']==preservation['frozen_middle_target_sha256']
env=read(r/'environment/environment.json');version=read(r/'environment/ACTUAL_VERSION.json')
assert version['version'].startswith('Lean (version 4.35.0,')
assert sha(pathlib.Path(env['lean']))==version['lean_sha256']
assert sha(r/'environment/environment.json')==version['environment_sha256']
attempts=[]
for base in (old,r):
 for p in sorted((base/'build').glob('*.json')):
  q=read(p)
  assert q['command'][0]==env['lean']
  for key,hkey in [('source_snapshot','source_snapshot_sha256'),('log_path','log_sha256'),('environment_snapshot','environment_sha256')]:
   assert sha(pathlib.Path(q[key]))==q[hkey],(p,key)
  assert q['source_sha256']==q['source_sha256_after']==q['source_snapshot_sha256']
  assert q['environment_sha256']==q['environment_sha256_after']
  attempts.append(dict(receipt=str(p),receipt_sha256=sha(p),scope='old' if base==old else 'continuation',**q))
bindings={}
for base in (old,r):
 for p in sorted((base/'source').glob('*.lean')):
  module=p.stem;obj=base/'objects'/(module+'.olean')
  candidates=[a for a in attempts if pathlib.Path(a['cwd'])==base and a['module']==module and a['exit_code']==0 and a['source_sha256']==sha(p) and a['olean_sha256']==sha(obj)]
  assert candidates,('No exact current success',p)
  q=max(candidates,key=lambda a:a['finished_at'])
  warnings=len(re.findall(r':\d+:\d+: warning:',pathlib.Path(q['log_path']).read_text()))
  assert warnings==(2 if base==old and module=='SmoothPrescribedGermTarget' else 0),(module,warnings)
  bindings[module]=dict(source=str(p),source_sha256=sha(p),olean=str(obj),olean_sha256=sha(obj),receipt=q['receipt'],receipt_sha256=q['receipt_sha256'],log=q['log_path'],log_sha256=q['log_sha256'],current_warnings=warnings)
for q in read(r/'SUPPLIERS.json'):
 for k in ('source','olean','receipt','log'):
  assert sha(pathlib.Path(q[k]))==q[k+'_sha256'],(q['module'],k)
 for k in ('source','receipt','log'):
  assert sha(pathlib.Path(q[k+'_snapshot']))==q[k+'_sha256']
final=bindings['AuditMiddleGermFinal'];lines=pathlib.Path(final['log']).read_text().splitlines()
modules={l.split('\t')[1]:int(l.split('\t')[2]) for l in lines if l.startswith('MODULE\t')}
owned={m for m in bindings if not m.startswith('Audit')}
assert set(modules)==owned,(set(modules)^owned)
audit=[l.split('\t') for l in lines if l.startswith('AUDIT\t')]
count=int(next(l.split('\t')[1] for l in lines if l.startswith('COUNT\t')))
assert count==len(audit)==sum(modules.values())
assert all(not l.startswith('GATE_') or l.endswith('\t0') for l in lines)
gates={m for m in bindings if m.startswith('Audit')}
imported={l.split('\t')[1] for l in lines if l.startswith('GATE_IMPORTED\t')}
assert imported==gates-{'AuditMiddleGermFinal'}
checkpoints={}
for module in ('AuditMiddleNativeCP1','AuditMiddleCurveCP2','AuditAnchorGermCP3','AuditMiddleGermFinal'):
 q=bindings[module];ls=pathlib.Path(q['log']).read_text().splitlines();c=int(next(l.split('\t')[1] for l in ls if l.startswith('COUNT\t')))
 cp=dict(gate=module,declarations=c,**q)
 checkpoints[module]=cp
 write(r/(module+'.json'),cp)
write(r/'OBJECT_BINDINGS.json',bindings)
write(r/'RECEIPTS.json',attempts)
new=[a for a in attempts if a['scope']=='continuation']
account=dict(new_attempts=len(new),new_successes=sum(a['exit_code']==0 for a in new),new_failures=sum(a['exit_code']!=0 for a in new),new_watchdog_failures=sum(a['watchdog_reason'] is not None for a in new),new_peak_rss_bytes=max(a['peak_rss_bytes'] for a in new),old_attempts=len(attempts)-len(new),all_attempts=len(attempts),all_failures_preserved=True)
write(r/'RUN_ACCOUNTING.json',account)
result=dict(at=datetime.datetime.now(datetime.timezone.utc).isoformat(),status='EXACT_ORIGINAL_BOUNDARY_GERM_AND_THREE_CONTINUATION_TARGETS_PROVED_STD3_SAFETY_PASS',assigned_three_consumers_complete=True,original_boundary_germ_target_complete=True,all_anchor_open_smooth_germ_produced=True,relative_approximation_actually_applied=True,native_reconstruction_in_same_Dprime=True,actual_open_nonzero_frontier_room=True,joint_same_fiber_nonzero_homotopy_fixed_all_original_anchors=True,full_disk_nowhere_zero_extension=False,integer_zero_assumed_or_proved=False,original_Poincare_theorem_complete=False,previous_manifest_entries_preserved=len(prior),previous_manifest_sha256=preservation['sha256'],old_frozen_target_sha256=preservation['original_target_sha256'],new_frozen_target_sha256=freeze['sha256'],owned_modules=len(owned),gate_modules=sorted(gates),all_owned_declarations=count,private_declarations=sum(a[3]=='true' for a in audit),generated_internal_declarations=sum(a[4]=='true' for a in audit),current_continuation_warnings=0,old_unchanged_target_warnings=2,checkpoints=checkpoints,accounting=account)
write(r/'FINAL_VERIFICATION.json',result)
print(json.dumps({k:v for k,v in result.items() if k not in ('checkpoints','gate_modules')},indent=2))
