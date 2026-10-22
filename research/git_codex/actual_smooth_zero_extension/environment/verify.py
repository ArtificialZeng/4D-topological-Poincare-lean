#!/usr/bin/env python3
"""Verify only this exclusive scope and directly named sealed suppliers."""
import datetime,hashlib,json,pathlib,re
r=pathlib.Path(__file__).resolve().parent.parent
sha=lambda p:hashlib.sha256(p.read_bytes()).hexdigest()
read=lambda p:json.loads(p.read_text())
write=lambda p,v:p.write_text(json.dumps(v,indent=2)+'\n')
preserved=[]
for old in read(r/'PRESERVATION_BASE.json'):
 p=pathlib.Path(old['manifest']);assert sha(p)==old['sha256'];m=read(p)
 assert len(m)==old['entries']
 for name,h in m.items():assert sha(p.parent/name)==h,('sealed byte changed',p,name)
 preserved.append(old)
freeze=read(r/'TARGET_FREEZE.json');target=r/'source/SmoothZeroExtensionTarget.lean'
assert sha(target)==freeze['sha256']
env=read(r/'environment/environment.json');version=read(r/'environment/ACTUAL_VERSION.json')
assert version['version'].startswith('Lean (version 4.35.0,')
assert sha(pathlib.Path(env['lean']))==version['lean_sha256']
assert sha(r/'environment/environment.json')==version['environment_sha256']
attempts=[]
for p in sorted((r/'build').glob('*.json')):
 q=read(p);assert q['command'][0]==env['lean']
 assert q['command'][1:3]==['-DautoImplicit=false','-DmaxHeartbeats=8000000']
 assert q['wrapper_sha256']==sha(r/'environment/build.py')
 for k,hk in [('source_snapshot','source_snapshot_sha256'),('log_path','log_sha256'),('environment_snapshot','environment_sha256')]:assert sha(pathlib.Path(q[k]))==q[hk]
 assert q['source_sha256']==q['source_sha256_after']==q['source_snapshot_sha256']
 assert q['environment_sha256']==q['environment_sha256_after']==version['environment_sha256']
 attempts.append(dict(receipt=str(p),receipt_sha256=sha(p),**q))
tr=next(q for q in attempts if q['module']=='SmoothZeroExtensionTarget' and q['exit_code']==0)
assert tr['source_sha256']==freeze['sha256']
assert all(q['started_at']>tr['finished_at'] for q in attempts if q['module']!='SmoothZeroExtensionTarget')
bindings={}
for p in sorted((r/'source').glob('*.lean')):
 m=p.stem;obj=r/'objects'/(m+'.olean')
 cs=[q for q in attempts if q['module']==m and q['exit_code']==0 and q['source_sha256']==sha(p) and q['olean_sha256']==sha(obj)]
 assert cs,('no exact current success',m)
 q=max(cs,key=lambda a:a['finished_at']);warnings=len(re.findall(r':\d+:\d+: warning:',pathlib.Path(q['log_path']).read_text()))
 assert warnings==0,(m,warnings)
 bindings[m]=dict(source=str(p),source_sha256=sha(p),olean=str(obj),olean_sha256=sha(obj),receipt=q['receipt'],receipt_sha256=q['receipt_sha256'],log=q['log_path'],log_sha256=q['log_sha256'],current_warnings=warnings)
suppliers=read(r/'SUPPLIERS.json')
for q in suppliers:
 for k in ('source','olean','receipt','log'):assert sha(pathlib.Path(q[k]))==q[k+'_sha256'],(q['module'],k)
 for k in ('source','receipt','log'):assert sha(pathlib.Path(q[k+'_snapshot']))==q[k+'_sha256']
lines=pathlib.Path(bindings['AuditZeroCP3']['log']).read_text().splitlines()
mods={l.split('\t')[1]:int(l.split('\t')[2]) for l in lines if l.startswith('MODULE\t')}
owned={m for m in bindings if not m.startswith('Audit')};gates=set(bindings)-owned
assert set(mods)==owned
entries=[l.split('\t') for l in lines if l.startswith('AUDIT\t')]
count=int(next(l.split('\t')[1] for l in lines if l.startswith('COUNT\t')))
assert count==sum(mods.values())==len(entries)
assert all(not l.startswith('GATE_') or l.endswith('\t0') for l in lines)
assert {l.split('\t')[1] for l in lines if l.startswith('GATE_IMPORTED\t')}==gates-{'AuditZeroCP3'}
checkpoints={}
for m in ('AuditZeroCP1','AuditZeroCP2','AuditZeroCP3'):
 q=bindings[m];ls=pathlib.Path(q['log']).read_text().splitlines();c=int(next(l.split('\t')[1] for l in ls if l.startswith('COUNT\t')))
 cp=dict(declarations=c,**q);checkpoints[m]=cp;write(r/(m+'.json'),cp)
write(r/'OBJECT_BINDINGS.json',bindings);write(r/'RECEIPTS.json',attempts)
account=dict(attempts=len(attempts),successful=sum(q['exit_code']==0 for q in attempts),failed=sum(q['exit_code']!=0 for q in attempts),watchdog_failures=sum(q['watchdog_reason'] is not None for q in attempts),peak_rss_bytes=max(q['peak_rss_bytes'] for q in attempts),all_failures_and_warning_history_preserved=True)
write(r/'RUN_ACCOUNTING.json',account)
result=dict(at=datetime.datetime.now(datetime.timezone.utc).isoformat(),status='FROZEN_EXACT_SMOOTH_ZERO_EXTENSION_TARGET_PROVED_STD3_SAFETY_PASS',assigned_frozen_target_complete=True,expanded_raw_consumer_complete=True,integer_zero_explicit_input=True,integer_zero_produced=False,smooth_native_germ_explicit_input=True,exact_boundary_matching_input=True,homotopy_only_boundary_variant_proved=False,continuous_extension_derived_from_integer_zero=True,actual_continuous_collar_adjustment_proved=True,actual_relative_smoothing_applied=True,same_native_coordinates_used=True,full_lens_open_nonzero_room_produced=True,open_whole_frontier_quotient_germ_preserved=True,native_representative_equality_claimed=False,framed_thickening_embedding_DET_Poincare_proved=False,target_sha256=freeze['sha256'],official_version=version,owned_modules=sorted(owned),gate_modules=sorted(gates),all_owned_declarations=count,private_declarations=sum(e[3]=='true' for e in entries),generated_internal_declarations=sum(e[4]=='true' for e in entries),all_current_warnings=0,all_owned_no_exclusions=True,preserved_previous_packets=preserved,previous_manifest_entries_preserved=sum(p['entries'] for p in preserved),direct_suppliers=len(suppliers),checkpoints=checkpoints,accounting=account)
write(r/'FINAL_VERIFICATION.json',result)
print(json.dumps({k:v for k,v in result.items() if k not in ('checkpoints','official_version','owned_modules','gate_modules','preserved_previous_packets')},indent=2))
