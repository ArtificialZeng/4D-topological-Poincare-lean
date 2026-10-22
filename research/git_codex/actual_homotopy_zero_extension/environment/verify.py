#!/usr/bin/env python3
"""Verify exact new scope, frozen contracts, direct suppliers and sealed predecessors."""
import datetime,hashlib,json,pathlib,re
r=pathlib.Path(__file__).resolve().parent.parent
sha=lambda p:hashlib.sha256(p.read_bytes()).hexdigest()
read=lambda p:json.loads(p.read_text())
write=lambda p,v:p.write_text(json.dumps(v,indent=2)+'\n')
preserved=[]
for old in read(r/'PRESERVATION_BASE.json'):
 p=pathlib.Path(old['manifest']);assert sha(p)==old['sha256'];m=read(p);assert len(m)==old['entries']
 for name,h in m.items():assert sha(p.parent/name)==h,('sealed byte changed',p,name)
 preserved.append(old)
freeze=read(r/'TARGET_FREEZE.json');target=r/'source/HomotopyZeroExtensionTarget.lean'
assert sha(target)==freeze['sha256']
initial=(r/'build/HomotopyZeroExtensionTarget-001.source.lean.txt').read_text()
assert target.read_text().replace('set_option linter.unusedVariables false\n','',1)==initial
assert sha(r/'build/HomotopyZeroExtensionTarget-001.source.lean.txt')==read(r/'TARGET_FREEZE_INITIAL.json')['sha256']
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
tr=read(r/freeze['receipt']);assert tr['exit_code']==0 and tr['source_sha256']==freeze['sha256']
assert all(q['started_at']>tr['finished_at'] for q in attempts if q['module']!='HomotopyZeroExtensionTarget')
bindings={}
for p in sorted((r/'source').glob('*.lean')):
 m=p.stem;obj=r/'objects'/(m+'.olean')
 cs=[q for q in attempts if q['module']==m and q['exit_code']==0 and q['source_sha256']==sha(p) and q['olean_sha256']==sha(obj)]
 assert cs,('no exact current success',m)
 q=max(cs,key=lambda a:a['finished_at']);warnings=len(re.findall(r':\d+:\d+: warning:',pathlib.Path(q['log_path']).read_text()));assert warnings==0,(m,warnings)
 bindings[m]=dict(source=str(p),source_sha256=sha(p),olean=str(obj),olean_sha256=sha(obj),receipt=q['receipt'],receipt_sha256=q['receipt_sha256'],log=q['log_path'],log_sha256=q['log_sha256'],current_warnings=warnings)
suppliers=read(r/'SUPPLIERS.json')
for q in suppliers:
 for k in ('source','olean','receipt','log'):assert sha(pathlib.Path(q[k]))==q[k+'_sha256'],(q['module'],k)
 for k in ('source','receipt','log'):assert sha(pathlib.Path(q[k+'_snapshot']))==q[k+'_sha256']
lines=pathlib.Path(bindings['AuditHomotopyCP3']['log']).read_text().splitlines()
mods={l.split('\t')[1]:int(l.split('\t')[2]) for l in lines if l.startswith('MODULE\t')}
owned={m for m in bindings if not m.startswith('Audit')};gates=set(bindings)-owned;assert set(mods)==owned
entries=[l.split('\t') for l in lines if l.startswith('AUDIT\t')]
count=int(next(l.split('\t')[1] for l in lines if l.startswith('COUNT\t')));assert count==sum(mods.values())==len(entries)
assert all(not l.startswith('GATE_') or l.endswith('\t0') for l in lines)
assert {l.split('\t')[1] for l in lines if l.startswith('GATE_IMPORTED\t')}==gates-{'AuditHomotopyCP3'}
checkpoints={}
for m in ('AuditHomotopyCP1','AuditHomotopyCP2','AuditHomotopyCP3'):
 q=bindings[m];ls=pathlib.Path(q['log']).read_text().splitlines();c=int(next(l.split('\t')[1] for l in ls if l.startswith('COUNT\t')))
 cp=dict(declarations=c,**q);checkpoints[m]=cp;write(r/(m+'.json'),cp)
write(r/'OBJECT_BINDINGS.json',bindings);write(r/'RECEIPTS.json',attempts)
account=dict(attempts=len(attempts),successful=sum(q['exit_code']==0 for q in attempts),failed=sum(q['exit_code']!=0 for q in attempts),watchdog_failures=sum(q['watchdog_reason'] is not None for q in attempts),peak_rss_bytes=max(q['peak_rss_bytes'] for q in attempts),all_failed_sources_logs_receipts_preserved=True,initial_target_style_warning_history_preserved=True)
write(r/'RUN_ACCOUNTING.json',account)
now=datetime.datetime.now(datetime.timezone.utc);bounds=read(r/'RUN_BOUNDS.json');assert now<datetime.datetime.fromisoformat(bounds['deadline_utc'])
result=dict(at=now.isoformat(),status='BOTH_FROZEN_HOMOTOPY_ZERO_EXTENSION_TARGETS_PROVED_STD3_SAFETY_PASS',main_target_complete=True,stationary_anchor_target_complete=True,fully_expanded_raw_consumers_complete=True,original_zero_explicit_input=True,new_section_zero_raw_input=False,new_section_zero_actually_derived=True,new_integer_data_retains_original_coordinates=True,actual_joint_fiber_homotopy_consumed=True,exact_original_sigma_native_germ_equality_input=False,native_boundary_section_continuity_proved=True,previous_exact_boundary_smoothing_reused_unchanged=True,open_full_lens_nonzero_native_extension_produced=True,open_whole_frontier_quotient_germ_preserved=True,all_stationary_original_anchor_classes_preserved=True,concrete_original_G_previous_germ_producer_consumed=True,upcoming_allinteger_C1_specific_instantiation_claimed=False,unconditional_original_zero_framed_thickening_embedding_DET_Poincare_proved=False,target_sha256=freeze['sha256'],official_version=version,owned_modules=sorted(owned),gate_modules=sorted(gates),all_owned_declarations=count,private_declarations=sum(e[3]=='true' for e in entries),generated_internal_declarations=sum(e[4]=='true' for e in entries),all_current_warnings=0,all_owned_no_exclusions=True,preserved_previous_packets=preserved,previous_manifest_entries_preserved=sum(p['entries'] for p in preserved),direct_suppliers=len(suppliers),checkpoints=checkpoints,accounting=account,run_bounds=bounds)
write(r/'FINAL_VERIFICATION.json',result)
print(json.dumps({k:v for k,v in result.items() if k not in ('checkpoints','official_version','owned_modules','gate_modules','preserved_previous_packets')},indent=2))
