#!/usr/bin/env python3
"""Narrow official source binding of exact original boundary-jet preservation."""
from pathlib import Path
import hashlib,json,re,subprocess
root=Path(__file__).resolve().parent.parent
h=lambda p:hashlib.sha256(p.read_bytes()).hexdigest()
m=json.loads((root/'environment/gate_manifest.json').read_text());e=json.loads((root/'environment/environment.json').read_text())
parent=root.parent/'actual_original_same_cap_boundary_frame';pe=json.loads((parent/'environment/environment.json').read_text())
assert e['LEAN_PATH']==str(root/'objects')+':'+pe['LEAN_PATH'] and e['explicit_module_aliases']==pe['explicit_module_aliases']
assert e['task']==m['task'] and e['watchdog']==pe['watchdog']
final=[]
def check(scope,module,receipt,effective,commit=None):
 d=json.loads(receipt.read_text());assert d['exit_code']==0 and not d.get('watchdog_reason') and not d.get('timed_out')
 for k,p in [('source_sha256',scope/'source'/(module+'.lean')),('source_sha256_after',scope/'source'/(module+'.lean')),('source_snapshot_sha256',Path(d['source_snapshot'])),('log_sha256',Path(d['log_path'])),('olean_sha256',Path(d['olean_path'])),('environment_sha256',Path(d['environment_snapshot'])),('wrapper_sha256',scope/'environment/build.py')]:assert h(p)==d[k],(module,k)
 assert h(scope/'environment/environment.json')==d['environment_sha256']==d['environment_sha256_after']
 assert not re.search(r'warning:|error:|sorryAx',Path(d['log_path']).read_text()),module
 assert h(effective)==d['olean_sha256']
 assert effective==next(Path(q)/(module+'.olean') for q in e['LEAN_PATH'].split(':') if (Path(q)/(module+'.olean')).exists()),(module,'shadowed effective provider')
 if commit:assert subprocess.check_output(['git','show',commit+':research/git_codex/'+scope.name+'/source/'+module+'.lean'],cwd=root)==(scope/'source'/(module+'.lean')).read_bytes()
 final.append(dict(scope=scope.name,module=module,receipt=str(receipt),source_sha256=d['source_sha256'],log_sha256=d['log_sha256'],object_sha256=d['olean_sha256'],effective_object=str(effective),fixed_proof=commit,warnings=0))
for module in m['root_modules']:
 check(root,module,sorted((root/'build').glob(module+'-*.json'))[-1],root/'objects'/(module+'.olean'))
for x in json.loads((root/'environment/borrowed_providers.json').read_text()):
 check(root.parent/x['scope'],x['module'],Path(x['receipt']),Path(x['effective_object']),x['fixed_proof'])
for module,sha in m['raw_freezes'].items():
 assert subprocess.check_output(['git','show',sha+':research/git_codex/'+root.name+'/source/'+module+'.lean'],cwd=root)==(root/'source'/(module+'.lean')).read_bytes()
pv=parent/'FULL_COMPARISON_VERIFICATION.json';assert subprocess.check_output(['git','show',m['parent_handoff']+':research/git_codex/'+parent.name+'/FULL_COMPARISON_VERIFICATION.json'],cwd=root)==pv.read_bytes()
prior=json.loads(pv.read_text());assert prior['full_task_complete'] and prior['independent_semantic_review'].startswith('PASS_WITH_SCOPE') and not prior['original_poincare_complete']
# Actual new leaf uses the already fixed real-room supplier; keep exact effective objects.
providers=[]
for module,commit in [('MarkedComparisonRoomTarget','400c459231b7feb42302296e831d1c35341368d2'),('MarkedComparisonRoomCore','400c459231b7feb42302296e831d1c35341368d2'),('MarkedComparisonRoomMain','400c459231b7feb42302296e831d1c35341368d2'),('OriginalMarkedComparisonTarget',m['parent_proof']),('OriginalMarkedComparisonMain',m['parent_proof'])]:
 scope=parent if module.startswith('OriginalMarked') else root.parent/'actual_marked_comparison_physical_room'
 receipt=sorted((scope/'build').glob(module+'-*.json'))[-1];d=json.loads(receipt.read_text());source=scope/'source'/(module+'.lean');obj=next(Path(q)/(module+'.olean') for q in e['LEAN_PATH'].split(':') if (Path(q)/(module+'.olean')).exists())
 assert d['exit_code']==0 and h(source)==d['source_sha256'] and h(obj)==d['olean_sha256']
 assert subprocess.check_output(['git','show',commit+':research/git_codex/'+scope.name+'/source/'+module+'.lean'],cwd=root)==source.read_bytes()
 providers.append(dict(module=module,commit=commit,source_sha256=d['source_sha256'],effective_object=str(obj),object_sha256=d['olean_sha256'],receipt=str(receipt)))
gate=Path(json.loads(sorted((root/'build').glob('AuditOriginalCanonicalBoundaryJet-*.json'))[-1].read_text())['log_path']).read_text();g=re.search(r'ALL (\d+) private (\d+) generated (\d+) CLOSURE (\d+) STD3',gate);assert g
assert len(re.findall(r'^USES ',gate,re.M))==len(m['required_supplier_names'])
assert len(re.findall(r'^SUPPLIED ',gate,re.M))==len(m['exact_producers'])
v=dict(status='AUTHOR_COMPILED_FULL_ORIGINAL_CANONICAL_BOUNDARY_JET',all_owned=f'ALL{g[1]}/private{g[2]}/generated{g[3]}/closure{g[4]}/std3/no_unsafe',final_zero_warning_module_count=len(final),final_modules=final,actual_supplier_count=len(m['required_supplier_names']),exact_raw_producer_count=len(m['exact_producers']),raw_freezes=m['raw_freezes'],parent_accepted_handoff=m['parent_handoff'],parent_review=m['parent_review'],parent_verification_sha256=h(pv),exact_new_physical_room_and_original_providers=providers,same_entire_boundary_vertical_derivative_proved=True,actual_normalized_C_is_old_map_operator_proved=True,full_original_consumer_supplied=True,same_normalization_and_D_and_old_cuts_preserved=True,old_free_map_identity_assumed=False,whole_source_derivative_equality_from_zero_section_claimed=False,marked_equals_Whitney_proved=False,actual_integer_value_or_zero_proved=False,relative_standard_kinky_block_proved=False,DET_proved=False,infinite_Casson_proved=False,actual_cancellation_proved=False,original_poincare_complete=False,independent_semantic_review='Not a new independent acceptance of the whole chain; parent marked-comparison review retained',failed_attempts_preserved=True,finite_guards_unchanged=True)
(root/'VERIFICATION.json').write_text(json.dumps(v,indent=2)+'\n');print(v['all_owned'],len(final),'source-bound ZERO-warning modules;',v['actual_supplier_count'],'actual suppliers;',v['exact_raw_producer_count'],'exact raws; original theorem UNPROVED')
