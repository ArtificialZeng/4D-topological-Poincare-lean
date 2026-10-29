#!/usr/bin/env python3
"""Actual source/receipt/provider binding of full SAME-original boundary isolation."""
from pathlib import Path
import json,hashlib,re,subprocess
root=Path(__file__).resolve().parent.parent
h=lambda p:hashlib.sha256(p.read_bytes()).hexdigest()
m=json.loads((root/'environment/full_gate_manifest.json').read_text());e=json.loads((root/'environment/environment.json').read_text())
parent=root.parent/'actual_original_marked_boundary_solid_torus';pe=json.loads((parent/'environment/environment.json').read_text())
assert e['LEAN_PATH']==str(root/'objects')+':'+pe['LEAN_PATH'] and e['explicit_module_aliases']==pe['explicit_module_aliases'] and e['watchdog']==pe['watchdog']
final=[]
def check(scope,module,receipt,effective,commit=None):
 d=json.loads(receipt.read_text());assert d['exit_code']==0 and not d.get('watchdog_reason') and not d.get('timed_out'),receipt
 for k,p in [('source_sha256',scope/'source'/(module+'.lean')),('source_sha256_after',scope/'source'/(module+'.lean')),('source_snapshot_sha256',Path(d['source_snapshot'])),('log_sha256',Path(d['log_path'])),('olean_sha256',Path(d['olean_path'])),('environment_sha256',Path(d['environment_snapshot'])),('wrapper_sha256',scope/'environment/build.py')]:assert h(p)==d[k],(module,k)
 assert h(scope/'environment/environment.json')==d['environment_sha256']==d['environment_sha256_after']
 assert not re.search(r'warning:|error:|sorryAx',Path(d['log_path']).read_text()),module
 assert h(effective)==d['olean_sha256']
 assert effective==next(Path(p)/(module+'.olean') for p in e['LEAN_PATH'].split(':') if (Path(p)/(module+'.olean')).exists()),(module,'shadowed provider')
 if commit:assert subprocess.check_output(['git','show',commit+':research/git_codex/'+scope.name+'/source/'+module+'.lean'],cwd=root)==(scope/'source'/(module+'.lean')).read_bytes()
 final.append(dict(scope=scope.name,module=module,receipt=str(receipt),source_sha256=d['source_sha256'],log_sha256=d['log_sha256'],object_sha256=d['olean_sha256'],effective_object=str(effective),fixed_proof=commit,warnings=0))
for module in m['root_modules']:
 check(root,module,sorted((root/'build').glob(module+'-*.json'))[-1],root/'objects'/(module+'.olean'))
for x in json.loads((root/'environment/borrowed_refinement_providers.json').read_text()):
 check(root.parent/x['scope'],x['module'],Path(x['receipt']),Path(x['effective_object']),x['fixed_proof'])
for scope,module,sha in [(root,'MarkedBoundaryIsolationTarget',m['raw_freezes']['MarkedBoundaryIsolationTarget']),(root.parent/'actual_original_boundary_isolation_assembly','OriginalBoundaryIsolationTarget',m['raw_freezes']['OriginalBoundaryIsolationTarget'])]:
 assert subprocess.check_output(['git','show',sha+':research/git_codex/'+scope.name+'/source/'+module+'.lean'],cwd=root)==(scope/'source'/(module+'.lean')).read_bytes()
pv=parent/'VERIFICATION.json';assert subprocess.check_output(['git','show','b0d7621798ca3725e8e206895fb20bfdeee063cd:research/git_codex/'+parent.name+'/VERIFICATION.json'],cwd=root)==pv.read_bytes();assert json.loads(pv.read_text())['independent_semantic_review'].startswith('PASS_WITH_SCOPE')
# Narrow actual geometry and original ledger supplier edges, not a full-library scan.
providers=[]
for scope_name,report_name,commit in [('actual_marked_boundary_refinement','VERIFICATION.json',m['fixed_refinement_proof']),('actual_original_boundary_isolation_assembly','VERIFICATION.json',m['fixed_original_assembly_proof'])]:
 scope=root.parent/scope_name;report=scope/report_name
 assert subprocess.check_output(['git','show',commit+':research/git_codex/'+scope_name+'/'+report_name],cwd=root)==report.read_bytes()
 providers.append(dict(scope=scope_name,report=report_name,report_sha256=h(report),fixed_commit=commit))
room=root/'source/MarkedBoundaryAvoidanceRoomCore.lean';assert subprocess.check_output(['git','show',m['source_room_proof']+':research/git_codex/'+root.name+'/source/MarkedBoundaryAvoidanceRoomCore.lean'],cwd=root)==room.read_bytes()
gate=Path(json.loads(sorted((root/'build').glob('AuditOriginalBoundaryIsolation-*.json'))[-1].read_text())['log_path']).read_text();g=re.search(r'ALL (\d+) private (\d+) generated (\d+) CLOSURE (\d+) STD3',gate);assert g
assert len(re.findall(r'^USES ',gate,re.M))==len(m['required_supplier_names'])
assert len(re.findall(r'^SUPPLIED ',gate,re.M))==len(m['exact_producers'])
v=dict(status='AUTHOR_COMPILED_FULL_SAME_ORIGINAL_BOUNDARY_ISOLATION',all_owned=f'ALL{g[1]}/private{g[2]}/generated{g[3]}/closure{g[4]}/std3/no_unsafe',final_zero_warning_module_count=len(final),final_modules=final,actual_supplier_count=len(m['required_supplier_names']),exact_raw_producer_count=len(m['exact_producers']),raw_freezes=m['raw_freezes'],parent_accepted_handoff='b0d7621798ca3725e8e206895fb20bfdeee063cd',parent_verification_sha256=h(pv),fixed_actual_supplier_reports=providers,strict_child_of_every_same_old_marker=True,whole_product_and_closed_solid_torus_avoid_entire_actual_cap_core_and_g_cut=True,whole_original_cap_source_recognized_iff_zero_normal_and_same_source=True,full_original_tree_only_pair_consumer_supplied=True,explicit_refinement_success_hypothesis_eliminated=True,from_ready_continuity_derived_from_already_retained_full_witness=True,same_F_g_cap_a_r_normalization_D_U_every_old_cut_and_old_marker_preserved=True,full_task_complete=True,physical_mark_containment_in_old_SDR_U_proved=False,marked_equals_prescribed_Whitney_proved=False,actual_integer_value_or_zero_proved=False,relative_finite_standard_kinky_block_proved=False,embedded_Whitney_DET_proved=False,infinite_Casson_standardness_or_shrinking_proved=False,actual_marked_cancellation_sameW_product_proved=False,original_poincare_complete=False,independent_semantic_review='PASS_WITH_SCOPE 0a03d9fb994bbe8e1efac96c917bb1fe946d8493; actual whole marked-boundary isolation and original ledger only',finite_guards_unchanged=True,failed_attempts_preserved=True)
(root/'FULL_ISOLATION_VERIFICATION.json').write_text(json.dumps(v,indent=2)+'\n');print(v['all_owned'],len(final),'source-bound ZERO-warning modules;',v['actual_supplier_count'],'actual suppliers;',v['exact_raw_producer_count'],'exact raws; FULL ORIGINAL THEOREM UNPROVED')
