#!/usr/bin/env python3
"""Actual source/receipt/provider binding of full SAME-original normalized G nonlinear overlap."""
from pathlib import Path
import json,hashlib,re,subprocess
root=Path(__file__).resolve().parent.parent
h=lambda p:hashlib.sha256(p.read_bytes()).hexdigest()
m=json.loads((root/'environment/full_gate_manifest.json').read_text());e=json.loads((root/'environment/environment.json').read_text())
parent=root.parent/'actual_original_marked_boundary_placement';pe=json.loads((parent/'environment/environment.json').read_text())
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
for x in json.loads((root/'environment/borrowed_original_nonlinear_providers.json').read_text()):
 assert x['fixed_proof']==m['fixed_original_assembly_proof']
 check(root.parent/x['scope'],x['module'],Path(x['receipt']),Path(x['effective_object']),x['fixed_proof'])
for scope,module,sha in [(root,'SameGMarkedOverlapTarget',m['raw_freezes']['SameGMarkedOverlapTarget']),(root.parent/'actual_original_boundary_nonlinear_assembly','OriginalBoundaryNonlinearTarget',m['raw_freezes']['OriginalBoundaryNonlinearTarget'])]:
 assert subprocess.check_output(['git','show',sha+':research/git_codex/'+scope.name+'/source/'+module+'.lean'],cwd=root)==(scope/'source'/(module+'.lean')).read_bytes()
alias=json.loads((root/'environment/EXPLICIT_INJECTIVE_LOCAL_CHART_ALIAS.json').read_text())
assert h(root/'source/SameGInjectiveLocalChart.lean')==alias['source_sha256']==h(Path(alias['upstream_source']))
pv=parent/'FULL_PLACEMENT_VERIFICATION.json'
assert subprocess.check_output(['git','show',m['parent_handoff']+':research/git_codex/'+parent.name+'/FULL_PLACEMENT_VERIFICATION.json'],cwd=root)==pv.read_bytes()
assert json.loads(pv.read_text())['independent_semantic_review'].startswith('PASS_WITH_SCOPE')
helper=root.parent/'actual_original_boundary_nonlinear_assembly';report=helper/'VERIFICATION.json'
assert subprocess.check_output(['git','show',m['fixed_original_assembly_proof']+':research/git_codex/'+helper.name+'/VERIFICATION.json'],cwd=root)==report.read_bytes()
gv=root/'GENERIC_OVERLAP_VERIFICATION.json'
assert subprocess.check_output(['git','show',m['generic_proof']+':research/git_codex/'+root.name+'/GENERIC_OVERLAP_VERIFICATION.json'],cwd=root)==gv.read_bytes()
gate=Path(json.loads(sorted((root/'build').glob('AuditOriginalBoundaryNonlinear-*.json'))[-1].read_text())['log_path']).read_text()
g=re.search(r'ALL (\d+) private (\d+) generated (\d+) CLOSURE (\d+) STD3',gate);assert g
assert re.findall(r'^USES (.+)$',gate,re.M)==m['required_supplier_names']
assert re.findall(r'^SUPPLIED (\S+) (\S+)$',gate,re.M)==[tuple(x) for x in m['exact_producers']]
v=dict(status='AUTHOR_COMPILED_FULL_SAME_ORIGINAL_NORMALIZED_G_NONLINEAR_OVERLAP',all_owned=f'ALL{g[1]}/private{g[2]}/generated{g[3]}/closure{g[4]}/std3/no_unsafe',final_zero_warning_module_count=len(final),final_modules=final,actual_supplier_count=len(m['required_supplier_names']),exact_raw_producer_count=len(m['exact_producers']),raw_freezes=m['raw_freezes'],parent_accepted_handoff=m['parent_handoff'],parent_verification_sha256=h(pv),fixed_original_assembly_proof=m['fixed_original_assembly_proof'],fixed_original_assembly_verification_sha256=h(report),fixed_generic_verification_sha256=h(gv),explicit_upstream_alias=alias,same_selected_normalized_G_H_frame_epsilon_N_Z_and_every_cut=True,actual_free_map_identity_internally_derived_from_both_endpoint_equations=True,strict_child_of_every_same_S_and_R=True,whole_marked_product_in_true_tube_image_and_same_U=True,entire_annulus_in_same_tube_base=True,actual_full_smooth_inverse_coordinates=True,pointwise_whole_product_physical_identity=True,entire_source_annulus_zero_identity=True,whole_original_cap_recognition_and_entire_obstacle_clearance_retained=True,full_original_tree_only_pair_consumer_supplied=True,explicit_overlap_success_hypothesis_eliminated=True,old_placement_and_every_other_ready_field_preserved=True,full_task_complete=True,fibre_preserving_away_from_zero_claimed=False,actual_cut_frontier_equals_marked_claimed=False,marked_equals_prescribed_Whitney_proved=False,actual_integer_value_or_zero_proved=False,relative_finite_standard_kinky_block_proved=False,embedded_Whitney_DET_proved=False,infinite_Casson_standardness_or_shrinking_proved=False,actual_marked_cancellation_sameW_product_proved=False,original_poincare_complete=False,independent_semantic_review='PASS_WITH_SCOPE 58d32b50fb7d2318fb2585de7475a2078a770817; actual normalized SAME-G nonlinear overlap and full original ledger only',finite_guards_unchanged=True,failed_attempts_preserved=True)
(root/'FULL_OVERLAP_VERIFICATION.json').write_text(json.dumps(v,indent=2)+'\n')
print(v['all_owned'],len(final),'bound ZERO-warning modules;',v['actual_supplier_count'],'actual suppliers;',v['exact_raw_producer_count'],'exact raws; FULL ORIGINAL THEOREM UNPROVED')
