#!/usr/bin/env python3
"""Actual source/receipt/provider binding of generic SAME-G full nonlinear overlap."""
from pathlib import Path
import json,hashlib,re,subprocess
root=Path(__file__).resolve().parent.parent
h=lambda p:hashlib.sha256(p.read_bytes()).hexdigest()
m=json.loads((root/'environment/generic_gate_manifest.json').read_text());e=json.loads((root/'environment/environment.json').read_text())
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
for module in m['owned_modules']:
 check(root,module,sorted((root/'build').glob(module+'-*.json'))[-1],root/'objects'/(module+'.olean'))
raw=root/'source/SameGMarkedOverlapTarget.lean'
assert subprocess.check_output(['git','show',m['raw_freeze']+':research/git_codex/'+root.name+'/source/SameGMarkedOverlapTarget.lean'],cwd=root)==raw.read_bytes()
alias=json.loads((root/'environment/EXPLICIT_INJECTIVE_LOCAL_CHART_ALIAS.json').read_text())
assert h(root/'source/SameGInjectiveLocalChart.lean')==alias['source_sha256']==h(Path(alias['upstream_source']))
pv=parent/'FULL_PLACEMENT_VERIFICATION.json'
assert subprocess.check_output(['git','show','b7c0d976581c3ba4598b09065bedf223b93eb319:research/git_codex/'+parent.name+'/FULL_PLACEMENT_VERIFICATION.json'],cwd=root)==pv.read_bytes()
assert json.loads(pv.read_text())['independent_semantic_review'].startswith('PASS_WITH_SCOPE043') or json.loads(pv.read_text())['independent_semantic_review'].startswith('PASS_WITH_SCOPE 043')
gate=Path(json.loads(sorted((root/'build').glob('AuditSameGMarkedOverlap-*.json'))[-1].read_text())['log_path']).read_text()
g=re.search(r'ALL (\d+) private (\d+) generated (\d+) CLOSURE (\d+) STD3',gate);assert g
assert re.findall(r'^USES (.+)$',gate,re.M)==m['required_supplier_names']
assert 'SUPPLIED sameGMarkedOverlapTarget' in gate
v=dict(status='AUTHOR_COMPILED_GENERIC_SAME_G_FULL_NONLINEAR_OVERLAP',all_owned=f'ALL{g[1]}/private{g[2]}/generated{g[3]}/closure{g[4]}/std3/no_unsafe',final_zero_warning_module_count=len(final),final_modules=final,actual_supplier_count=len(m['required_supplier_names']),exact_raw_producer_count=1,raw_freeze=m['raw_freeze'],parent_accepted_handoff='b7c0d976581c3ba4598b09065bedf223b93eb319',parent_verification_sha256=h(pv),explicit_upstream_alias=alias,same_supplied_G_H_frame=True,whole_marked_product_in_true_tube_image=True,entire_source_annulus_in_same_tube_base=True,actual_full_smooth_inverse_coordinates=True,pointwise_whole_product_physical_identity=True,entire_source_annulus_zero_identity=True,same_S_R_U_obstacle_clearance_and_whole_cap_recognition_retained=True,fibre_preserving_away_from_zero_claimed=False,actual_original_normalized_consumer_supplied=False,actual_cut_frontier_equals_marked_claimed=False,prescribed_Whitney_or_actual_integer_zero_claimed=False,relative_standard_block_or_DET_or_Casson_or_cancellation_claimed=False,original_poincare_complete=False,independent_semantic_review='PENDING actual original assembly milestone',finite_guards_unchanged=True,failed_attempts_preserved=True)
(root/'GENERIC_OVERLAP_VERIFICATION.json').write_text(json.dumps(v,indent=2)+'\n')
print(v['all_owned'],len(final),'bound ZERO-warning modules;',v['actual_supplier_count'],'actual suppliers; GENERIC ONLY; ORIGINAL THEOREM UNPROVED')
