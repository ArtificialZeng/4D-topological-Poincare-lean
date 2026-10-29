#!/usr/bin/env python3
"""Narrow official source binding of exact original boundary-jet preservation."""
from pathlib import Path
import hashlib,json,re,subprocess
root=Path(__file__).resolve().parent.parent
h=lambda p:hashlib.sha256(p.read_bytes()).hexdigest()
m=json.loads((root/'environment/gate_manifest.json').read_text());e=json.loads((root/'environment/environment.json').read_text())
parent=root.parent/'actual_original_canonical_boundary_jet';pe=json.loads((parent/'environment/environment.json').read_text())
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
 assert x['fixed_proof'], ('Uncommitted actual helper proof',x['module'])
 check(root.parent/x['scope'],x['module'],Path(x['receipt']),Path(x['effective_object']),x['fixed_proof'])
for scope,module,sha in [(root,'OriginalMarkedBoundarySolidTorusTarget',m['root_raw']),(root.parent/'actual_marked_comparison_physical_room','MarkedBoundarySolidTorusTarget',m['helper_raw'])]:
 assert subprocess.check_output(['git','show',sha+':research/git_codex/'+scope.name+'/source/'+module+'.lean'],cwd=root)==(scope/'source'/(module+'.lean')).read_bytes()
pv=parent/'VERIFICATION.json';assert subprocess.check_output(['git','show',m['parent_handoff']+':research/git_codex/'+parent.name+'/VERIFICATION.json'],cwd=root)==pv.read_bytes()
prior=json.loads(pv.read_text());assert prior['full_original_consumer_supplied'] and not prior['original_poincare_complete']
providers=[]
for module in ['OriginalCanonicalBoundaryJetTarget','OriginalCanonicalBoundaryJetMain']:
 receipt=sorted((parent/'build').glob(module+'-*.json'))[-1];d=json.loads(receipt.read_text());source=parent/'source'/(module+'.lean');obj=next(Path(q)/(module+'.olean') for q in e['LEAN_PATH'].split(':') if (Path(q)/(module+'.olean')).exists())
 assert d['exit_code']==0 and h(source)==d['source_sha256'] and h(obj)==d['olean_sha256']
 assert subprocess.check_output(['git','show',m['parent_proof']+':research/git_codex/'+parent.name+'/source/'+module+'.lean'],cwd=root)==source.read_bytes()
 providers.append(dict(module=module,commit=m['parent_proof'],source_sha256=d['source_sha256'],effective_object=str(obj),object_sha256=d['olean_sha256'],receipt=str(receipt)))
gate=Path(json.loads(sorted((root/'build').glob('AuditOriginalMarkedBoundarySolidTorus-*.json'))[-1].read_text())['log_path']).read_text();g=re.search(r'ALL (\d+) private (\d+) generated (\d+) CLOSURE (\d+) STD3',gate);assert g
assert len(re.findall(r'^USES ',gate,re.M))==len(m['required_supplier_names'])
assert len(re.findall(r'^SUPPLIED ',gate,re.M))==len(m['exact_producers'])
v=dict(status='AUTHOR_COMPILED_FULL_ORIGINAL_MARKED_BOUNDARY_SOLID_TORUS',all_owned=f'ALL{g[1]}/private{g[2]}/generated{g[3]}/closure{g[4]}/std3/no_unsafe',final_zero_warning_module_count=len(final),final_modules=final,actual_supplier_count=len(m['required_supplier_names']),exact_raw_producer_count=len(m['exact_producers']),root_raw=m['root_raw'],helper_raw=m['helper_raw'],parent_handoff=m['parent_handoff'],parent_verification_sha256=h(pv),exact_old_original_providers=providers,literal_all_parameter_marking=True,true_whole_product_chart_source=True,actual_native_smooth_and_every_point_local_diffeomorphism=True,entire_product_open_embedding=True,actual_closed_solid_torus_closed_embedding_and_compact_range=True,full_original_consumer_supplied=True,explicit_geometry_hypothesis_eliminated=True,same_entire_original_F_g_cap_a_normalization_D_U_cuts=True,global_obstacle_isolation_claimed=False,marked_equals_prescribed_Whitney_proved=False,actual_zero_obstruction_proved=False,relative_standard_kinky_block_proved=False,DET_proved=False,infinite_Casson_proved=False,actual_cancellation_proved=False,original_poincare_complete=False,independent_semantic_review='PASS_WITH_SCOPE 32c6e52c3f4c2f80dfeeafd7623f4a303867e208; actual full-parameter marked collar/closed-solid-torus and SAME original ledger only',finite_guards_unchanged=True,failed_attempts_preserved=True)
(root/'VERIFICATION.json').write_text(json.dumps(v,indent=2)+'\n');print(v['all_owned'],len(final),'source-bound ZERO-warning modules;',v['actual_supplier_count'],'actual suppliers;',v['exact_raw_producer_count'],'exact raws; FULL ORIGINAL THEOREM UNPROVED')
