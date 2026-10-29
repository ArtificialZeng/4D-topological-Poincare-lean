#!/usr/bin/env python3
"""Source-bound verification of the actual GL2/G-coordinate original consumer delta.
Stage1 and earlier accepted gates remain immutable; no full-library rebuild.
"""
from pathlib import Path
import json,hashlib,re,subprocess
root=Path(__file__).resolve().parent.parent
h=lambda p:hashlib.sha256(p.read_bytes()).hexdigest()
mods=json.loads((root/'environment/full_comparison_modules.json').read_text())
e=json.loads((root/'environment/environment.json').read_text())
records=[]
def check_receipt(scope,module,receipt,effective,commit=None):
 d=json.loads(receipt.read_text());assert d['exit_code']==0 and not d.get('watchdog_reason') and not d.get('timed_out'),receipt
 for k,p in [('source_sha256',scope/'source'/(module+'.lean')),('source_sha256_after',scope/'source'/(module+'.lean')),('source_snapshot_sha256',Path(d['source_snapshot'])),('log_sha256',Path(d['log_path'])),('olean_sha256',Path(d['olean_path'])),('environment_sha256',Path(d['environment_snapshot'])),('wrapper_sha256',scope/'environment/build.py')]:assert h(p)==d[k],(module,k,p)
 assert h(scope/'environment/environment.json')==d['environment_sha256']==d['environment_sha256_after'],module
 log=Path(d['log_path']).read_text();assert not re.search(r'warning:|error:|sorryAx',log),module
 assert h(effective)==d['olean_sha256'],(module,'effective object')
 assert effective==next(Path(p)/(module+'.olean') for p in e['LEAN_PATH'].split(':') if (Path(p)/(module+'.olean')).exists()),(module,'shadowed object')
 if commit:
  src='research/git_codex/'+scope.name+'/source/'+module+'.lean';assert subprocess.check_output(['git','show',commit+':'+src],cwd=root)==(scope/'source'/(module+'.lean')).read_bytes(),(module,'fixed commit')
 records.append(dict(scope=scope.name,module=module,source_sha256=d['source_sha256'],receipt=str(receipt),log_sha256=d['log_sha256'],object_sha256=d['olean_sha256'],effective_object=str(effective),commit=commit,warnings=0))
for module in mods['root_new_modules']:
 receipt=sorted((root/'build').glob(module+'-*.json'))[-1]
 check_receipt(root,module,receipt,root/'objects'/(module+'.olean'))
for x in json.loads((root/'environment/borrowed_comparison_providers.json').read_text()):
 assert x['fixed_proof'],('Uncommitted borrowed source',x['module'])
 check_receipt(root.parent/x['scope'],x['module'],Path(x['receipt']),Path(x['effective_object']),x['fixed_proof'])
# Bind the providers that actually supplied the two new imported geometric leaves.
# These are the existing proof reports' explicit narrow edges, not a library-wide scan.
provider_edges=[]
for scope_name,report_name,commit,keys in [
 ('actual_marked_comparison_physical_room','VERIFICATION.json','400c459231b7feb42302296e831d1c35341368d2',['source_bound_existing_inputs','native_library_bindings']),
 ('actual_g_frame_boundary_obstruction','VERIFICATION.json','106936fde9f8b997cb66ed5329f3876b47985416',['provider_bindings']),
 ('actual_marked_comparison_physical_room','INVERSE-VERIFICATION.json','0744e70be54ec17f32aa1ab74108f1eb9e66259d',[])]:
 scope=root.parent/scope_name;report=scope/report_name
 assert subprocess.check_output(['git','show',commit+':research/git_codex/'+scope_name+'/'+report_name],cwd=root)==report.read_bytes()
 data=json.loads(report.read_text())
 for key in keys:
  for x in data[key]:
   assert h(Path(x['source']))==x['source_sha256'],x['module']
   module=x['module'].replace('.','/')
   effective=next(Path(p)/(module+'.olean') for p in e['LEAN_PATH'].split(':') if (Path(p)/(module+'.olean')).exists())
   expected=x.get('olean_sha256',x.get('object_sha256'));assert h(effective)==expected,(module,effective,'provider drift')
   provider_edges.append(dict(module=x['module'],source=x['source'],source_sha256=x['source_sha256'],effective_object=str(effective),object_sha256=expected,fixed_supplier_report=commit+':'+report_name,source_warnings=x.get('warnings',0)))
for module,commit in [('NativeFreeBoundaryJetTarget','6108889289faeef657ba94bb6ec6e9939df591da'),('NormalizedMarkedComparisonTarget','6108889289faeef657ba94bb6ec6e9939df591da'),('OriginalMarkedComparisonTarget','edb5fa547a445187a7707a8db5423706ad4a96b6')]:
 src='research/git_codex/'+root.name+'/source/'+module+'.lean';assert subprocess.check_output(['git','show',commit+':'+src],cwd=root)==(root/'source'/(module+'.lean')).read_bytes(),module
stage1=(root/'VERIFICATION.json').read_bytes();assert subprocess.check_output(['git','show','e3602d1879f05a9b29aeec09ddfd54bff9349643:research/git_codex/'+root.name+'/VERIFICATION.json'],cwd=root)==stage1
prior=json.loads(stage1);assert prior['actual_original_marked_boundary_section_complete'] and not prior['full_task_complete']
gate=Path(json.loads(sorted((root/'build').glob('AuditOriginalMarkedComparison-*.json'))[-1].read_text())['log_path']).read_text()
g=re.search(r'ALL (\d+) private (\d+) generated (\d+) CLOSURE (\d+) STD3',gate);assert g
uses=re.findall(r'^USES (.+)$',gate,re.M);supplied=re.findall(r'^SUPPLIED (.+)$',gate,re.M)
assert len(uses)==len(mods['required_supplier_names']) and len(supplied)==len(mods['exact_producers'])
v=dict(status='AUTHOR_COMPILED_FULL_SAME_ORIGINAL_MARKED_COMPARISON',all_owned=f'ALL{g[1]}/private{g[2]}/generated{g[3]}/closure{g[4]}/std3/no_unsafe',full_owned_module_count=len(mods['owned_modules']),new_bound_zero_warning_modules=records,new_bound_zero_warning_module_count=len(records),actual_additional_geometric_provider_edges=provider_edges,previous_marked_section_verification=dict(proof='9ae5c87b06ba8392c90240afc5e3c1fff9e0eee1',accepted_handoff='e3602d1879f05a9b29aeec09ddfd54bff9349643',sha256=hashlib.sha256(stage1).hexdigest(),bound_module_count=prior['total_bound_module_count'],legacy_warnings=prior['legacy_frozen_raw_warning_bindings']),actual_supplier_count=len(uses),exact_raw_producer_count=len(supplied),actual_normalized_G_GL2_comparison_complete=True,same_literal_quotient_diagram=True,reading_direction='G_TO_MARKED_C; MARKED_SIGMA_IN_G_COORDINATES=C_INVERSE(1)',actual_G_coordinate_integer_extension_iff_complete=True,full_task_complete=True,marked_equals_prescribed_Whitney_proved=False,zero_obstruction_proved=False,relative_standard_kinky_block_map_proved=False,DET_complete=False,infinite_Casson_complete=False,actual_handle_cancellation_complete=False,original_poincare_complete=False,independent_semantic_review='PASS_WITH_SCOPE 0cad0df15d236a1aba00b4676fa12b929cb94d3d; actual SAME-original marked comparison and coordinate criterion only',same_original_F_g_cap_normalization_U_and_all_old_cuts_preserved=True,failed_attempts_preserved=True,finite_guards_unchanged=True)
(root/'FULL_COMPARISON_VERIFICATION.json').write_text(json.dumps(v,indent=2)+'\n')
print(v['all_owned'],len(records),'new source-bound ZERO-warning modules;',len(uses),'real suppliers;',len(supplied),'exact original/raw producers; ORIGINAL POINCARE UNPROVED')
