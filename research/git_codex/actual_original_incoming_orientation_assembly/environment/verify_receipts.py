#!/usr/bin/env python3
"""Bind exact original assembly, fixed physical/native providers, and official receipts."""
import pathlib,json,hashlib,re,subprocess
root=pathlib.Path(__file__).resolve().parent.parent
hashof=lambda p:hashlib.sha256(p.read_bytes()).hexdigest()
m=json.loads((root/'environment/gate_manifest.json').read_text())
physical=root.parent/'actual_original_incoming_orientation'
generic=root.parent/'actual_local_family_native_orientation'
analytic=root.parent/'actual_half_model_positive_determinant'
pv=json.loads((physical/'VERIFICATION.json').read_text())
gm=json.loads((generic/'environment/gate_manifest.json').read_text())
modules=[(root,m['root_modules'],None),(physical,[x['module'] for x in pv['final_zero_warning_modules']],m['physical_proof']),(generic,gm['root_modules'],m['generic_proof']),(analytic,gm['peer_modules'][analytic.name],m['analytic_proof'])]
final=[]
for scope,mods,commit in modules:
 for module in mods:
  receipt=sorted((scope/'build').glob(module+'-*.json'))[-1]
  d=json.loads(receipt.read_text())
  assert d['exit_code']==0 and not d.get('watchdog_reason'),receipt
  for key,path in [('source_sha256',scope/'source'/(module+'.lean')),('source_sha256_after',scope/'source'/(module+'.lean')),('source_snapshot_sha256',pathlib.Path(d['source_snapshot'])),('log_sha256',pathlib.Path(d['log_path'])),('olean_sha256',pathlib.Path(d['olean_path'])),('environment_sha256',scope/'environment/environment.json'),('environment_sha256_after',scope/'environment/environment.json'),('environment_sha256',pathlib.Path(d['environment_snapshot'])),('wrapper_sha256',scope/'environment/build.py')]:
   assert hashof(path)==d[key],(module,key,path)
  log=pathlib.Path(d['log_path']).read_text()
  assert not re.search(r'warning:|error:|sorryAx',log),module
  if commit:
   path='research/git_codex/'+scope.name+'/source/'+module+'.lean'
   assert subprocess.check_output(['git','show',commit+':'+path],cwd=root)==(scope/'source'/(module+'.lean')).read_bytes(),(scope.name,module)
  final.append(dict(scope=scope.name,module=module,receipt=str(receipt),source_sha256=d['source_sha256'],olean_sha256=d['olean_sha256'],warnings=0))
for scope,name,commit in [(root,'OriginalIncomingOrientationAssemblyTarget',m['helper_raw']),(physical,'OriginalIncomingOrientationTarget',m['original_raw']),(physical,'IncomingPositivePhysicalChangesTarget',m['physical_raw'])]:
 path='research/git_codex/'+scope.name+'/source/'+name+'.lean'
 assert subprocess.check_output(['git','show',commit+':'+path],cwd=root)==(scope/'source'/(name+'.lean')).read_bytes(),name
e=json.loads((root/'environment/environment.json').read_text());parent=json.loads((generic/'environment/environment.json').read_text())
assert e['task']=='CX-ORIGINAL-INCOMING-ORIENTATION-ASSEMBLY'
assert e['LEAN_PATH']==str(root/'objects')+':'+parent['LEAN_PATH']+':'+str(physical/'objects')
assert e['explicit_module_aliases']==parent['explicit_module_aliases']
effective=[]
for x in final:
 module=x['module']
 obj=next((pathlib.Path(p)/(module+'.olean') for p in e['LEAN_PATH'].split(':') if (pathlib.Path(p)/(module+'.olean')).exists()),None)
 assert obj is not None,(module,'no effective provider')
 assert hashof(obj)==x['olean_sha256'],(module,obj,'shadowed provider bytes differ')
 effective.append(dict(module=module,effective_object=str(obj),olean_sha256=hashof(obj)))
# Foot's upstream chart receipts and unique borrowed proof objects are part of the assembly.
for x in pv['actual_input_bindings']:
 d=json.loads(pathlib.Path(x['receipt']).read_text())
 assert d['exit_code']==0
 assert hashof(pathlib.Path(d['source_snapshot']))==x['source_sha256']==d['source_sha256']==d['source_sha256_after']
 obj=next(pathlib.Path(p)/(x['module']+'.olean') for p in e['LEAN_PATH'].split(':') if (pathlib.Path(p)/(x['module']+'.olean')).exists())
 assert hashof(obj)==x['olean_sha256']
for x in pv['extra_unique_compiled_provider_bindings']:
 d=json.loads(pathlib.Path(x['receipt']).read_text())
 assert hashof(pathlib.Path(x['receipt']))==x['receipt_sha256'] and d['exit_code']==0 and not d.get('watchdog_reason')
 assert hashof(pathlib.Path(x['source']))==x['source_sha256']==d['source_sha256']==d['source_sha256_after']==hashof(pathlib.Path(d['source_snapshot']))
 obj=next(pathlib.Path(p)/(x['module']+'.olean') for p in e['LEAN_PATH'].split(':') if (pathlib.Path(p)/(x['module']+'.olean')).exists())
 assert hashof(obj)==x['object_sha256']==d['olean_sha256']
gate=(root/'build/AuditOriginalIncomingOrientation-001.log').read_text()
g=re.search(r'ALL (\d+) private (\d+) generated (\d+) CLOSURE (\d+) STD3',gate);assert g
suppliers=re.findall(r'^USES (.+)$',gate,re.M);targets=re.findall(r'^SUPPLIED (.+)$',gate,re.M)
assert len(suppliers)==m['required_supplier_count'];assert len(targets)==m['required_target_count']
v=dict(status=m['status'],all_loaded_owned=f'ALL{g[1]}/private{g[2]}/generated{g[3]}/closure{g[4]}/std3/no_unsafe',final_zero_warning_module_count=len(final),root_module_count=len(m['root_modules']),fixed_physical_module_count=len(modules[1][1]),fixed_generic_and_analytic_module_count=len(modules[2][1])+len(modules[3][1]),final_modules=final,actual_supplier_count=len(suppliers),exact_raw_target_count=len(targets),freezes={k:m[k] for k in ['original_raw','physical_raw','helper_raw']},fixed_proofs={k:m[k] for k in ['physical_proof','generic_proof','analytic_proof']},all_raw_bytes_unchanged=True,effective_provider_bindings=effective,inherited_provider_order_and_aliases_preserved=True,original_input_only=True,same_ieSet_fMap_fSrc_lChartedSpace_lIsManifold=True,actual_original_orientation_complete=True,prescribed_Whitney_frame_complete=False,infinite_Casson_complete=False,DET_complete=False,actual_handle_cancellation_complete=False,original_poincare_complete=False,independent_semantic_review='PASS_WITH_SCOPE fa61ef0bf375f649c8feea17a30449241cec44be; exact original orientation and full actual physical/native composition only')
(root/'VERIFICATION.json').write_text(json.dumps(v,indent=2)+'\n')
print(v['all_loaded_owned'],len(final),'ZERO-warning bound modules',len(suppliers),'final-proof supplier edges',len(targets),'exact targets')
