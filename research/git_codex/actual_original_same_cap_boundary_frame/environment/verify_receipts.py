#!/usr/bin/env python3
"""Verify actual original marked-section stage, including effective native quotient providers."""
import pathlib,json,hashlib,re,subprocess
root=pathlib.Path(__file__).resolve().parent.parent
hashof=lambda p:hashlib.sha256(p.read_bytes()).hexdigest()
m=json.loads((root/'environment/gate_manifest.json').read_text())
parent=root.parent/'actual_original_same_cap_canonical_realization'
pv=json.loads((parent/'VERIFICATION.json').read_text())
fixed=dict(pv['fixed_provider_commits']);fixed[parent.name]=m['fixed_parent_handoff']
records=[dict(scope=root.name,module=x,commit=None) for x in m['root_modules']]
for x in pv['final_modules']:records.append(dict(scope=x['scope'],module=x['module'],commit=fixed[x['scope']]))
e=json.loads((root/'environment/environment.json').read_text());pe=json.loads((parent/'environment/environment.json').read_text())
assert e['LEAN_PATH']==str(root/'objects')+':'+pe['LEAN_PATH']
assert e['explicit_module_aliases']==pe['explicit_module_aliases']
assert e['task']=='CX-ORIGINAL-SAME-CAP-MARKED-BOUNDARY-FRAME'
final=[];keys=set();legacy=[]
for x in records:
 if (x['scope'],x['module']) in keys:continue
 keys.add((x['scope'],x['module']))
 scope=root.parent/x['scope'];module=x['module']
 receipt=sorted((scope/'build').glob(module+'-*.json'))[-1];d=json.loads(receipt.read_text())
 assert d['exit_code']==0 and not d.get('watchdog_reason') and not d.get('timed_out'),receipt
 paths=[('source_sha256',scope/'source'/(module+'.lean')),('source_sha256_after',scope/'source'/(module+'.lean')),('source_snapshot_sha256',pathlib.Path(d['source_snapshot'])),('log_sha256',pathlib.Path(d['log_path'])),('olean_sha256',pathlib.Path(d['olean_path'])),('environment_sha256',pathlib.Path(d.get('environment_snapshot',str(scope/'environment/environment.json'))))]
 if 'wrapper_sha256' in d:paths.append(('wrapper_sha256',pathlib.Path(d.get('wrapper_snapshot',str(scope/'environment/build.py')))))
 for k,p in paths:assert hashof(p)==d[k],(module,k,p)
 if 'environment_sha256_after' in d:assert d['environment_sha256_after']==d['environment_sha256']
 ec=json.loads((scope/'environment/environment.json').read_text())
 old=root.parent/'actual_original_same_cap_compatible_realization'
 oldFreezes=json.loads((old/'environment/gate_manifest.json').read_text())['freezes']
 if scope==old and module in oldFreezes:
  assert d['environment_sha256']==ec['raw_frozen_environment_sha256']
  assert json.loads(pathlib.Path(d['environment_snapshot']).read_text())==json.loads((old/'environment/raw_environment.json').read_text())
 else:assert d['environment_sha256']==hashof(scope/'environment/environment.json'),(module,'current final environment mismatch')
 log=pathlib.Path(d['log_path']).read_text();assert not re.search(r'error:|sorryAx',log),module
 warnings=len(re.findall(r'^.+:\d+:\d+: warning:',log,re.M))
 if warnings:
  assert scope.name=='actual_canonical_plumbing_realization' and module=='CanonicalPlumbingTarget'
  assert d['log_sha256']=='994ef0a03fa59c75b0322853f6c28fd41d81576c1af23b6bfc3229fd37f485e3' and warnings==3
  legacy.append(dict(module=module,warnings=warnings,receipt=str(receipt),log_sha256=d['log_sha256']))
 if x['commit']:
  src='research/git_codex/'+scope.name+'/source/'+module+'.lean'
  assert subprocess.check_output(['git','show',x['commit']+':'+src],cwd=root)==(scope/'source'/(module+'.lean')).read_bytes(),module
 obj=next(pathlib.Path(p)/(module+'.olean') for p in e['LEAN_PATH'].split(':') if (pathlib.Path(p)/(module+'.olean')).exists())
 assert hashof(obj)==d['olean_sha256'],(module,obj,'effective provider changed')
 final.append(dict(scope=scope.name,module=module,receipt=str(receipt),source_sha256=d['source_sha256'],olean_sha256=d['olean_sha256'],effective_object=str(obj),warnings=warnings))
for module,commit in m['freezes'].items():
 src='research/git_codex/'+root.name+'/source/'+module+'.lean'
 assert subprocess.check_output(['git','show',commit+':'+src],cwd=root)==(root/'source'/(module+'.lean')).read_bytes(),module
critical=[]
for module in ['NormalTransition','NormalTransitionConsumer','NormalBundleTarget','NormalQuotientTopology','NormalBundleAtlas','ChartDerivativeFrame','IncomingMarkedChartConsumer']:
 obj=next(pathlib.Path(p)/(module+'.olean') for p in e['LEAN_PATH'].split(':') if (pathlib.Path(p)/(module+'.olean')).exists());scope=obj.parent.parent
 receipt=sorted((scope/'build').glob(module+'-*.json'))[-1];d=json.loads(receipt.read_text())
 assert d['exit_code']==0 and not d.get('watchdog_reason') and not d.get('watchdog_kill'),module
 source=scope/'source'/(module+'.lean')
 for k,p in [('source_sha256',source),('source_sha256_after',source),('source_snapshot_sha256',pathlib.Path(d['source_snapshot'])),('log_sha256',pathlib.Path(d['log_path'])),('olean_sha256',obj)]:assert hashof(p)==d[k],(module,k)
 envp=pathlib.Path(d.get('environment_snapshot',d['environment']));assert hashof(envp)==d['environment_sha256'],module
 if 'wrapper_sha256' in d:assert hashof(pathlib.Path(d.get('wrapper_snapshot',str(scope/'environment/build.py'))))==d['wrapper_sha256']
 log=pathlib.Path(d['log_path']).read_text();assert not re.search(r'error:|sorryAx',log),module
 repo=next(p for p in source.parents if (p/'.git').exists());rel=str(source.relative_to(repo))
 commit=subprocess.check_output(['git','log','-1','--format=%H','--',rel],cwd=repo,text=True).strip()
 same=bool(commit) and subprocess.check_output(['git','show',commit+':'+rel],cwd=repo)==source.read_bytes()
 critical.append(dict(module=module,source=str(source),receipt=str(receipt),source_sha256=d['source_sha256'],effective_object=str(obj),olean_sha256=d['olean_sha256'],source_commit=commit if same else None,source_git_status='MATCHED_FIXED_GIT_BLOB' if same else 'COMPILED_SNAPSHOT_BOUND_WIP_PRESERVED',warnings=len(re.findall(r'^.+:\d+:\d+: warning:',log,re.M)),archived_environment=str(envp)))
receipt=sorted((root/'build').glob('AuditOriginalMarkedBoundary-*.json'))[-1];d=json.loads(receipt.read_text());gate=pathlib.Path(d['log_path']).read_text()
g=re.search(r'ALL (\d+) private (\d+) generated (\d+) CLOSURE (\d+) STD3',gate);assert g
suppliers=re.findall(r'^USES (.+)$',gate,re.M);targets=re.findall(r'^SUPPLIED (.+)$',gate,re.M)
assert len(suppliers)==m['required_supplier_count'] and len(targets)==m['required_target_count']
v=dict(status=m['status'],stage=m['stage'],all_owned=f'ALL{g[1]}/private{g[2]}/generated{g[3]}/closure{g[4]}/std3/no_unsafe',root_final_module_count=len(m['root_modules']),total_bound_module_count=len(final),total_bound_zero_warning_module_count=sum(x['warnings']==0 for x in final),final_modules=final,legacy_frozen_raw_warning_bindings=legacy,actual_supplier_count=len(suppliers),exact_raw_target_count=len(targets),frozen_raws=m['freezes'],all_raw_bytes_unchanged=True,fixed_parent_handoff=m['fixed_parent_handoff'],critical_native_topology_and_chart_providers=critical,parent_order_and_explicit_aliases_preserved=True,actual_original_marked_boundary_section_complete=True,actual_column_not_chosen_from_global_frame=True,coinduced_normal_bundle_topology_preserved=True,same_original_ledger_and_normalized_package_preserved=True,actual_normalized_G_GL2_comparison_complete=False,actual_G_coordinate_integer_extension_iff_complete=False,marked_section_equals_prescribed_Whitney_proved=False,zero_obstruction_proved=False,full_task_complete=False,DET_complete=False,infinite_Casson_complete=False,actual_handle_cancellation_complete=False,original_poincare_complete=False,independent_semantic_review=m['independent_semantic_review'],failed_evidence=m['failed_evidence'])
(root/'VERIFICATION.json').write_text(json.dumps(v,indent=2)+'\n')
print(v['all_owned'],len(final),'bound /',v['total_bound_zero_warning_module_count'],'ZEROwarning',len(critical),'critical native/chart provider bindings',len(suppliers),'actual suppliers',len(targets),'exact targets; STAGE1 ONLY')
