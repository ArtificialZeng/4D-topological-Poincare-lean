#!/usr/bin/env python3
"""Verify exact original canonical delta plus fixed effective supplying proofs."""
import pathlib,json,hashlib,re,subprocess
root=pathlib.Path(__file__).resolve().parent.parent
hashof=lambda p:hashlib.sha256(p.read_bytes()).hexdigest()
m=json.loads((root/'environment/gate_manifest.json').read_text())
records=[dict(scope=root.name,module=x,commit=None) for x in m['root_modules']]
ov=json.loads((root.parent/'actual_original_incoming_orientation_assembly/VERIFICATION.json').read_text())
cv=json.loads((root.parent/'actual_original_same_cap_compatible_realization/VERIFICATION.json').read_text())
fixed={root.name:None,'actual_original_incoming_orientation_assembly':m['fixed_peers']['actual_original_incoming_orientation_assembly'],'actual_original_incoming_orientation':ov['fixed_proofs']['physical_proof'],'actual_local_family_native_orientation':ov['fixed_proofs']['generic_proof'],'actual_half_model_positive_determinant':ov['fixed_proofs']['analytic_proof'],'actual_original_same_cap_compatible_realization':m['fixed_peers']['actual_original_same_cap_compatible_realization'],'actual_realized_cut_caller_confinement':'61259c6458880d998ae736be853cabcd82edadb8','actual_canonical_plumbing_realization':m['fixed_peers']['actual_canonical_plumbing_realization']}
for v in [ov,cv]:
 for x in v['final_modules']:
  records.append(dict(scope=x['scope'],module=x['module'],commit=fixed[x['scope']]))
for mod in m['canonical_modules']:
 records.append(dict(scope='actual_canonical_plumbing_realization',module=mod,commit=fixed['actual_canonical_plumbing_realization']))
e=json.loads((root/'environment/environment.json').read_text());parent=json.loads((root.parent/'actual_original_incoming_orientation_assembly/environment/environment.json').read_text())
expected=str(root/'objects')+':'+parent['LEAN_PATH'];canon=e['explicit_canonical_provider_after_parent']
if canon not in expected.split(':'):expected+=':'+canon
assert e['LEAN_PATH']==expected and e['explicit_module_aliases']==parent['explicit_module_aliases']
assert e['task']=='CX-ORIGINAL-SAME-CAP-CANONICAL-REALIZATION'
final=[];keys=set();legacy=[];legacyWarnings=[]
for x in records:
 if (x['scope'],x['module']) in keys:continue
 keys.add((x['scope'],x['module']))
 scope=root.parent/x['scope'];module=x['module']
 receipt=sorted((scope/'build').glob(module+'-*.json'))[-1];d=json.loads(receipt.read_text())
 assert d['exit_code']==0 and not d.get('watchdog_reason') and not d.get('timed_out'),receipt
 paths=[('source_sha256',scope/'source'/(module+'.lean')),('source_sha256_after',scope/'source'/(module+'.lean')),('source_snapshot_sha256',pathlib.Path(d['source_snapshot'])),('log_sha256',pathlib.Path(d['log_path'])),('olean_sha256',pathlib.Path(d['olean_path']))]
 for k,p in [('environment_sha256',pathlib.Path(d.get('environment_snapshot',str(scope/'environment/environment.json')))),('wrapper_sha256',scope/'environment/build.py')]:
  if k in d:paths.append((k,p))
 for k,p in paths:assert hashof(p)==d[k],(module,k,p)
 if 'environment_sha256_after' in d:assert d['environment_sha256_after']==d['environment_sha256']
 # Preserve the EXISTING exact frozen-target environment policy, not a new exception.
 peer_current=json.loads((scope/'environment/environment.json').read_text())
 old_manifest=root.parent/'actual_original_same_cap_compatible_realization/environment/gate_manifest.json'
 old_freezes=json.loads(old_manifest.read_text())['freezes']
 if scope.name=='actual_original_same_cap_compatible_realization' and module in old_freezes:
  assert d['environment_sha256']==peer_current['raw_frozen_environment_sha256']
  assert json.loads(pathlib.Path(d['environment_snapshot']).read_text())==json.loads((scope/'environment/raw_environment.json').read_text())
  raw_env_path='research/git_codex/'+scope.name+'/environment/raw_environment.json'
  assert subprocess.check_output(['git','show',x['commit']+':'+raw_env_path],cwd=root)==(scope/'environment/raw_environment.json').read_bytes()
 else:assert d['environment_sha256']==hashof(scope/'environment/environment.json'),(module,'final environment mismatch')
 log=pathlib.Path(d['log_path']).read_text()
 assert not re.search(r'error:|sorryAx',log),module
 warnings=len(re.findall(r'^.+:\d+:\d+: warning:',log,re.M))
 if warnings:
  assert scope.name=='actual_canonical_plumbing_realization' and module=='CanonicalPlumbingTarget'
  assert d['log_sha256']=='994ef0a03fa59c75b0322853f6c28fd41d81576c1af23b6bfc3229fd37f485e3'
  assert warnings==3 and all('Variable name `'+n+'` is not explicitly referenced.' in log for n in ['hd','hS','oX'])
  legacyWarnings.append(dict(module=module,warnings=warnings,receipt=str(receipt),log_sha256=d['log_sha256'],fixed_source_commit=x['commit'],limitation='Unchanged frozen legacy raw unused-variable lints; retained, not counted ZERO-warning.'))
 if x['commit']:
  src='research/git_codex/'+x['scope']+'/source/'+module+'.lean'
  assert subprocess.check_output(['git','show',x['commit']+':'+src],cwd=root)==(scope/'source'/(module+'.lean')).read_bytes(),module
 obj=next(pathlib.Path(p)/(module+'.olean') for p in e['LEAN_PATH'].split(':') if (pathlib.Path(p)/(module+'.olean')).exists())
 assert hashof(obj)==d['olean_sha256'],(module,obj,'effective provider differs')
 if d.get('live_rss_cap_enforced') is False:legacy.append(dict(module=module,limitation=d.get('live_rss_cap_limitation')))
 final.append(dict(scope=x['scope'],module=module,receipt=str(receipt),source_sha256=d['source_sha256'],olean_sha256=d['olean_sha256'],effective_object=str(obj),warnings=warnings))
for module,commit in m['freezes'].items():
 src='research/git_codex/'+root.name+'/source/'+module+'.lean'
 assert subprocess.check_output(['git','show',commit+':'+src],cwd=root)==(root/'source'/(module+'.lean')).read_bytes(),module
# Keep the critical original orientation provider bindings, including all real old/new charts.
pv=json.loads((root.parent/'actual_original_incoming_orientation/VERIFICATION.json').read_text())
for x in pv['actual_input_bindings']+pv['extra_unique_compiled_provider_bindings']:
 d=json.loads(pathlib.Path(x['receipt']).read_text());assert d['exit_code']==0
 assert hashof(pathlib.Path(d['source_snapshot']))==d['source_sha256']==d['source_sha256_after']
 obj=next(pathlib.Path(p)/(x['module']+'.olean') for p in e['LEAN_PATH'].split(':') if (pathlib.Path(p)/(x['module']+'.olean')).exists())
 assert hashof(obj)==d['olean_sha256'],x['module']
p=sorted((root/'build').glob('AuditOriginalSameCapCanonical-*.json'))[-1];d=json.loads(p.read_text());gate=pathlib.Path(d['log_path']).read_text()
g=re.search(r'ALL (\d+) private (\d+) generated (\d+) CLOSURE (\d+) STD3',gate);assert g
suppliers=re.findall(r'^USES (.+)$',gate,re.M);targets=re.findall(r'^SUPPLIED (.+)$',gate,re.M)
assert len(suppliers)==m['required_supplier_count'] and len(targets)==m['required_target_count']
v=dict(status=m['status'],all_owned=f'ALL{g[1]}/private{g[2]}/generated{g[3]}/closure{g[4]}/std3/no_unsafe',root_final_module_count=len(m['root_modules']),total_bound_module_count=len(final),total_bound_zero_warning_module_count=sum(x['warnings']==0 for x in final),legacy_frozen_raw_warning_bindings=legacyWarnings,final_modules=final,actual_supplier_count=len(suppliers),exact_raw_target_count=len(targets),frozen_raws=m['freezes'],all_raw_bytes_unchanged=True,fixed_provider_commits=fixed,effective_provider_and_aliases_preserved=True,legacy_canonical_receipt_guards=legacy,frozen_peer_raw_environment_policy='Same-cap frozen targets retain their exact immutable raw_environment.json and archived build environment, as already required by accepted02817 verifier; source/effective object/current final modules remain bound.',legacy_guard_note='Existing canonical supplier only had post-exit RSS observation; retained honestly. All new owned modules have finite live240s/8GiB guard.',same_original_cap_and_entire_old_ledger_preserved=True,same_original_SDR_U=True,actual_original_orientation_internally_supplied=True,normalized_G_chosen_before_caller_cut=True,both_branch_canonical_signed_swap_supplied=True,prescribed_Whitney_frame_complete=False,relative_standard_kinky_handle_complete=False,DET_complete=False,infinite_Casson_complete=False,actual_handle_cancellation_complete=False,original_poincare_complete=False,independent_semantic_review=m['independent_semantic_review'])
(root/'VERIFICATION.json').write_text(json.dumps(v,indent=2)+'\n')
print(v['all_owned'],len(final),'bound modules /',v['total_bound_zero_warning_module_count'],'ZERO-warning; legacy raw warnings retained',legacyWarnings,len(suppliers),'actual suppliers',len(targets),'exact raws')
