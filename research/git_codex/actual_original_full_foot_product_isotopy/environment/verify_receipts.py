#!/usr/bin/env python3
"""Verify the active original K packet and fixed compiled suppliers, without rebuilds."""
import pathlib,json,hashlib,re,subprocess
root=pathlib.Path(__file__).resolve().parent.parent
h=lambda p:hashlib.sha256(p.read_bytes()).hexdigest()
m=json.loads((root/'environment/gate_manifest.json').read_text())
final=[]
for scope,mods in [(root,m['root_modules'])]+[(root.parent/q,v) for q,v in m['peer_modules'].items()]:
 for mod in mods:
  f=sorted((scope/'build').glob(mod+'-*.json'))[-1];d=json.loads(f.read_text())
  assert d['exit_code']==0 and not d['watchdog_reason'],f
  for key,path in [('source_sha256',scope/'source'/(mod+'.lean')),('source_sha256_after',scope/'source'/(mod+'.lean')),('source_snapshot_sha256',pathlib.Path(d['source_snapshot'])),('log_sha256',pathlib.Path(d['log_path'])),('olean_sha256',pathlib.Path(d['olean_path'])),('environment_sha256',scope/'environment/environment.json'),('environment_sha256_after',scope/'environment/environment.json'),('environment_sha256',pathlib.Path(d['environment_snapshot'])),('wrapper_sha256',scope/'environment/build.py')]:
   assert h(path)==d[key],(mod,key,path)
  log=pathlib.Path(d['log_path']).read_text()
  assert 'warning:' not in log and 'error:' not in log and 'sorryAx' not in log,(mod,log[-500:])
  final.append(dict(scope=scope.name,module=mod,receipt=str(f),source_sha256=d['source_sha256'],warnings=0))
for mod,sha in m['freezes'].items():
 p='research/git_codex/'+root.name+'/source/'+mod+'.lean'
 assert subprocess.check_output(['git','show',sha+':'+p],cwd=root)==(root/'source'/(mod+'.lean')).read_bytes(),mod
for scope,sha in m['peer_commits'].items():
 for mod in m['peer_modules'][scope]:
  p='research/git_codex/'+scope+'/source/'+mod+'.lean'
  assert subprocess.check_output(['git','show',sha+':'+p],cwd=root)==(root.parent/scope/'source'/(mod+'.lean')).read_bytes(),(scope,mod)
current=json.loads((root/'environment/environment.json').read_text())
parent=json.loads((root.parent/'actual_original_native_cell_cross_collapse/environment/environment.json').read_text())
added=json.loads((root/'environment/SCOPED_SUPPLIERS.json').read_text())['added_providers']
assert current['LEAN_PATH']==':'.join([str(root/'objects')]+added+[parent['LEAN_PATH']])
shadows=[mod for mod in m['root_modules'] if any((pathlib.Path(p)/(mod+'.olean')).exists() for p in current['LEAN_PATH'].split(':')[1:])]
assert not shadows,shadows
log=pathlib.Path(sorted((root/'build').glob('AuditOriginalKFoot-*.json'))[-1]).with_suffix('.log').read_text()
g=re.search(r'ALL (\d+) private (\d+) generated (\d+) CLOSURE (\d+) STD3',log);assert g
v=dict(status=m['status'],all_owned='ALL'+g[1]+'/private'+g[2]+'/generated'+g[3]+'/closure'+g[4]+'/std3/no_unsafe/no_missing_suppliers',root_final_module_count=len(m['root_modules']),peer_final_module_count=sum(map(len,m['peer_modules'].values())),final_modules=final,actual_supplier_count=len(re.findall(r'^USES ',log,re.M)),exact_raw_target_count=len(re.findall(r'^SUPPLIED ',log,re.M)),raw_bytes_unchanged=True,peer_sources_bound_to_fixed_commits=True,unique_provider_additions_only=True,shadowed_root_modules=shadows,core_independent_review='PASS_WITH_SCOPE 3ae5d181746d; excludes original-all6 packet',original_all6_independent_review=False,global_supported_isotopy_complete=False,original_poincare_complete=False)
assert v['actual_supplier_count']==m['required_supplier_count']
assert v['exact_raw_target_count']==m['required_target_count']
(root/'VERIFICATION.json').write_text(json.dumps(v,indent=2)+'\n')
print(v['all_owned'],v['root_final_module_count']+v['peer_final_module_count'],'bound ZERO-warning modules',v['actual_supplier_count'],'actual suppliers',v['exact_raw_target_count'],'literal targets')
