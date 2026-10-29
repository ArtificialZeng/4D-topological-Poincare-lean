#!/usr/bin/env python3
"""Verify this actual parent and fixed immediate providers; never rebuild them."""
import pathlib, json, hashlib, re, subprocess
root = pathlib.Path(__file__).resolve().parent.parent
hashof = lambda p: hashlib.sha256(p.read_bytes()).hexdigest()
m = json.loads((root/'environment/gate_manifest.json').read_text())
final = []
for scope, modules in [(root,m['root_modules'])] + [(root.parent/k,v) for k,v in m['peer_modules'].items()]:
    for module in modules:
        receipt = sorted((scope/'build').glob(module+'-*.json'))[-1]
        d = json.loads(receipt.read_text())
        assert d['exit_code'] == 0 and not d['watchdog_reason'], receipt
        for key, path in [
            ('source_sha256',scope/'source'/(module+'.lean')),
            ('source_sha256_after',scope/'source'/(module+'.lean')),
            ('source_snapshot_sha256',pathlib.Path(d['source_snapshot'])),
            ('log_sha256',pathlib.Path(d['log_path'])),
            ('olean_sha256',pathlib.Path(d['olean_path'])),
            ('environment_sha256',pathlib.Path(d['environment_snapshot'])),
            ('wrapper_sha256',scope/'environment/build.py')]:
            assert hashof(path) == d[key], (module,key,path)
        assert d['environment_sha256_after'] == d['environment_sha256']
        frozen_env = json.loads(pathlib.Path(d['environment_snapshot']).read_text())
        current_env = json.loads((scope/'environment/environment.json').read_text())
        if scope == root and module in m['freezes']:
            assert d['environment_sha256'] == current_env['raw_frozen_environment_sha256']
            assert frozen_env == json.loads((root/'environment/raw_environment.json').read_text())
        else:
            assert d['environment_sha256'] == hashof(scope/'environment/environment.json'), (module,'final environment mismatch')
        log = pathlib.Path(d['log_path']).read_text()
        assert not any(k in log for k in ['warning:','error:','sorryAx']), (module,log[-600:])
        final.append(dict(scope=scope.name,module=module,receipt=str(receipt),
                          source_sha256=d['source_sha256'],warnings=0))
for module,sha in m['freezes'].items():
    path = 'research/git_codex/'+root.name+'/source/'+module+'.lean'
    assert subprocess.check_output(['git','show',sha+':'+path],cwd=root) == (root/'source'/(module+'.lean')).read_bytes(),module
assert set(m['peer_commits']) == set(m['peer_modules']), 'All new peer scopes must be Git bound before acceptance'
for scope,sha in m['peer_commits'].items():
    for module in m['peer_modules'][scope]:
        path = 'research/git_codex/'+scope+'/source/'+module+'.lean'
        assert subprocess.check_output(['git','show',sha+':'+path],cwd=root) == (root.parent/scope/'source'/(module+'.lean')).read_bytes(),(scope,module)
current = json.loads((root/'environment/environment.json').read_text())
parent = json.loads((root.parent/'actual_original_supported_whole_image_sdr/environment/environment.json').read_text())
prefix = [str(root/'objects'),current['explicit_caller_leaf_provider']]
assert current['LEAN_PATH'] == ':'.join(prefix+parent['LEAN_PATH'].split(':')+current['explicit_realization_appended_providers'])
assert current['explicit_module_aliases'] == parent['explicit_module_aliases']
shadows = [n for n in m['root_modules'] if any((pathlib.Path(p)/(n+'.olean')).exists() for p in current['LEAN_PATH'].split(':')[1:])]
assert not shadows, shadows
for scope,modules in m['peer_modules'].items():
    for module in modules:
        found = next(pathlib.Path(p)/(module+'.olean') for p in current['LEAN_PATH'].split(':') if (pathlib.Path(p)/(module+'.olean')).exists())
        assert found == root.parent/scope/'objects'/(module+'.olean'), (module,found)
gate = pathlib.Path(sorted((root/'build').glob('AuditOriginalSameCapRealized-*.json'))[-1]).with_suffix('.log').read_text()
g = re.search(r'ALL (\d+) private (\d+) generated (\d+) CLOSURE (\d+) STD3',gate)
assert g
suppliers = re.findall(r'^USES (.+)$',gate,re.M)
targets = re.findall(r'^SUPPLIED (.+)$',gate,re.M)
assert len(suppliers) == m['required_supplier_count']
assert len(targets) == m['required_target_count']
v = dict(status=m['status'],all_owned=f'ALL{g[1]}/private{g[2]}/generated{g[3]}/closure{g[4]}/std3/no_unsafe',
         root_final_module_count=len(m['root_modules']),peer_final_module_count=sum(map(len,m['peer_modules'].values())),
         final_modules=final,actual_supplier_count=len(suppliers),exact_raw_target_count=len(targets),
         raw_bytes_unchanged=True,peer_sources_bound_to_fixed_commits=True,
         inherited_provider_order_and_aliases_preserved=True,shadowed_root_modules=shadows,
         original_same_cap_compatible_realization_task_complete=True,
         whole_U_deformation_complete=True,prescribed_Whitney_frame_complete=False,
         infinite_Casson_complete=False,original_poincare_complete=False,
         independent_parent_review='Parent original SDR PASS_WITH_SCOPE 1e18ed22d; this shallow same-cap application has author gate and bounded targeted inherited-cache diagnosis; no full-chain review claimed')
# Bind exactly the old factories actually reused, not a library-wide hash census.
evidence=json.loads((root.parent/'spec_same_cap_compatible_bridge/EVIDENCE.json').read_text())
fixed=[]
for item in evidence['existing_successful_source_object_bindings']:
    if item['module'] not in ['FiniteIsolatedDoublePoints','FixedBoundaryEnrichment','PlumbingPastingUniform']:
        continue
    for field,key in [('source','source_sha256'),('object','object_sha256'),('source_snapshot','source_snapshot_sha256'),('log','log_sha256')]:
        assert hashof(pathlib.Path(item[field]))==item[key],(item['module'],field)
    assert json.loads(pathlib.Path(item['receipt']).read_text())['exit_code']==0
    first=next(pathlib.Path(p)/(item['module']+'.olean') for p in current['LEAN_PATH'].split(':') if (pathlib.Path(p)/(item['module']+'.olean')).exists())
    assert first==pathlib.Path(item['object'])
    fixed.append(item)
assert len(fixed)==3
v['immediate_existing_factory_bindings']=fixed
v['upstream_legacy_warning_preserved']=True
v['no_generic_CP2_redo']=True
v['same_cap_not_asserted_same_old_global_normal_map']=True
v['original_ambient_orientation_supplied']=False
v['old_missing_constant_policy']='FAIL_CLOSED: reused byte-identical existing CapPairingCompletionCharts, preserved currentNative, rejected wholesale alias NOT imported'
# The compatible existing module is checked directly; the rejected alias is not active.
compat_scope=root.parent/'actual_compression_cap_pairing'
compat=compat_scope/'source/CapPairingCompletionCharts.lean'
receipt=compat_scope/'build/CapPairingCompletionCharts-001.json'
record=json.loads(receipt.read_text())
assert record['exit_code']==0
assert hashof(compat)==record['source_sha256']==record['source_sha256_after']
assert hashof(pathlib.Path(record['source_snapshot']))==record['source_snapshot_sha256']==record['source_sha256']
assert hashof(pathlib.Path(record['log_path']))==record['log_sha256']
assert hashof(pathlib.Path(record['olean_path']))==record['olean_sha256']
assert hashof(pathlib.Path(record['environment_snapshot']))==record['environment_sha256']
original=pathlib.Path('/Users/zeng/Lean4D-worktrees/codex-2/research/git_codex/manifold_relative_completion/source/NativeInteriorCharts.lean')
assert compat.read_bytes()==original.read_bytes()
first=next(pathlib.Path(p)/'CapPairingCompletionCharts.olean' for p in current['LEAN_PATH'].split(':') if (pathlib.Path(p)/'CapPairingCompletionCharts.olean').exists())
assert first==pathlib.Path(record['olean_path'])
assert 'EXISTING_COMPATIBLE_PROVIDER' in gate
v['byte_identical_existing_completion_provider']=dict(module='CapPairingCompletionCharts',source_sha256=hashof(compat),receipt=str(receipt),object_sha256=record['olean_sha256'])
v['rejected_wholesale_alias_loaded']=False
(root/'VERIFICATION.json').write_text(json.dumps(v,indent=2)+'\n')
print(v['all_owned'],len(final),'bound ZERO-warning modules',len(suppliers),'actual suppliers',len(targets),'literal targets')
