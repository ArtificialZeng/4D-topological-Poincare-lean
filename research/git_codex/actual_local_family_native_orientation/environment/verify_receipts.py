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
            ('environment_sha256',scope/'environment/environment.json'),
            ('environment_sha256_after',scope/'environment/environment.json'),
            ('environment_sha256',pathlib.Path(d['environment_snapshot'])),
            ('wrapper_sha256',scope/'environment/build.py')]:
            assert hashof(path) == d[key], (module,key,path)
        log = pathlib.Path(d['log_path']).read_text()
        assert not any(k in log for k in ['warning:','error:','sorryAx']), (module,log[-600:])
        final.append(dict(scope=scope.name,module=module,receipt=str(receipt),
                          source_sha256=d['source_sha256'],warnings=0))
for module,sha in m['freezes'].items():
    path = 'research/git_codex/'+root.name+'/source/'+module+'.lean'
    assert subprocess.check_output(['git','show',sha+':'+path],cwd=root) == (root/'source'/(module+'.lean')).read_bytes(),module
for scope,sha in m['peer_commits'].items():
    for module in m['peer_modules'][scope]:
        path = 'research/git_codex/'+scope+'/source/'+module+'.lean'
        assert subprocess.check_output(['git','show',sha+':'+path],cwd=root) == (root.parent/scope/'source'/(module+'.lean')).read_bytes(),(scope,module)
current = json.loads((root/'environment/environment.json').read_text())
parent = json.loads((root.parent/'actual_original_same_cap_compatible_realization/environment/environment.json').read_text())
prefix = [str(root/'objects'),current['explicit_analytic_provider']]
assert current['LEAN_PATH'] == ':'.join(prefix+parent['LEAN_PATH'].split(':'))
assert current['explicit_module_aliases'] == parent['explicit_module_aliases']
shadows = [n for n in m['root_modules'] if any((pathlib.Path(p)/(n+'.olean')).exists() for p in current['LEAN_PATH'].split(':')[1:])]
assert not shadows, shadows
for scope,modules in m['peer_modules'].items():
    for module in modules:
        found = next(pathlib.Path(p)/(module+'.olean') for p in current['LEAN_PATH'].split(':') if (pathlib.Path(p)/(module+'.olean')).exists())
        assert found == root.parent/scope/'objects'/(module+'.olean'), (module,found)
gate = pathlib.Path(sorted((root/'build').glob('AuditLocalFamilyNativeOrientation-*.json'))[-1]).with_suffix('.log').read_text()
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
         generic_physical_to_native_orientation_bridge_complete=True,
         actual_original_orientation_complete=False,prescribed_Whitney_frame_complete=False,
         infinite_Casson_complete=False,original_poincare_complete=False,
         independent_parent_review='PASS_WITH_SCOPE a7bbac1b18f5b0a304a63fd49a984d23f9e2a2f5; generic physical-positive to SAME native orientation only; actual original all-overlap input still required')
(root/'VERIFICATION.json').write_text(json.dumps(v,indent=2)+'\n')
print(v['all_owned'],len(final),'bound ZERO-warning modules',len(suppliers),'actual suppliers',len(targets),'literal targets')
