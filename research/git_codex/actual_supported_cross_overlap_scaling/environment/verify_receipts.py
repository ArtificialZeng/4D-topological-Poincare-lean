#!/usr/bin/env python3
"""Bind final accepted sources/objects/receipts and unchanged raw target."""
import hashlib,json,pathlib,re,subprocess
root=pathlib.Path(__file__).resolve().parent.parent
hashof=lambda p:hashlib.sha256(p.read_bytes()).hexdigest()
manifest=json.loads((root/'environment/gate_manifest.json').read_text())
config=root/'environment/environment.json'
current=json.loads(config.read_text())
parent_path=root/'environment/parent_environment.json'
parent=json.loads(parent_path.read_text())
assert current['LEAN_PATH']==str(root/'objects')+':'+parent['LEAN_PATH']
assert current['explicit_module_aliases']==parent['explicit_module_aliases']
lean_version=subprocess.check_output([current['lean'],'--version'],text=True).strip()
assert '4.35.0' in lean_version
final=[]
for m in manifest['modules']:
 f=sorted((root/'build').glob(m+'-*.json'))[-1]
 d=json.loads(f.read_text())
 assert d['exit_code']==0 and not d['watchdog_reason'],f
 source=root/'source'/(m+'.lean')
 for key,file in [('source_sha256',source),('source_sha256_after',source),
                  ('source_snapshot_sha256',pathlib.Path(d['source_snapshot'])),
                  ('log_sha256',pathlib.Path(d['log_path'])),
                  ('olean_sha256',pathlib.Path(d['olean_path'])),
                  ('environment_sha256',config),('environment_sha256_after',config),
                  ('environment_sha256',pathlib.Path(d['environment_snapshot'])),
                  ('wrapper_sha256',root/'environment/build.py')]:
  assert hashof(file)==d[key],(m,key,file)
 log=pathlib.Path(d['log_path']).read_text()
 assert not re.search(r'\berror:|warning:|sorryAx',log),m
 final.append(dict(module=m,receipt=str(f.relative_to(root)),exit_code=0,warnings=0,
  source_sha256=d['source_sha256'],olean_sha256=d['olean_sha256']))
for m,sha in manifest['freezes'].items():
 path='research/git_codex/actual_supported_cross_overlap_scaling/source/'+m+'.lean'
 frozen=subprocess.check_output(['git','show',sha+':'+path],cwd=root)
 assert frozen==(root/'source'/(m+'.lean')).read_bytes(),m
providers=parent['LEAN_PATH'].split(':')
shadows=[m for m in manifest['modules'] if any((pathlib.Path(p)/(m+'.olean')).exists() for p in providers)]
assert not shadows,shadows
audit=(root/'build'/(manifest['audit']+'-'+pathlib.Path(final[-1]['receipt']).stem.rsplit('-',1)[1]+'.log')).read_text()
match=re.search(r'ALL (\d+) private (\d+) generated (\d+) CLOSURE (\d+) STD3',audit)
assert match
verification=dict(scope_status=manifest['status'],supported_cross_overlap_scaling_target_complete=True,
 all_owned='ALL'+match[1]+'/private'+match[2]+'/generated'+match[3]+'/closure'+match[4]+'/std3/no_missing_constants/no_unsafe',
 actual_supplier_edges=len(re.findall(r'^USES ',audit,re.M)),
 exact_frozen_targets_supplied=len(re.findall(r'^SUPPLIED ',audit,re.M)),
 frozen_target_sources_unchanged=True,final_modules=final,lean_version=lean_version,
 environment='Current root environment inherited at freeze; only unique own objects prefixed; all aliases/provider order preserved.',
 parent_environment_snapshot_sha256=hashof(parent_path),shadowed_modules=shadows,
 proof_modules_zero_warnings=True,independent_mathematical_review=False,
 original_poincare_proved=False,raw_freeze='be383b942',
 remaining='Root composes cell/tube agreement with inner-collar consumer; whole-U preimage/source-clip/framing/ambient conclusions remain outside.')
assert verification['actual_supplier_edges']==manifest['required_supplier_count']
assert verification['exact_frozen_targets_supplied']==manifest['required_target_count']

inputs=[('actual_original_supported_overlap_localization','570993bfeb',['SupportedOverlapRecoveryTarget','SupportedOverlapRecoveryCore','SupportedOverlapTarget','SupportedOverlapRoomCore','SupportedOverlapLocalizationCore']),
 ('actual_supported_endpoint_matching_windows','1d00ba2f2',['SupportedMatchingWindowsTarget','EndpointMatchingCollarCore','NewSeparatedWindowCore','SupportedMatchingWindowsMain']),
 ('actual_original_native_cell_cross_collapse',None,['OriginalCrossCollarTarget','OriginalCrossGeometryCore','ThinCollarCollapseTarget'])]
binding=[]
for scope,commit,modules in inputs:
 base=root.parent/scope
 for m in modules:
  f=sorted((base/'build').glob(m+'-*.json'))[-1]
  d=json.loads(f.read_text())
  assert d['exit_code']==0 and not d['watchdog_reason'],f
  assert hashof(base/'source'/(m+'.lean'))==d['source_sha256']==d['source_sha256_after']
  assert hashof(pathlib.Path(d['olean_path']))==d['olean_sha256']
  assert hashof(pathlib.Path(d['log_path']))==d['log_sha256']
  assert 'warning:' not in pathlib.Path(d['log_path']).read_text()
  effective=next(pathlib.Path(p)/(m+'.olean') for p in current['LEAN_PATH'].split(':') if (pathlib.Path(p)/(m+'.olean')).exists())
  assert effective==pathlib.Path(d['olean_path'])
  source_path='research/git_codex/'+scope+'/source/'+m+'.lean'
  provenance=commit or subprocess.check_output(['git','log','-1','--format=%H','--',':(top)'+source_path],cwd=root).decode().strip()
  frozen=subprocess.check_output(['git','show',provenance+':'+source_path],cwd=root)
  assert frozen==(base/'source'/(m+'.lean')).read_bytes(),(scope,m,provenance)
  binding.append(dict(scope=scope,module=m,source_commit=provenance,receipt=str(f),source_sha256=d['source_sha256'],olean_sha256=d['olean_sha256']))
verification['actual_compiled_input_binding']=binding
(root/'VERIFICATION.json').write_text(json.dumps(verification,indent=2)+'\n')
print(verification['all_owned'],len(final),'final ZERO-warning modules',verification['actual_supplier_edges'],'actual suppliers')
