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
 path='research/git_codex/actual_foot_source_circle_cutoff/source/'+m+'.lean'
 frozen=subprocess.check_output(['git','show',sha+':'+path],cwd=root)
 assert frozen==(root/'source'/(m+'.lean')).read_bytes(),m
providers=parent['LEAN_PATH'].split(':')
shadows=[m for m in manifest['modules'] if any((pathlib.Path(p)/(m+'.olean')).exists() for p in providers)]
assert not shadows,shadows
audit=(root/'build'/(manifest['audit']+'-'+pathlib.Path(final[-1]['receipt']).stem.rsplit('-',1)[1]+'.log')).read_text()
match=re.search(r'ALL (\d+) private (\d+) generated (\d+) CLOSURE (\d+) STD3',audit)
assert match
verification=dict(scope_status=manifest['status'],actual_foot_source_circle_cutoff_target_complete=True,
 all_owned='ALL'+match[1]+'/private'+match[2]+'/generated'+match[3]+'/closure'+match[4]+'/std3/no_missing_constants/no_unsafe',
 actual_supplier_edges=len(re.findall(r'^USES ',audit,re.M)),
 exact_frozen_targets_supplied=len(re.findall(r'^SUPPLIED ',audit,re.M)),
 frozen_target_sources_unchanged=True,final_modules=final,lean_version=lean_version,
 environment='Current root environment inherited at freeze; only unique own objects prefixed; all aliases/provider order preserved.',
 parent_environment_snapshot_sha256=hashof(parent_path),shadowed_modules=shadows,
 proof_modules_zero_warnings=True,independent_mathematical_review=False,
 original_poincare_proved=False,raw_freeze='4da3cded8',
 remaining='Open source caller W is an explicit input supplied by separate source-room author; root global embedding consumers remain open.')
assert verification['actual_supplier_edges']==manifest['required_supplier_count']
assert verification['exact_frozen_targets_supplied']==manifest['required_target_count']

annular=root.parent/'actual_foot_isotopy_annular_control'
binding=[]
for m in ['FootIsotopyAnnularTarget','FootIsotopyAnnularCore']:
 f=sorted((annular/'build').glob(m+'-*.json'))[-1]
 d=json.loads(f.read_text())
 assert d['exit_code']==0 and not d['watchdog_reason'],f
 assert hashof(annular/'source'/(m+'.lean'))==d['source_sha256']==d['source_sha256_after']
 assert hashof(pathlib.Path(d['olean_path']))==d['olean_sha256']
 assert hashof(pathlib.Path(d['log_path']))==d['log_sha256']
 assert 'warning:' not in pathlib.Path(d['log_path']).read_text()
 effective=next(pathlib.Path(p)/(m+'.olean') for p in current['LEAN_PATH'].split(':') if (pathlib.Path(p)/(m+'.olean')).exists())
 assert effective==pathlib.Path(d['olean_path'])
 frozen=subprocess.check_output(['git','show','7c5f5dd60:research/git_codex/actual_foot_isotopy_annular_control/source/'+m+'.lean'],cwd=root)
 assert frozen==(annular/'source'/(m+'.lean')).read_bytes()
 binding.append(dict(module=m,receipt=str(f),source_sha256=d['source_sha256'],olean_sha256=d['olean_sha256']))
verification['actual_annular_input_binding']=binding
(root/'VERIFICATION.json').write_text(json.dumps(verification,indent=2)+'\n')
print(verification['all_owned'],len(final),'final ZERO-warning modules',verification['actual_supplier_edges'],'actual suppliers')
