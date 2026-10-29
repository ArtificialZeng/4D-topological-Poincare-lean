#!/usr/bin/env python3
"""Verify accepted local source-bound receipts; no model call or rebuild."""
import hashlib,json,pathlib,re,subprocess
root=pathlib.Path(__file__).resolve().parent.parent
hashof=lambda p:hashlib.sha256(p.read_bytes()).hexdigest()
manifest=json.loads((root/'environment/gate_manifest.json').read_text())
modules=manifest['modules']
final=[]
config=root/'environment/environment.json'
for m in modules:
 candidates=sorted((root/'build').glob(m+'-*.json'))
 assert candidates,m
 f=candidates[-1];d=json.loads(f.read_text())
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
 assert not re.search(r'\berror:',log),m
 warnings=re.findall(r'warning: ([^\n]+)',log)
 assert not warnings,(m,warnings)
 assert 'sorryAx' not in log,m
 final.append(dict(module=m,receipt=str(f.relative_to(root)),exit_code=0,warnings=len(warnings),
  source_sha256=d['source_sha256']))
freezes=manifest['freezes']
for m,sha in freezes.items():
 path='research/git_codex/actual_k_isotopy_physical_assembly/source/'+m+'.lean'
 frozen=subprocess.check_output(['git','show',sha+':'+path],cwd=root)
 assert frozen==(root/'source'/(m+'.lean')).read_bytes(),m
parent=json.loads((root/'environment/parent_environment.json').read_text())
current=json.loads(config.read_text())
uniform=root.parent/'actual_uniform_zero_family_room'
assert current['LEAN_PATH']==str(root/'objects')+':'+str(uniform/'objects')+':'+parent['LEAN_PATH']
providers=[str(uniform/'objects')]+parent['LEAN_PATH'].split(':')
shadows=[m for m in modules if any((pathlib.Path(p)/(m+'.olean')).exists() for p in providers)]
assert not shadows,shadows
audit=(root/'build'/pathlib.Path(final[-1]['receipt']).with_suffix('.log').name).read_text()
match=re.search(r'ALL (\d+) private (\d+) generated (\d+) CLOSURE (\d+) STD3',audit)
assert match,audit[-1000:]
verification=dict(scope_status=manifest['status'],conditional_physical_assembly_target_complete=manifest['required_target_count']==1,all_owned='ALL'+match[1]+'/private'+match[2]+'/generated'+match[3]+
 '/closure'+match[4]+'/std3/no_missing_constants/no_unsafe',
 actual_supplier_edges=len(re.findall(r'^USES ',audit,re.M)),
 exact_frozen_targets_supplied=len(re.findall(r'^SUPPLIED ',audit,re.M)),
 frozen_target_sources_unchanged=True,final_modules=final,
 environment='Inherited parent provider order unchanged; own unique objects and explicitly recorded compiled uniform-room provider prefixed; no aliases changed.',
 shadowed_modules=shadows,
 raw_style_warnings_retained=0,proof_modules_zero_warnings=True,
 independent_mathematical_review=False,original_poincare_proved=False)
assert verification['actual_supplier_edges']==manifest['required_supplier_count']
assert verification['exact_frozen_targets_supplied']==manifest['required_target_count']

input_path='research/git_codex/actual_original_full_foot_product_isotopy/source/FootIsotopyTarget.lean'
input_source=root.parent/'actual_original_full_foot_product_isotopy/source/FootIsotopyTarget.lean'
frozen_input=subprocess.check_output(['git','show','358bfbc85:'+input_path],cwd=root)
assert frozen_input==input_source.read_bytes()
parent_receipt=json.loads((root.parent/'actual_original_full_foot_product_isotopy/build/FootIsotopyTarget-001.json').read_text())
assert parent_receipt['exit_code']==0
assert hashof(input_source)==parent_receipt['source_sha256']==parent_receipt['source_sha256_after']
assert hashof(pathlib.Path(parent_receipt['olean_path']))==parent_receipt['olean_sha256']
verification['input_freeze']='358bfbc85'
verification['input_source_sha256']=hashof(input_source)
verification['raw_freeze']='a21232713'
verification['remaining_input']='Literal native kIsotopy smooth/zero/invertible/horizontal/endpoints remain explicit inputs, supplied separately by native zero-jet producer.'
verification['additional_compiled_dependency']='actual_uniform_zero_family_room objects from912a2fb1b, uniquely prefixed before unchanged parent provider order.'
uniform_inputs=[]
for m in ['ZeroFamilyRoomTarget','ZeroFamilyJetCore','ZeroFamilyRoomCore','AuditZeroFamilyRoom']:
 f=sorted((uniform/'build').glob(m+'-*.json'))[-1]
 d=json.loads(f.read_text())
 assert d['exit_code']==0 and not d['watchdog_reason'],f
 assert hashof(uniform/'source'/(m+'.lean'))==d['source_sha256']==d['source_sha256_after']
 assert hashof(pathlib.Path(d['olean_path']))==d['olean_sha256']
 assert hashof(pathlib.Path(d['log_path']))==d['log_sha256']
 assert 'warning:' not in pathlib.Path(d['log_path']).read_text()
 frozen=subprocess.check_output(['git','show','912a2fb1b:research/git_codex/actual_uniform_zero_family_room/source/'+m+'.lean'],cwd=root)
 assert frozen==(uniform/'source'/(m+'.lean')).read_bytes()
 uniform_inputs.append(dict(module=m,receipt=str(f),source_sha256=d['source_sha256'],olean_sha256=d['olean_sha256']))
verification['compiled_uniform_dependency_binding']=uniform_inputs
(root/'VERIFICATION.json').write_text(json.dumps(verification,indent=2)+'\n')
print(verification['all_owned'],len(final),'final ZERO-warning modules',verification['actual_supplier_edges'],'actual suppliers')
