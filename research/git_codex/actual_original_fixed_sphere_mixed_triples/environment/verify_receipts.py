#!/usr/bin/env python3
"""Verify accepted local source-bound receipts; no model call or rebuild."""
import hashlib,json,pathlib,re,subprocess
root=pathlib.Path(__file__).resolve().parent.parent
hashof=lambda p:hashlib.sha256(p.read_bytes()).hexdigest()
modules=['ExactRadiusSphereTarget','ExactRadiusSphereCore','ControlledMixedTripleTarget',
 'ControlledMixedTripleCore','FixedSphereCollaredTarget','FixedSphereCollaredCore',
 'OriginalMixedTripleCapTarget','OriginalMixedTripleCapCore','OriginalMixedTripleCapMain',
 'OriginalMixedTripleCapForget','AuditOriginalMixedTriples']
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
 assert not re.search(r'\b(warning|error):',log),m
 assert 'sorryAx' not in log,m
 final.append(dict(module=m,receipt=str(f.relative_to(root)),exit_code=0,warnings=0,
  source_sha256=d['source_sha256']))
freezes={'ExactRadiusSphereTarget':'e789cbb23','ControlledMixedTripleTarget':'28ddf8ec8',
 'FixedSphereCollaredTarget':'fa39ed75a','OriginalMixedTripleCapTarget':'cd3d28769'}
for m,sha in freezes.items():
 path='research/git_codex/actual_original_fixed_sphere_mixed_triples/source/'+m+'.lean'
 frozen=subprocess.check_output(['git','show',sha+':'+path],cwd=root)
 assert frozen==(root/'source'/(m+'.lean')).read_bytes(),m
parent=json.loads((root.parent/'actual_original_mixed_transversality/environment/environment.json').read_text())
current=json.loads(config.read_text())
assert current['LEAN_PATH']==str(root/'objects')+':'+parent['LEAN_PATH']
providers=parent['LEAN_PATH'].split(':')
shadows=[m for m in modules if any((pathlib.Path(p)/(m+'.olean')).exists() for p in providers)]
assert not shadows,shadows
audit=(root/'build'/pathlib.Path(final[-1]['receipt']).with_suffix('.log').name).read_text()
match=re.search(r'ALL (\d+) private (\d+) generated (\d+) CLOSURE (\d+) STD3',audit)
assert match,audit[-1000:]
verification=dict(all_owned='ALL'+match[1]+'/private'+match[2]+'/generated'+match[3]+
 '/closure'+match[4]+'/std3/no_missing_constants/no_unsafe',
 actual_supplier_edges=len(re.findall(r'^USES ',audit,re.M)),
 exact_frozen_targets_supplied=len(re.findall(r'^SUPPLIED ',audit,re.M)),
 frozen_target_sources_unchanged=True,final_modules=final,
 environment='Validated parent path unchanged; own unique modules prefixed only; no new alias/provider substitution.',
 shadowed_modules=shadows,independent_mathematical_review=False,original_poincare_proved=False)
assert verification['actual_supplier_edges']==10
assert verification['exact_frozen_targets_supplied']==5
(root/'VERIFICATION.json').write_text(json.dumps(verification,indent=2)+'\n')
print(verification['all_owned'],len(final),'final clean modules',verification['actual_supplier_edges'],'actual suppliers')
