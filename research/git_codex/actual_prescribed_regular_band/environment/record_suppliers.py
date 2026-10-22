#!/usr/bin/env python3
"""Bind only named reused APIs; no dependency build or foreign write."""
import hashlib,json,pathlib
root=pathlib.Path(__file__).resolve().parent.parent
sha=lambda p:hashlib.sha256(p.read_bytes()).hexdigest()
read=lambda p:json.loads(p.read_text())
prior=root.parent/'actual_variable_rate_connector/environment/supplier_bindings.json'
b=read(prior)
env=read(root/'environment/environment.json')
paths=[pathlib.Path(p) for p in env['LEAN_PATH'].split(':')]
add={
 'ActualStaticSlabField':root.parent/'actual_native_regular_slab_products/ActualStaticSlabField.lean',
 'ActualSmoothLevelTransport':root.parent/'actual_regular_level_smooth_transport/ActualSmoothLevelTransport.lean',
 'VariableRateSpeedTarget':root.parent/'actual_variable_rate_connector/source/VariableRateSpeedTarget.lean',
 'VariableRateProfile':root.parent/'actual_variable_rate_connector/source/VariableRateProfile.lean',
 'VariableRateSpeedConsumers':root.parent/'actual_variable_rate_connector/source/VariableRateSpeedConsumers.lean'}
by={s['module']:s for s in b['suppliers']}
for module,source in add.items():
 obj=next(p/(module+'.olean') for p in paths if (p/(module+'.olean')).is_file())
 scope=source.parent.parent if source.parent.name=='source' else source.parent
 matches=[]
 for p in sorted((scope/'build').glob(module+'-*.json')):
  d=read(p)
  if d.get('exit_code')==0 and d.get('source_sha256')==sha(source):
   if d.get('olean_sha256') and d['olean_sha256']!=sha(obj):continue
   lp=pathlib.Path(d.get('log_path',str(p.with_suffix('.log'))))
   if not lp.exists():lp=p.with_suffix('.txt')
   assert lp.is_file(),lp
   matches.append({'path':str(p),'sha256':sha(p),'format_has_object_hash':'olean_sha256' in d,
    'format_has_log_hash':'log_sha256' in d,'format_has_snapshot':'source_snapshot' in d,
    'log_path':str(lp),'log_sha256_now':sha(lp)})
 assert matches,(module,source,obj)
 by[module]={'module':module,'source':str(source),'source_sha256':sha(source),
  'object':str(obj),'object_sha256':sha(obj),'matching_actual_success_receipts':matches}
out={'kind':'named_actual_source_and_selected_object_bindings',
 'suppliers':list(by.values()),'schema_note':b['schema_note'],
 'inherited_bindings':{'path':str(prior),'sha256':sha(prior)},
 'current_packet_policy':'No unchanged dependency rebuild, no new namespace overlay; inherited named bindings remain explicit, including legacy limits.',
 'prior_host_commit_user_reported':'e1b16f328f5969e8a1902560ab702d50397bbb7d','commit_sha':None}
(root/'environment/supplier_bindings.json').write_text(json.dumps(out,indent=2)+'\n')
print('Bound named suppliers:',len(out['suppliers']))
