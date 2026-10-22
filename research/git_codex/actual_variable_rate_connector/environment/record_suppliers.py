#!/usr/bin/env python3
"""Bind only the exact named read-only predecessor APIs actually selected."""
import json,pathlib,hashlib
r=pathlib.Path(__file__).resolve().parent.parent;base=r.parent/'actual_smooth_level_path'
sha=lambda p:hashlib.sha256(p.read_bytes()).hexdigest();d=json.loads((base/'environment/supplier_bindings.json').read_text());e=json.loads((r/'environment/environment.json').read_text());banks=[pathlib.Path(p)for p in e['LEAN_PATH'].split(':')]
for module in ['SmoothLevelTarget','SmoothLevelLocal','SmoothLevelReach','SmoothLevelActual','SmoothLevelMain']:
 src=base/'source'/(module+'.lean');obj=next(p/(module+'.olean')for p in banks if(p/(module+'.olean')).is_file());items=[]
 for p in sorted((base/'build').glob(module+'-*.json')):
  q=json.loads(p.read_text())
  if q.get('exit_code')==0 and q.get('source_sha256')==sha(src) and q.get('olean_sha256')==sha(obj):
   log=pathlib.Path(q['log_path']);items.append({'path':str(p),'sha256':sha(p),'format_has_object_hash':True,'format_has_log_hash':True,'format_has_snapshot':True,'log_path':str(log),'log_sha256_now':sha(log)})
 item={'module':module,'object':str(obj),'object_sha256':sha(obj),'source':str(src),'source_sha256':sha(src),'matching_actual_success_receipts':items}
 if not items:item['binding_limit']='Current source/object hashes recorded; no matching current selected-object success receipt was available.'
 d['suppliers'].append(item)
d['current_packet_policy']='No dependency rebuild or new overlay. Previous source-bound banks preserved read-only. DS179 and native scalar time-change proofs were checked and reused as source for the new real reciprocal integral plus smooth inverse, without assuming existing desired flows.'
(r/'environment/supplier_bindings.json').write_text(json.dumps(d,indent=2)+'\n');print('Selected named suppliers:',len(d['suppliers']))
