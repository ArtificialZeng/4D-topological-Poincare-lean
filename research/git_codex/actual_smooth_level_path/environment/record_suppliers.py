#!/usr/bin/env python3
import json,pathlib,hashlib
r=pathlib.Path(__file__).resolve().parent.parent;base=r.parent/'actual_level_path_monotone_connector';sha=lambda p:hashlib.sha256(p.read_bytes()).hexdigest();d=json.loads((base/'environment/supplier_bindings.json').read_text());e=json.loads((r/'environment/environment.json').read_text());banks=[pathlib.Path(p)for p in e['LEAN_PATH'].split(':')]
entries=[]
for module in ['LevelPathTarget','LevelPathArc','LevelPathConnector','LevelPathPlacement','LevelPathMain']:entries.append((module,base/'source'/(module+'.lean'),base/'build',module))
for module,scope in [('ActualFullLevelSmoothStructure','actual_regular_middle_level_smooth'),('ActualFullLevelSmoothFactor','actual_regular_middle_level_smooth_factor')]:
 prior=base.parent/scope;entries.append((module,prior/(module+'.lean'),prior/'build',module))
dg=pathlib.Path('/Users/zeng/.codex/.chatgpt-projects/g-p-6ad1415d97d4819196422fe58fd19182/stable435/differential-geometry')
for m in ['Regularity','Reparametrization']:
 module='DifferentialGeometry.Topology.Manifold.Path.'+m;entries.append((module,dg/pathlib.Path(*module.split('.')).with_suffix('.lean'),r/'build','ReusePath'+m))
for module,src,build,pattern in entries:
 rel=pathlib.Path(*module.split('.')).with_suffix('.olean');obj=next(p/rel for p in banks if(p/rel).is_file());items=[]
 for p in sorted(build.glob(pattern+'-*.json')):
  q=json.loads(p.read_text())
  if q.get('exit_code')==0 and q.get('source_sha256')==sha(src) and ('olean_sha256'not in q or q['olean_sha256']==sha(obj)):
   entry={'path':str(p),'sha256':sha(p),'format_has_object_hash':'olean_sha256'in q,'format_has_log_hash':'log_sha256'in q,'format_has_snapshot':'source_snapshot_sha256'in q}
   candidates=[pathlib.Path(q['log_path'])]if'log_path'in q else[p.with_suffix('.txt'),p.with_suffix('.log')]
   log=next((v for v in candidates if v.is_file()),None)
   if log is not None:entry.update(log_path=str(log),log_sha256_now=sha(log))
   else:entry['historical_log_limit']='No matching historical log was available at the named receipt paths; no historical hash invented.'
   items.append(entry)
 item={'module':module,'object':str(obj),'object_sha256':sha(obj),'source':str(src),'source_sha256':sha(src),'matching_actual_success_receipts':items}
 if not items:item['binding_limit']='Current source and selected object hashes recorded; no matching current-source/selected-object success receipt was available. No unchanged predecessor rebuild.'
 d['suppliers'].append(item)
d['new_required_reuse_note']='Only the two named unchanged sitting-instant APIs were uncached and compiled under official435 inside this scope. Exact current source snapshots/logs/object hashes preserved. Existing selected DifferentialGeometry namespace bank is forwarded read-only at three ancestors; see supplier_overlay.json.'
(r/'environment/supplier_bindings.json').write_text(json.dumps(d,indent=2)+'\n');print('Selected named bindings:',len(d['suppliers']));print([(i['module'],len(i['matching_actual_success_receipts']))for i in d['suppliers'][-9:]])
