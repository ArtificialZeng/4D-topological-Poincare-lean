#!/usr/bin/env python3
"""Pin only the named direct proof suppliers; never traverse an import bank."""
import pathlib,json,hashlib,shutil
r=pathlib.Path(__file__).resolve().parent.parent
sha=lambda p:hashlib.sha256(p.read_bytes()).hexdigest()
paths=json.loads((r/'environment/environment.json').read_text())['LEAN_PATH'].split(':')
modules={'PureMarkedCutNextTarget': 'UNCHANGED frozen original specification; all labels, values and explicit footprint retained', 'InteriorHoleRadiiTarget': 'original fixed interiorHoleRadii formula, not rederived', 'InteriorHoleRadiiCore': 'actual strict radius positivity/cross/interior inequalities CONSUMED', 'InteriorHoleRadiiConsumer': 'expanded proved strict radius supplier CONSUMED', 'ExplicitIncomingAtlasTarget': 'FIXED footprint definition only; no live incoming atlas claim', 'InteriorMarkedLineTarget': 'exact signed original inner-torus line contract', 'InteriorLine': 'sealed interiorChildLineNullity_holds and actual toSa geometry CONSUMED', 'SeamNullity': 'actual pushOffInterior_holds for strict source/normal points', 'PushoffDisk': 'original fields, signed angular formulas, source closed cover and boundary homotopy; opaque old fillings NOT retyped', 'LongitudeNull': 'original longitudeAt/ascentTime and literal SDR range/endpoint APIs', 'TubeMeridian': 'actual track_props supporting parent interiors'}
records=[]
for module,role in modules.items():
 supplier_paths=paths[1:]
 obj=next(pathlib.Path(d)/(module+'.olean') for d in supplier_paths if (pathlib.Path(d)/(module+'.olean')).exists())
 base=obj.parent.parent
 source=next(p for p in [base/'source'/(module+'.lean'),base/(module+'.lean')] if p.exists())
 sh=sha(source);oh=sha(obj);matches=[]
 for p in (base/'build').glob('*.json'):
  try:v=json.loads(p.read_text())
  except (ValueError,OSError):continue
  if v.get('module',pathlib.Path(v.get('source','')).stem)==module and v.get('exit_code')==0 and v.get('source_sha256')==sh and v.get('olean_sha256')==oh:matches.append((p,v))
 assert matches, (module,'no successful exact receipt',source,obj)
 receipt,v=max(matches,key=lambda x:x[1]['finished_at'])
 target=r/'references'/('supplier_'+module+'.lean.txt');target.write_bytes(source.read_bytes())
 rt=r/'references'/('supplier_'+module+'.receipt.json');rt.write_bytes(receipt.read_bytes())
 lp=pathlib.Path(v.get('log_path',v.get('log')));assert sha(lp)==v['log_sha256'];ls=r/'references'/('supplier_'+module+'.log');ls.write_bytes(lp.read_bytes())
 records.append(dict(log=str(lp),log_sha256=sha(lp),log_snapshot=str(ls),module=module,role=role,source=str(source),source_sha256=sh,olean=str(obj),olean_sha256=oh,receipt=str(receipt),receipt_sha256=sha(receipt),source_snapshot=str(target),receipt_snapshot=str(rt)))
(r/'SUPPLIERS.json').write_text(json.dumps(records,indent=2)+'\n')
print('Exact direct source/object/successful receipt bindings:',len(records))
