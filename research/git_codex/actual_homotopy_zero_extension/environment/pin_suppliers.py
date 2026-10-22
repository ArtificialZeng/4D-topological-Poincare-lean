#!/usr/bin/env python3
"""Pin only the named direct proof suppliers; never traverse an import bank."""
import pathlib,json,hashlib,shutil
r=pathlib.Path(__file__).resolve().parent.parent
sha=lambda p:hashlib.sha256(p.read_bytes()).hexdigest()
paths=json.loads((r/'environment/environment.json').read_text())['LEAN_PATH'].split(':')
modules={'ActualSmoothZeroExtension': 'APPLIED unchanged exact-boundary smooth full-lens extension after new zero is DERIVED', 'SmoothZeroExtensionTarget': 'sealed exact-boundary predecessor raw interface', 'PuncturedWinding': 'genuine integerLoopTarget_holds and integerWinding_null_iff, actually used', 'IntegerFramingTarget': 'actual original integer data and true loop/winding types', 'BoundaryExtension': 'genuine nonzero extension/nullhomotopy equivalence in SAME supplied coordinates', 'WhitneyBoundaryFrameTarget': 'actual boundary section and HasNonzeroExtension definitions', 'WholeBoundarySectionConsumers': 'SAME physical circleFrontier and sameSourceDiskHomeo, continuous only', 'ActualSmoothBoundaryGerm': 'actual previous smooth native germ/homotopy producer CONSUMED in original-G consumer', 'PrescribedRelativeEulerTarget': 'literal original insertedSigma and transported prescription', 'SmoothCoordinatesTarget': 'SAME original smooth coordinates retained in new actual integer data'}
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
