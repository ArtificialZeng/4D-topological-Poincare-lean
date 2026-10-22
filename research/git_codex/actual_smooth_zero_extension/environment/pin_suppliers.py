#!/usr/bin/env python3
"""Pin only the named direct proof suppliers; never traverse an import bank."""
import pathlib,json,hashlib,shutil
r=pathlib.Path(__file__).resolve().parent.parent
sha=lambda p:hashlib.sha256(p.read_bytes()).hexdigest()
paths=json.loads((r/'environment/environment.json').read_text())['LEAN_PATH'].split(':')
modules={'ActualIntegerFraming': 'sealed actual_extension_iff_integer_zero USED to derive continuous full-disk extension', 'IntegerFramingTarget': 'genuine ActualIntegerFramingData and integer loop interface', 'WhitneyBoundaryFrameTarget': 'actual HasNonzeroExtension definition and prescribed boundary section', 'WholeBoundaryParameter': 'circleFrontier_surjective for EVERY original physical frontier point', 'WholeBoundarySectionConsumers': 'SAME original sameSourceDiskHomeo and circleFrontier; no smoothness assumed', 'PrescribedNormalCompletion': 'actual SAME moving originalCoefficient smoothness and literal room value', 'NativeCoefficientReconstruction': 'SAME actual native frame smooth reconstruction and exact coordinate value', 'ActualSmoothBoundaryGerm': 'sealed genuine coefficient_segment_nonzero margin proof; completed prior ambient germ API', 'ActualContinuousExtension': 'actual physical frontier closed embedding', 'ActualCoefficientMargin': 'actual compact physical frontier', 'RelativeSmoothApproximation': 'APPLIED after proved continuous collar adjustment; exact CLOSED collar retained', 'SmoothCoordinatesConsumers': 'literal actual globalTrivialization_apply', 'SmoothCoordinatesTarget': 'SAME given actual smooth coordinates and regular room'}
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
