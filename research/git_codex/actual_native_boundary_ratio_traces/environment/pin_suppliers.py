#!/usr/bin/env python3
"""Pin only the named direct proof suppliers; never traverse an import bank."""
import pathlib,json,hashlib,shutil
r=pathlib.Path(__file__).resolve().parent.parent
sha=lambda p:hashlib.sha256(p.read_bytes()).hexdigest()
paths=json.loads((r/'environment/environment.json').read_text())['LEAN_PATH'].split(':')
modules={'NativeRatioScalarConsumer': 'unchanged compiled conditional compatibility helper; no trace producer assumed', 'NativeRatioTraceTarget': 'BYTE-FOR-BYTE original frozen statements; SPEC only; own copy compiled before Core', 'BaselineReadingTarget': 'baselineBase, baselinePush, baselineValue definitions', 'BaselineGeometry': 'baseline point/chart formula only; no old range/nonzero proof duplicated', 'BaselineReadingCore': 'actual oldBaselineReading, continuity and nonzero producer', 'BaselineReadingConsumer': 'expanded literal baseline consumer', 'NativeBoundaryFinal': 'actual nativeBoundaryLaws_holds perimeter nonvanishing/index', 'TransitionTarget': 'actual PatchDisk/nativeValue definition', 'NativeContinuity': 'actual nativeValue_continuous', 'InsertionTarget': 'actual sourceMap/inverseSource definitions', 'SourceCore': 'true source inverse, homeomorphism and smoothness', 'DerivativeCore': 'genuine native_patch_derivative', 'FittingTarget': 'actual fittingData/source geometry', 'NativeLaws': 'patch_bottom and patch_germ', 'OriginalGermTarget': 'original open baseline germ laws', 'PrescribedRelativeEulerTarget': 'SPEC ONLY geometric G, insertedSigma, actual nativeReading and matching interface; no Euler target assumed', 'WholeBoundaryTarget': 'whole prescribed theta, sign_unit, literal lower/upper frontier', 'WholeBoundarySectionConsumers': 'circleFrontier/source disk comparison actual definitions', 'WholeBoundaryIntegerTarget': 'actual D.sigma_value and old whole-boundary data', 'IntegerFramingTarget': 'actual D.loop_value and real-linear global coordinates', 'LoopRatioTarget': 'DS213 DEFINITION loopQuotient only; no winding-difference producer used', 'ExcisionTakeoverTarget': 'existing scalar input and rectangle definitions', 'WholeBoundaryIndexCore': 'literal planeOf/rectangle membership', 'RectangleBasics': 'actual closed scalar rectangle', 'RibbonSourceCoordinates': 'actual lowerRibbonSource and edgeScale', 'OpenEqOnTarget': 'genuine edgeMiddleOpen fitting', 'WholeCollarTarget': 'actual BoundaryComparison branch equations', 'WhitneyCircleTarget': 'original circleTime parameter', 'BottomRatioTarget': 'unchanged scalar target', 'BottomRatioExcision': 'genuinely proved root bottomRatioExcisionTarget_holds'}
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
  if v.get('module')==module and v.get('exit_code')==0 and v.get('source_sha256')==sh and v.get('olean_sha256')==oh:matches.append((p,v))
 assert matches, (module,'no successful exact receipt',source,obj)
 receipt,v=max(matches,key=lambda x:x[1]['finished_at'])
 target=r/'references'/('supplier_'+module+'.lean.txt');target.write_bytes(source.read_bytes())
 rt=r/'references'/('supplier_'+module+'.receipt.json');rt.write_bytes(receipt.read_bytes())
 records.append(dict(module=module,role=role,source=str(source),source_sha256=sh,olean=str(obj),olean_sha256=oh,receipt=str(receipt),receipt_sha256=sha(receipt),source_snapshot=str(target),receipt_snapshot=str(rt)))
(r/'SUPPLIERS.json').write_text(json.dumps(records,indent=2)+'\n')
print('Exact direct source/object/successful receipt bindings:',len(records))
