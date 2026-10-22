#!/usr/bin/env python3
"""Pin only the named direct proof suppliers; never traverse an import bank."""
import pathlib,json,hashlib,shutil
r=pathlib.Path(__file__).resolve().parent.parent
sha=lambda p:hashlib.sha256(p.read_bytes()).hexdigest()
paths=json.loads((r/'environment/environment.json').read_text())['LEAN_PATH'].split(':')
modules={
 'TransitionTarget':'actual native quotient definition and PatchDisk',
 'PointwiseTransition':'actualTransition, actualTransition_value',
 'NativeContinuity':'actualTransition_continuous',
 'InverseContinuity':'inverse_family_continuous',
 'TransitionFinal':'proved native transition',
 'SelectedTransitionConsumer':'SAME global replacement and retained tau',
 'WholeBoundaryIndexTarget':'literal planeOf',
 'WholeBoundaryIndexCore':'planeOf membership, center and small circle identities',
 'PositiveWholeReading':'mirroredReading_e1',
 'WholeBoundaryIndexFinal':'scalarInput_produced, explicit required source',
 'WholePatchTarget':'WholeCoordinates definition',
 'WholePatchMain':'named explicit globalReading construction',
 'WholePatchReading':'whole global reading kernel, surjectivity and continuity',
 'WholePatchQuotient':'global quotient, zero locus, center and section continuity',
 'WholePatchTransition':'actual transition and center identity',
 'WholePatchLoops':'actual local small-loop winding',
 'FlatScalar':'genuine crossing_parameter uniqueness',
 'ExcisionTakeoverTarget':'scalar input definition',
 'RectangleBasics':'closed actual rectangle',
 'RadialHomotopy':'scalarToFullTarget_holds radial excision',
 'ExcisionTakeoverConsumer':'expanded original radial parameter API',
 'RectangleRadialTarget':'original rectangle boundaryPoint formula',
 'RectangleGaugeCore':'genuine scalar supplier',
 'FramingNaturalityTarget':'actual determinant orientationSign and linearLoop',
 'ConjugateWinding':'conjugateLoop winding',
 'LinearWindingNaturality':'proved arbitrary real-linear winding naturality',
 'PrescribedRelativeEulerTarget':'SPECIFICATION ONLY: modelReading/modelIndex definitions; no Euler success consumed',
}
records=[]
for module,role in modules.items():
 obj=next(pathlib.Path(d)/(module+'.olean') for d in paths if (pathlib.Path(d)/(module+'.olean')).exists())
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
