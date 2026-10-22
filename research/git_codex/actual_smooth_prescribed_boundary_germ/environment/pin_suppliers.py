#!/usr/bin/env python3
"""Pin only the named direct proof suppliers; never traverse an import bank."""
import pathlib,json,hashlib,shutil
r=pathlib.Path(__file__).resolve().parent.parent
sha=lambda p:hashlib.sha256(p.read_bytes()).hexdigest()
paths=json.loads((r/'environment/environment.json').read_text())['LEAN_PATH'].split(':')
modules={'SmoothPrescribedGermTarget': 'UNCHANGED SPEC ONLY frozen target; full target not proved', 'PrescribedRelativeEulerTarget': 'SAME G/theta/InsertedDisk and literal prescription interface', 'ActualPatchNormalFrame': 'actual inverse-chart quarter-turn native corner columns', 'WholeBoundaryMain': 'zeroCornerNative/oneCornerNative actual two-variable origin', 'WholeBoundarySectionFinal': 'actualFrontierLift and both original physical branches', 'BoundaryEdgeCurves': 'literal old edgeCurve, clipping and original middleNative', 'BoundaryCutoff': 'actual min/max cornerCutoff', 'WholeBoundaryTarget': 'endpointRoom and original WholeBoundarySection', 'SourceCornerPullback': 'actual smooth source corner inverses on original image', 'CornerSourceCoordinates': 'actual sourceCornerHomeoZero/One', 'LensPatchGeometry': 'actual zero/one patch bounds', 'OpenEqOnTarget': 'same original W open patch identities', 'SameRichTarget': 'original B compact K/open equality germ', 'FittingTarget': 'actual insertion fitting and time geometry', 'PhysicalSourceGeometry': 'sealed prior original source support interface', 'NativeSphereTangentLift': 'same lowerNativeLift definition', 'ActualTubeNormalClass': 'actual upper tubeCoordinateLift definition', 'CanonicalSphereNormalSmooth': 'proved genuine canonicalNativeNormal_smooth', 'SameOriginalGamma': 'actual selected gamma smoothness', 'PrescribedNormalCompletion': 'actual moving-frame coefficient smoothness; no new first column chosen', 'SmoothCoordinatesConsumers': 'literal globalTrivialization_apply', 'RelativeSmoothApproximation': 'existing C1 approximation AVAILABLE BUT NOT APPLIED; missing middle/gluing germ remains'}
records=[]
for module,role in modules.items():
 supplier_paths=paths[1:]
 obj=(pathlib.Path('/Users/zeng/Lean4D-worktrees/codex-desk/research/git_codex/actual_zero_framing_next_spec/objects/SmoothPrescribedGermTarget.olean') if module=='SmoothPrescribedGermTarget' else next(pathlib.Path(d)/(module+'.olean') for d in supplier_paths if (pathlib.Path(d)/(module+'.olean')).exists()))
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
