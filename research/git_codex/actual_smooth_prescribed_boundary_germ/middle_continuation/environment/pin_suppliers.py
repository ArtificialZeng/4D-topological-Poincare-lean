#!/usr/bin/env python3
"""Pin only the named direct proof suppliers; never traverse an import bank."""
import pathlib,json,hashlib,shutil
r=pathlib.Path(__file__).resolve().parent.parent
sha=lambda p:hashlib.sha256(p.read_bytes()).hexdigest()
paths=json.loads((r/'environment/environment.json').read_text())['LEAN_PATH'].split(':')
modules={'MiddleGermNextTarget': 'FROZEN RAW SPEC; now all three original consumers proved locally', 'SmoothNativeQuotient': 'actual nativeQuotient_contMDiff through genuine native pullback', 'SmoothNativeTarget': 'actual native pullback bundle structures', 'SmoothCoordinatesMain': 'actual native section restriction smoothness', 'SmoothCoordinatesTarget': 'SAME supplied smooth normal coordinate data', 'SmoothCoordinatesConsumers': 'literal globalTrivialization_apply', 'PrescribedNormalCompletion': 'actual originalCoefficient definition and native quotient coefficient interface', 'RelativeSmoothApproximation': 'APPLIED to produced all-anchor germ, continuous extension, actual margin', 'WholeBoundarySectionFinal': 'genuine beta_edge_value at original physical edge', 'BoundaryEdgeCurves': 'same original native middle curves', 'PrescribedRelativeEulerTarget': 'SAME G.boundary_value and actual original transported prescription'}
records=[]
for module,role in modules.items():
 supplier_paths=paths[2:]
 obj=(pathlib.Path('/Users/zeng/Lean4D-worktrees/codex-desk/research/git_codex/actual_middle_germ_next_spec/objects/MiddleGermNextTarget.olean') if module=='MiddleGermNextTarget' else next(pathlib.Path(d)/(module+'.olean') for d in supplier_paths if (pathlib.Path(d)/(module+'.olean')).exists()))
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
