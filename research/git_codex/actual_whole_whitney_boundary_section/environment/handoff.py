from pathlib import Path
import datetime,hashlib,json,re
r=Path(__file__).resolve().parent.parent
sha=lambda p:hashlib.sha256(p.read_bytes()).hexdigest()
cp=r/'CHECKPOINT02.json';j=json.loads(cp.read_text());count=j['gate_count'];gate=Path(j['gate']);receipt=json.loads(gate.read_text());log=Path(receipt['log_path']).read_text()
assert f'COUNT\t{count}' in log
f=json.loads((r/'TARGET_FREEZE.json').read_text());assert sha(r/'source/WholeBoundaryTarget.lean')==f['sha256']
api=['WholeBoundarySectionFinal','WholeBoundarySectionConsumers','BoundaryEdgeCurves','BoundaryVertexNonzero']
bind=[]
for m in api:
 choices=[]
 for p in (r/'build').glob(m+'-*.json'):
  a=json.loads(p.read_text())
  if a['exit_code']==0 and a['source_sha256']==sha(r/'source'/(m+'.lean')):choices.append((p,a))
 p,a=max(choices,key=lambda x:int(x[0].stem.rsplit('-',1)[1]));assert sha(Path(a['olean_path']))==a['olean_sha256']
 bind.append(dict(module=m,source_sha256=a['source_sha256'],receipt=str(p),receipt_sha256=sha(p),object_sha256=a['olean_sha256']))
claims=['actualWholeBoundarySectionTarget_holds : actualWholeBoundarySectionTarget, exact unchanged frozen full conditional target, not merely its definition.','Actual native continuous whole-boundary lift on the SAME beta, canonical quotient topology, all points nonzero including both original vertices, exact retained lower/upper middle prescriptions.','Actual prescribed ActualBoundarySection through SAME retained e and literal planeCoordinates source homeomorphism.','Expanded original A/D consumer retaining SAME E/W/e/F/N/beta and all ten protected OPEN native comparisons; explicit forward-normal determinant product remains a visible premise.']
residual=['Bridge from original oriented opposite intersection signs to explicit actual forward determinant compatibility is open. TubeArcData alone does not include opposite signs.','This prescribed theta has an actual integer obstruction expressible by the sealed prior module; its value/vanishing is not proved.','Prescribed extension, actual geometric boundary twist, embedded Whitney/DET, cancellation/proper-product and full original topological Poincare remain open.']
interface={'checkpoint':str(cp),'checkpoint_sha256':sha(cp),'status':'EXACT_FROZEN_FULL_CONDITIONAL_TARGET_AUTHOR_PASS','gate_count':count,'gate':str(gate),'gate_sha256':sha(gate),'api':bind,'claims':claims,'residual':residual}
(r/'CP2_INTERFACE.json').write_text(json.dumps(interface,indent=2)+'\n')
rows=[json.loads(p.read_text()) for p in (r/'build').glob('*.json')]
fails=sum(a['exit_code']!=0 for a in rows);kills=sum(bool(a['watchdog_reason']) for a in rows);drifts=sum(any(a[k]!=a[k+'_after'] for k in ['source_sha256','environment_sha256','wrapper_sha256']) for a in rows)
text=f'''# Actual whole Whitney boundary section — author proof packet

Exact frozen conditional full target **proved**. This is the local same-object boundary-section theorem, not zero framing obstruction, DET, cancellation or Poincare.

Contract: user-supplied `f78731f5d`; same-scope continuation `60216086c6`. No Git/reference lookup, models, push, other-author writes or predecessor rewrites were used.

## Exact result

`Poincare4D.ActualWholeWhitneyBoundarySection.actualWholeBoundarySectionTarget_holds` has type `actualWholeBoundarySectionTarget`, with the original Target bytes unchanged (SHA256 `{f['sha256']}`). Its sole new sign input is `EndpointCompatibility E`, the explicit product of actual two-corner determinant ratios at specified physical near-endpoint midpoint times. `endpointCompatibility_iff_forward_product` proves equivalence to negative product of actual FORWARD-normal determinant numerators. Neither transversality nor rank supplies this sign premise.

The constructed section retains the actual chosen E/W/beta and actual source planeCoordinates. Original corner column ONE is used near both ends. A SINGLE sign is chosen for the SAME canonical first-sheet lower field. The lower blends stay in the actual positive scalar cone, and the upper blends use the genuine original quarter-turn field. Source-only continuous cutoffs splice these into tangent-bundle-valued edge curves. Both edge curves have the SAME old native corner value at each vertex.

Actual prescribed mixed-patch rank gives nonzero coordinate velocities and therefore the actual old column-one quotient basis; this proves vertex nonvanishing without inferring a sign. Local genuine smooth source coordinates and beta's proved protected OPEN germ transport those exact image subspaces. The two curves paste over the entire literal lens frontier. Their base projection is proved equal to SAME beta(frontierBase p), giving the actual native lift. Canonical native pullback/coinduced quotient topology gives its continuous actual normal section. Both retained middle prescriptions are exact quotient equalities.

`Poincare4D.ActualWholeWhitneyBoundarySection.same_beta_whole_section_consumer` carries this section through SAME retained e via the literal real-linear planeCoordinates homeomorphism into `ActualBoundarySection B.beta complexLens (sameSourceDiskHomeo e)`. `original_actual_whole_boundary_section` is the expanded original A/D consumer: same gammaL/gammaR/E/W/e/F/N/beta, finite/generic/boundary-clean packet and ten native OPEN comparisons retained, remaining determinant compatibility explicitly conditional.

## Proof receipts and safety

- CP1: [CHECKPOINT01.json](CHECKPOINT01.json), ALL60 local sign/blend/transport prerequisite checkpoint; its immutable sources remain unchanged.
- Full CP2: [CHECKPOINT02.json](CHECKPOINT02.json), **ALL{count}** owned declarations, including private/generated, std3 (`propext`, `Classical.choice`, `Quot.sound`) and safety gate. [CP2_INTERFACE.json](CP2_INTERFACE.json) binds the final exact APIs.
- Full target: [WholeBoundarySectionFinal-004.json](build/WholeBoundarySectionFinal-004.json).
- Same-E and expanded original consumers: [WholeBoundarySectionConsumers-003.json](build/WholeBoundarySectionConsumers-003.json).
- Gate: [{gate.name}](build/{gate.name}). Audit includes an independent exact old Target type consumer, not just printing its Prop.
- 12 mathematical modules plus Audit/Probe; official Lean **4.35.0** through the scope wrapper, 240-second/5-GiB per-build watchdog, 8,000,000 heartbeat cap. No supplier bank rebuild.
- {len(rows)} Lean attempts, {fails} nonzero exits, {kills} self-watchdog terminations, {drifts} in-run source/environment/wrapper drifts. Every failed source snapshot and log is preserved. All selected final module logs have zero warnings.
- One earlier external bounded session expiry is documented by the continuation. Audit002 has exit 0 but its saved stream contains one AUDIT line and no COUNT; it is preserved as incomplete evidence, never counted as an ALL gate. The complete final gate above replaces it. The failed capture is recorded in `evidence/checkpoint02-attempt-001.json`. A mistyped shell path is separately preserved in `evidence/shell-attempt-001.json`.
- [SUPPLIER_PINS.json](SUPPLIER_PINS.json) binds 13 named read-only API sources, first-resolution objects, actual successful receipts and captured logs. The original nine-entry CP1 pin file is preserved separately. All archived wrappers/configurations are kept.

## Remaining DAG

1. Original oriented opposite-intersection-sign pairing → actual forward-normal determinant compatibility: **OPEN**. Existing local intersection-sign computations do not identify this global forward determinant automatically; original TubeArcData has transversality, not the needed opposite signs.
2. With that explicit compatibility → actual prescribed whole theta on SAME beta and SAME source/E: **PROVED here**.
3. Theta's integer framing obstruction → prove its value or vanishing: **OPEN**. The sealed prior integer module now has a genuine prescribed sigma to consume; free normal-bundle triviality does not prove its winding zero.
4. Actual prescribed extension / geometric boundary twist, framed embedded Whitney/DET, cancellation, proper-product and original topological Poincare: **OPEN**.

Freedman printed page437, lines3322–3354, is captured in `evidence/FREEDMAN1982_437.txt`; the source separates the opposite-sign boundary-section issue from the extension/framing obstruction. No claim here conflates these.

[VERIFICATION.json](VERIFICATION.json) and [MANIFEST.json](MANIFEST.json) are the final source/receipt inventory. Author compilation is not a coordinator commit or a claim that the original theorem is complete.
'''
(r/'REPORT.md').write_text(text)
print('CP2 interface/report written',count,'declarations')
