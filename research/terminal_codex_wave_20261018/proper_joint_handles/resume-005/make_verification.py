from pathlib import Path
import json
R=Path(__file__).resolve().parent;W=R.parent
names=['NativeHalfspaceCoordinates','NativeChartExtension','NativeCoordinateCurves','CappedCoordinateTangency','CappedAmbientExtension','AmbientHalfspaceInvariance','NativeCoordinateTransport','CappedAmbientLocalFlow','CappedBoundaryLocalFlow','NativeInteriorLocalFlow','CappedUniformLocalFlow','NativeUniformTime','CappedNativeCompleteness','NativeCompleteSlabDynamics','ActualNativeCompleteDynamics']
refs=list(json.loads((R/'reference-order.json').read_text()))
(R/'source-order.json').write_text(json.dumps(names,indent=2)+'\n')
a=(W/'resume-004/NativeDynamicsAxiomAudit.lean').read_text().replace('import ActualNativeLocalDynamics','import ActualNativeCompleteDynamics')
a=a.replace('`NativeFlowUniqueness, `NativeEndFlow, `CappedNativeLocalFlow, `CappedNativeInvariance, `CappedNativeEndDependence, `NativeSlabDynamics, `ActualNativeLocalDynamics',', '.join('`'+n for n in names+refs))
a=a.replace('  let targets : Array Name :=','  for m in env.header.moduleNames do\n    let path ← findOLean m\n    liftIO <| IO.println s!"LOADER\\t{m}\\t{path}"\n  let targets : Array Name :=')
(R/'NativeBoundaryFlowAxiomAudit.lean').write_text(a)
a=(W/'resume-004/NativeDynamicsAuditCheck.lean').read_text().replace('NativeDynamicsAxiomAudit','NativeBoundaryFlowAxiomAudit')
(R/'NativeBoundaryFlowAuditCheck.lean').write_text(a)
