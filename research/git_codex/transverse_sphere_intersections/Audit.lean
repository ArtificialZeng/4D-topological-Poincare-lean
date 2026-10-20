import ActualBandSphereMeetings
import Lean

open Lean Elab Command in
run_cmd do
  let env := (← getEnv).setExporting false
  let targets : Array Name := #[`SmoothLocalInjectivity, `CompactParameterMeetings,
    `ActualChartDerivatives, `CoordinateSphereDerivatives, `NormedInverseDerivative,
    `LocalParameterMeetings, `TransverseLocalMeetings, `FiniteTransverseSphereIntersections,
    `ActualBandSphereMeetings]
  let externalTargets : Array Name := #[`PairedDerivativeEquiv]
  let moduleNames := env.header.moduleNames
  let allowed : Array Name := #[`propext, `Classical.choice, `Quot.sound]
  let mut count : Nat := 0
  let mut externalCount : Nat := 0
  let mut seen : Array Name := #[]
  for (n,ci) in env.constants.toList do
    if let some idx := env.getModuleIdxFor? n then
      let m := moduleNames[idx.toNat]!
      if targets.contains m || externalTargets.contains m then
        let axs ← collectAxioms n
        unless axs.all allowed.contains do throwError "Nonstandard axioms for {n}: {axs}"
        if ci.isUnsafe || ci.isPartial || (Lean.Compiler.getImplementedBy? env n).isSome then
          throwError "Unsafe/partial/implementedBy declaration: {n}"
        if ci.isAxiom then throwError "Unexpected mathematical axiom: {n}"
        if targets.contains m then count := count+1 else externalCount := externalCount+1
        unless seen.contains m do seen := seen.push m
        liftIO <| IO.println s!"AUDIT\t{m}\t{n}\t{isPrivateName n}\t{n.isInternalDetail}\t{axs}"
  unless (targets++externalTargets).all seen.contains do throwError "Missing audited module"
  if count==0 then throwError "No owned mathematics"
  liftIO <| IO.println s!"COUNT_OWNED\t{count}"
  liftIO <| IO.println s!"COUNT_EXTERNAL_DS089\t{externalCount}"

#check @Poincare4D.TransverseSphereIntersections.MeetTransverseAt
#check @Poincare4D.TransverseSphereIntersections.local_unique_transverse_meeting
#check @Poincare4D.TransverseSphereIntersections.finite_transverse_parameter_meetings
#check @Poincare4D.TransverseSphereIntersections.finite_transverse_interior_sphere_meetings
#check @Poincare4D.TransverseSphereIntersections.actual_band_belt_attaching_meetings_finite
#print axioms Poincare4D.TransverseSphereIntersections.locally_injective_of_actual_derivative
#print axioms Poincare4D.TransverseSphereIntersections.meetingDifference_derivative_invertible
#print axioms Poincare4D.TransverseSphereIntersections.local_unique_transverse_meeting
#print axioms Poincare4D.TransverseSphereIntersections.finite_transverse_parameter_meetings
#print axioms Poincare4D.TransverseSphereIntersections.actual_band_belt_attaching_meetings_finite
