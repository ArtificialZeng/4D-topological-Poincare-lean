import ActualFramedBandTransport
import Lean

open Lean Elab Command in
run_cmd do
  let env := (← getEnv).setExporting false
  let targets : Array Name := #[`DiffeomorphismNormalTransport, `DiffeomorphismTubeTransport, `ActualBandBeltFraming, `ActualBandAttachingFraming, `ActualBandBeltTube, `ActualBandAttachingTube, `ActualFramedBandTransport]
  let moduleNames := env.header.moduleNames
  let allowed : Array Name := #[`propext, `Classical.choice, `Quot.sound]
  let mut count : Nat := 0
  let mut seen : Array Name := #[]
  for (n,ci) in env.constants.toList do
    if let some idx := env.getModuleIdxFor? n then
      let m := moduleNames[idx.toNat]!
      if targets.contains m then
        let axs ← collectAxioms n
        unless axs.all allowed.contains do
          throwError "Nonstandard axioms for {n}: {axs}"
        if ci.isUnsafe || ci.isPartial || (Lean.Compiler.getImplementedBy? env n).isSome then
          throwError "Unsafe/partial/implementedBy declaration: {n}"
        if ci.isAxiom then throwError "Unexpected owned mathematical axiom: {n}"
        count := count + 1
        unless seen.contains m do seen := seen.push m
        liftIO <| IO.println s!"AUDIT\t{m}\t{n}\t{isPrivateName n}\t{n.isInternalDetail}\t{axs}"
  unless targets.all seen.contains do throwError "Missing module in all-owned audit"
  if count == 0 then throwError "No owned mathematical declarations"
  liftIO <| IO.println s!"COUNT\t{count}"

#check @Poincare4D.FramedSphereTransport.transportedSphere_derivative_range
#check @Poincare4D.FramedSphereTransport.transportedNormalQuotientEquiv
#check @Poincare4D.FramedSphereTransport.transportContinuousNormalFrame
#check @Poincare4D.FramedSphereTransport.transportedTubeDiffeomorph
#check @Poincare4D.FramedSphereTransport.bandBeltFrame_basis
#check @Poincare4D.FramedSphereTransport.bandAttachingFrame_basis
#check @Poincare4D.FramedSphereTransport.bandBeltTube_inverse_original_coordinates
#check @Poincare4D.FramedSphereTransport.bandAttachingTube_inverse_original_coordinates
#check @Poincare4D.FramedSphereTransport.exists_original_morse_framed_band_transport
#print axioms Poincare4D.FramedSphereTransport.transportContinuousNormalFrame
#print axioms Poincare4D.FramedSphereTransport.bandBeltFrame
#print axioms Poincare4D.FramedSphereTransport.bandAttachingFrame
#print axioms Poincare4D.FramedSphereTransport.exists_original_morse_framed_band_transport
