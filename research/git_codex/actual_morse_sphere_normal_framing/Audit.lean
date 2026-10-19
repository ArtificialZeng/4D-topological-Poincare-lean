import ActualContinuousNormalFrames
import Lean

open Lean Elab Command in
run_cmd do
  let env := (← getEnv).setExporting false
  let targets : Array Name := #[`NormalQuotientAlgebra, `ExplicitNormalBasis, `DiffeomorphDerivative, `OpenInclusionDerivative, `SmoothTubeNormalFraming, `EqualSphereTransport, `ActualBeltNormalFraming, `ActualAttachingNormalFraming, `ContinuousTubeNormalSections, `ActualContinuousNormalFrames]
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

#check @Poincare4D.ActualMorseSphereNormalFraming.tubeZeroSphere_derivative
#check @Poincare4D.ActualMorseSphereNormalFraming.tubeNormalQuotientEquiv
#check @Poincare4D.ActualMorseSphereNormalFraming.tubeNormalVector_eq_derivative
#check @Poincare4D.ActualMorseSphereNormalFraming.tubeNormalBasis_apply
#check @Poincare4D.ActualMorseSphereNormalFraming.actualBeltSphere_derivative_injective
#check @Poincare4D.ActualMorseSphereNormalFraming.actualBeltNormalQuotientEquiv
#check @Poincare4D.ActualMorseSphereNormalFraming.actualBeltNormalBasis_apply
#check @Poincare4D.ActualMorseSphereNormalFraming.actualBeltNormalVector_eq_derivative
#check @Poincare4D.ActualMorseSphereNormalFraming.actualBeltNormalVectors_linearIndependent
#check @Poincare4D.ActualMorseSphereNormalFraming.actualBeltNormalVectors_span
#check @Poincare4D.ActualMorseSphereNormalFraming.actualAttachingSphere_derivative_injective
#check @Poincare4D.ActualMorseSphereNormalFraming.actualAttachingNormalQuotientEquiv
#check @Poincare4D.ActualMorseSphereNormalFraming.actualAttachingNormalBasis_apply
#check @Poincare4D.ActualMorseSphereNormalFraming.actualAttachingNormalVector_eq_derivative
#print axioms Poincare4D.ActualMorseSphereNormalFraming.tubeNormalQuotientEquiv
#print axioms Poincare4D.ActualMorseSphereNormalFraming.actualBeltNormalQuotientEquiv
#print axioms Poincare4D.ActualMorseSphereNormalFraming.actualBeltNormalBasis_apply
#print axioms Poincare4D.ActualMorseSphereNormalFraming.actualBeltNormalVectors_linearIndependent
#print axioms Poincare4D.ActualMorseSphereNormalFraming.actualAttachingNormalQuotientEquiv
#print axioms Poincare4D.ActualMorseSphereNormalFraming.actualAttachingNormalBasis_apply

#check @Poincare4D.ActualMorseSphereNormalFraming.sourceNormalSection_continuous
#check @Poincare4D.ActualMorseSphereNormalFraming.tubeNormalVectors_continuous
#check @Poincare4D.ActualMorseSphereNormalFraming.actualBeltNormalVectors_continuous
#check @Poincare4D.ActualMorseSphereNormalFraming.actualAttachingNormalVectors_continuous
#print axioms Poincare4D.ActualMorseSphereNormalFraming.actualBeltNormalVectors_continuous
#print axioms Poincare4D.ActualMorseSphereNormalFraming.actualAttachingNormalVectors_continuous
