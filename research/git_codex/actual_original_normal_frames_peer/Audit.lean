import ActualOriginalNormalFrameGeometry
import Lean

open Lean Elab Command in
run_cmd do
  let env := (← getEnv).setExporting false
  let moduleNames := env.header.moduleNames
  let targets : Array Name := #[`NormalQuotientAlgebra, `ExplicitNormalBasis, `DiffeomorphDerivative, `OpenInclusionDerivative, `SmoothTubeNormalFraming, `EqualSphereTransport, `ActualBeltNormalFraming, `ActualAttachingNormalFraming, `ContinuousTubeNormalSections, `ActualContinuousNormalFrames, `ActualOriginalNormalFrameGeometry]
  let allowed : Array Name := #[`propext, `Classical.choice, `Quot.sound]
  let mut count := 0
  let mut seen : Array Name := #[]
  for (n, ci) in env.constants.toList do
    if let some idx := env.getModuleIdxFor? n then
      let m := moduleNames[idx.toNat]!
      if targets.contains m then
        let axs ← collectAxioms n
        unless axs.all allowed.contains do throwError "Nonstandard axioms {n}: {axs}"
        if ci.isUnsafe || ci.isPartial || ci.isAxiom || (Lean.Compiler.getImplementedBy? env n).isSome then
          throwError "Owned axiom/unsafe/partial/implementedBy {n}"
        unless seen.contains m do seen := seen.push m
        count := count + 1
        liftIO <| IO.println s!"AUDIT\t{m}\t{n}\t{isPrivateName n}\t{n.isInternalDetail}\t{axs}"
  unless targets.all seen.contains do throwError "Missing frozen mathematical module"
  if count < 80 then throwError "Unexpectedly small all11-owned declaration set"
  liftIO <| IO.println s!"COUNT\t{count}"

#check @Poincare4D.ActualMorseSphereNormalFraming.diffeomorphDerivative
#check @Poincare4D.ActualMorseSphereNormalFraming.openInclusionDerivative
#check @Poincare4D.ActualMorseSphereNormalFraming.wholeTubeDerivative_eq
#check @Poincare4D.ActualMorseSphereNormalFraming.tubeZeroSphere_derivative
#check @Poincare4D.ActualMorseSphereNormalFraming.tubeNormalBasis_apply
#check @Poincare4D.ActualMorseSphereNormalFraming.equalSphereNormalBasis_apply
#check @Poincare4D.ActualMorseSphereNormalFraming.actualBeltNormalQuotientEquiv
#check @Poincare4D.ActualMorseSphereNormalFraming.actualBeltNormalBasis_apply
#check @Poincare4D.ActualMorseSphereNormalFraming.actualBeltNormalVector_eq_derivative
#check @Poincare4D.ActualMorseSphereNormalFraming.actualAttachingNormalQuotientEquiv
#check @Poincare4D.ActualMorseSphereNormalFraming.actualAttachingNormalBasis_apply
#check @Poincare4D.ActualMorseSphereNormalFraming.actualAttachingNormalVector_eq_derivative
#check @Poincare4D.ActualMorseSphereNormalFraming.sourceNormalSection_continuous
#check @Poincare4D.ActualMorseSphereNormalFraming.tubeNormalVectors_continuous
#check @Poincare4D.ActualMorseSphereNormalFraming.actualBeltNormalVectors_continuous
#check @Poincare4D.ActualMorseSphereNormalFraming.actualAttachingNormalVectors_continuous
#check @Poincare4D.OriginalSmoothSphereTubes.ContinuousNormalFrame.continuous_vector
#check @Poincare4D.OriginalSmoothSphereTubes.ContinuousNormalFrame.basis_eq
#check @Poincare4D.OriginalSmoothSphereTubes.actual_framed_sphere_tubes_of_regular
#check @Poincare4D.OriginalSmoothSphereTubes.refined_original_actual_framed_tubes
#check @Poincare4D.OriginalSmoothSphereTubes.exists_original_realization_with_continuous_normal_frames

#print axioms Poincare4D.ActualMorseSphereNormalFraming.diffeomorphDerivative
#print axioms Poincare4D.ActualMorseSphereNormalFraming.openInclusionDerivative
#print axioms Poincare4D.ActualMorseSphereNormalFraming.wholeTubeDerivative_eq
#print axioms Poincare4D.ActualMorseSphereNormalFraming.tubeZeroSphere_derivative
#print axioms Poincare4D.ActualMorseSphereNormalFraming.tubeNormalBasis_apply
#print axioms Poincare4D.ActualMorseSphereNormalFraming.equalSphereNormalBasis_apply
#print axioms Poincare4D.ActualMorseSphereNormalFraming.actualBeltNormalQuotientEquiv
#print axioms Poincare4D.ActualMorseSphereNormalFraming.actualBeltNormalBasis_apply
#print axioms Poincare4D.ActualMorseSphereNormalFraming.actualBeltNormalVector_eq_derivative
#print axioms Poincare4D.ActualMorseSphereNormalFraming.actualAttachingNormalQuotientEquiv
#print axioms Poincare4D.ActualMorseSphereNormalFraming.actualAttachingNormalBasis_apply
#print axioms Poincare4D.ActualMorseSphereNormalFraming.actualAttachingNormalVector_eq_derivative
#print axioms Poincare4D.ActualMorseSphereNormalFraming.sourceNormalSection_continuous
#print axioms Poincare4D.ActualMorseSphereNormalFraming.tubeNormalVectors_continuous
#print axioms Poincare4D.ActualMorseSphereNormalFraming.actualBeltNormalVectors_continuous
#print axioms Poincare4D.ActualMorseSphereNormalFraming.actualAttachingNormalVectors_continuous
#print axioms Poincare4D.OriginalSmoothSphereTubes.ContinuousNormalFrame.continuous_vector
#print axioms Poincare4D.OriginalSmoothSphereTubes.ContinuousNormalFrame.basis_eq
#print axioms Poincare4D.OriginalSmoothSphereTubes.actual_framed_sphere_tubes_of_regular
#print axioms Poincare4D.OriginalSmoothSphereTubes.refined_original_actual_framed_tubes
#print axioms Poincare4D.OriginalSmoothSphereTubes.exists_original_realization_with_continuous_normal_frames
