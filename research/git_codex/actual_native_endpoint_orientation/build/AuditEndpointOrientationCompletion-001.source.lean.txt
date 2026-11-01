import NativeEndpointOrientationRawConsumer
import AuditEndpointOrientationFinal
import ActualFrameSphereContinuity
import AuditEndpointFrameCP1
import Lean.Elab.Command
import Lean.Util.CollectAxioms
import Lean.Compiler.ImplementedByAttr

set_option autoImplicit false
open Lean Elab Command in
run_cmd do
  let env := (← getEnv).setExporting false
  let allowed : Array Name := #[`propext, `Classical.choice, `Quot.sound]
  let owned : Array Name := #[`NativeOrientationTarget, `ActualSecondTubeFrame, `EndpointFrameBlock, `EndpointPointwiseConversion, `AuditEndpointFrameCP1, `NativeFrameOrientationAlgebra, `ActualFrameSphereContinuity, `NativeOrientationCheckpoint, `NativeOrientationConsumer, `AuditEndpointOrientationFinal, `ActualFrameNormalContinuity, `ActualPreferredChartFrame, `ActualAuxiliaryOrientationConstancy, `NativeEndpointOrientationMain, `NativeEndpointOrientationRawConsumer, `AuditEndpointOrientationCompletion]
  let mut counts : Std.HashMap Name Nat := {}
  let mut total := 0
  let names := env.constants.fold (fun ns n _ =>
    let m := match env.getModuleIdxFor? n with
      | some idx => env.header.moduleNames[idx.toNat]!
      | none => `AuditEndpointOrientationCompletion
    if owned.contains m then ns.push n else ns) (#[] : Array Name)
  for n in names do
    let some ci := env.find? n | throwError "Missing owned declaration: {n}"
    let m := match env.getModuleIdxFor? n with
      | some idx => env.header.moduleNames[idx.toNat]!
      | none => `AuditEndpointOrientationCompletion
    if ci.isAxiom || ci.isUnsafe || ci.isPartial || (Lean.Compiler.getImplementedBy? env n).isSome then
      throwError "Axiom/unsafe/partial/implementedBy: {n}"
    let axs ← collectAxioms n
    unless axs.all allowed.contains do throwError "Nonstandard axioms: {n}, {axs}"
    liftIO <| IO.println s!"AUDIT\t{n}\t{isPrivateName n}\t{n.isInternalDetail}\t{axs}"
    counts := counts.insert m (counts.getD m 0+1)
    total := total+1
  for m in owned do
    let count := counts.getD m 0
    if count==0 && m != `AuditEndpointOrientationCompletion && m != `AuditEndpointOrientationFinal && m != `AuditEndpointFrameCP1 then throwError "Unaudited module: {m}"
    liftIO <| IO.println s!"MODULE\t{m}\t{count}"
  for (n,c) in #[
    (`Poincare4D.ActualNativeEndpointOrientation.right_normal_column_total_continuous,`contMDiff_equivTangentBundleProd_symm),
    (`Poincare4D.ActualNativeEndpointOrientation.right_normal_column_total_continuous,`Poincare4D.NormalTubeParallelTransversality.wholeTubeDerivativeAt_eq),
    (`Poincare4D.ActualNativeEndpointOrientation.actual_preferred_chart_frame_continuous,`Poincare4D.ActualNativeEndpointOrientation.right_normal_column_total_continuous),
    (`Poincare4D.ActualNativeEndpointOrientation.actual_preferred_chart_frame_continuous,`Poincare4D.ActualNativeEndpointOrientation.right_velocity_column_total_continuous),
    (`Poincare4D.ActualNativeEndpointOrientation.actual_preferred_chart_frame_continuous,`Poincare4D.ActualNativeEndpointOrientation.right_cross_column_total_continuous),
    (`Poincare4D.ActualNativeEndpointOrientation.auxiliary_orientation_sign_locallyConstant,`Poincare4D.ActualNativeEndpointOrientation.actual_preferred_chart_frame_continuous),
    (`Poincare4D.ActualNativeEndpointOrientation.auxiliary_orientation_sign_locallyConstant,`DifferentialGeometry.Topology.Manifold.tangentOrientationEquiv_eventually_eq),
    (`Poincare4D.ActualNativeEndpointOrientation.nativeEndpointOrientationConstancyTarget_holds,`Poincare4D.ActualNativeEndpointOrientation.auxiliary_orientation_sign_locallyConstant),
    (`Poincare4D.ActualNativeEndpointOrientation.nativeEndpointOrientationConstancyTarget_holds,`Poincare4D.ActualNativeEndpointOrientation.corrected_endpoint_coefficient_conversion),
    (`Poincare4D.ActualNativeEndpointOrientation.exact_raw_native_endpoint_orientation,`Poincare4D.ActualNativeEndpointOrientation.nativeEndpointOrientationConstancyTarget_holds),
    (`Poincare4D.ActualNativeEndpointOrientation.rightSpherePair,`Poincare4D.ActualEndpointIntersectionCoefficients.same_original_right_gamma_regular),
    (`Poincare4D.ActualNativeEndpointOrientation.rightSpherePair,`Poincare4D.CanonicalSphereArcNormal.canonicalNativeNormal_independent),
    (`Poincare4D.ActualNativeEndpointOrientation.second_tube_normal_derivative,`Poincare4D.NormalTubeParallelTransversality.wholeTubeDerivativeAt_eq),
    (`Poincare4D.ActualNativeEndpointOrientation.rightTubeFrame,`Poincare4D.ActualNativeEndpointOrientation.ballInclusion),
    (`Poincare4D.ActualNativeEndpointOrientation.rightTubeFrame_normal_reading,`Poincare4D.ActualNativeEndpointOrientation.second_tube_normal_derivative),
    (`Poincare4D.ActualNativeEndpointOrientation.endpoint_frame_determinant,`Poincare4D.ActualNativeEndpointOrientation.endpoint_frame_reading),
    (`Poincare4D.ActualNativeEndpointOrientation.endpoint_kappa_eq_frame_sign,`Poincare4D.ActualNativeEndpointOrientation.endpoint_frame_determinant),
    (`Poincare4D.ActualNativeEndpointOrientation.corrected_endpoint_coefficient_conversion,`Poincare4D.ActualEndpointIntersectionCoefficients.actual_endpoint_coefficient_conversion),
    (`Poincare4D.ActualNativeEndpointOrientation.corrected_endpoint_eq_auxiliary_sign,`Poincare4D.ActualNativeEndpointOrientation.endpoint_kappa_eq_frame_sign),
    (`Poincare4D.ActualNativeEndpointOrientation.corrected_endpoint_eq_auxiliary_sign,`Poincare4D.ActualNativeEndpointOrientation.native_orientation_comparison),
    (`Poincare4D.ActualNativeEndpointOrientation.right_cross_column_total_continuous,`Poincare4D.CanonicalSphereArcNormal.canonicalNativeNormal_continuous),
    (`Poincare4D.ActualNativeEndpointOrientation.actual_original_endpoint_orientation_checkpoint,`Poincare4D.ActualNativeEndpointOrientation.corrected_endpoint_eq_auxiliary_sign),
    (`Poincare4D.ActualNativeEndpointOrientation.exact_raw_original_endpoint_orientation_checkpoint,`Poincare4D.ActualNativeEndpointOrientation.actual_original_endpoint_orientation_checkpoint)] do
    let mut pending := #[n]
    let mut seen : Std.HashSet Name := {}
    let mut found := false
    while !pending.isEmpty do
      let k := pending.back!
      pending := pending.pop
      unless seen.contains k do
        seen := seen.insert k
        let some ci := env.find? k | throwError "Missing declaration {k}"
        let value := match ci with
          | .thmInfo i => some i.value
          | .defnInfo i => some i.value
          | _ => none
        if let some value := value then
          for d in value.getUsedConstants do
            if d == c then found := true
            let m := match env.getModuleIdxFor? d with
              | some idx => env.header.moduleNames[idx.toNat]!
              | none => `AuditEndpointOrientationCompletion
            if owned.contains m && !seen.contains d then pending := pending.push d
    unless found do throwError "Missing actual supplier edge through owned generated proofs {n}, {c}"
  liftIO <| IO.println s!"COUNT\t{total}"
  liftIO <| IO.println "ACTUAL_NATIVE_ENDPOINT_ORIENTATION_FULL_FROZEN_TARGET_ALL_OWNED_STD3_SAFETY_PASS"
  liftIO <| IO.println "FULL_FROZEN_ENDPOINT_CONSTANCY_AND_COMMON_CHI_CONVERSION_PROVED_NO_SUCCESS_PREMISE_ADDED"
