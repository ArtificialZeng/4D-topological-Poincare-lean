import TwoLiftWhitneyLoopMain
import TwoLiftOpposingWhitneyMain
import TwoLiftIncidence
import TwoLiftUniqueMain
import TwoLiftNormalDiskMain
import TwoLiftNormalTransverseMain
import TwoLiftResidualIncidence
import TwoLiftOpposingTransverseMain
import Lean
set_option autoImplicit false
namespace Poincare4D.ActualPhaseLiftCompression
example : twoLiftWhitneyLoopTarget := twoLiftWhitneyLoop_exact_consumer
example : twoLiftOpposingWhitneyTarget := twoLiftOpposingWhitney_exact_consumer
#print axioms twoLiftWhitneyLoopTarget_holds
#print axioms twoLiftOpposingWhitneyTarget_holds
#print axioms actual_cap_pair_paths_null
#print axioms original_angular_bridge_null
#print axioms paired_lift_paths_homotopic
#print axioms sourceSphere_simplyConnected
example : twoLiftOpposingTransverseTarget := twoLiftOpposingTransverse_exact_consumer
#print axioms twoLiftOpposingTransverseTarget_holds
#print axioms native_opposing_transverse_from_central
#print axioms transverse_kernel_replacement
example : actualTwoLiftCompressionTarget := exact_consumer
example : twoLiftOppositeFiberTarget := twoLiftWindow_exact_consumer
example : twoLiftUniqueOppositeTorusTarget := twoLiftUnique_exact_consumer
example : twoLiftNormalDiskTarget := twoLiftNormalDisk_exact_consumer
example : twoLiftNormalTransverseTarget := twoLiftNormalTransverse_exact_consumer
example : twoLiftOpposingLedgerTarget := twoLiftOpposingLedger_exact_consumer
#print axioms twoLiftOpposingLedgerTarget_holds
#print axioms original_opposing_residual_involution
#print axioms twoLiftNormalTransverseTarget_holds
#print axioms native_transverse_from_central
#print axioms twoLiftNormalDiskTarget_holds
#print axioms twoLiftUniqueOppositeTorusTarget_holds
#print axioms twoLiftOppositeFiberTarget_holds
example : twoLiftControlledWholeImageTarget := twoLiftControlled_exact_consumer
example : twoLiftAmbientImageTarget := twoLiftAmbient_exact_consumer
#print axioms twoLiftControlledWholeImageTarget_holds
#print axioms twoLiftAmbientImageTarget_holds
#print axioms two_lift_compact_opposing_piece_incidence_pairing
#print axioms actualTwoLiftCompressionTarget_holds
#print axioms twoLiftCompressionMap_smooth
#print axioms twoLiftCompressionMap_rank
#print axioms two_lift_lower_mark
#print axioms two_lift_upper_mark
#print axioms two_lift_cylinder_mark
end Poincare4D.ActualPhaseLiftCompression
#print axioms Poincare4D.ActualCompressionWholeImage.single_phase_rounded_nullhomotopic
#print axioms Poincare4D.ActualCompressionWholeImage.original_single_phase_producer_is_nullhomotopic

open Lean Elab Command in
run_cmd do
  let env := (← getEnv).setExporting false
  let owned : Array Name := #[`TwoLiftTarget, `TwoLiftGerms, `TwoLiftSmooth, `TwoLiftMarkings, `TwoLiftCore, `CompressionNullDiagnostic, `TwoLiftImageTarget, `TwoLiftCapSigns, `TwoLiftImageMain, `TwoLiftAmbientMain, `TwoLiftIncidence, `TwoLiftWindowTarget, `TwoLiftPhaseWindow, `TwoLiftWindowGeometry, `TwoLiftWindowMain, `TwoLiftUniqueTarget, `TwoLiftCentralHit, `TwoLiftUniqueMain, `TwoLiftNormalDiskTarget, `TwoLiftNormalDiskGeometry, `TwoLiftNormalDiskMain, `TwoLiftNormalTransverseTarget, `TwoLiftRadialReadout, `TwoLiftRadialLinear, `TwoLiftNativeRadialGerms, `TwoLiftNativeRadialCore, `TwoLiftNormalTransverseMain, `TwoLiftOpposingLedgerTarget, `TwoLiftOpposingAvoidance, `TwoLiftOpposingLedgerMain, `TwoLiftResidualIncidence, `TwoLiftOpposingTransverseTarget, `TwoLiftOpposingLinear, `TwoLiftOriginalTorusGerm, `TwoLiftOpposingNativeCore, `TwoLiftOpposingTransverseMain, `TwoLiftWhitneyLoopTarget, `TwoLiftPathBridge, `TwoLiftHalfPath, `TwoLiftAngularBridge, `TwoLiftHalfParameters, `TwoLiftWhitneyLoopCore, `TwoLiftWhitneyLoopMain, `TwoLiftOpposingWhitneyTarget, `TwoLiftOpposingWhitneyMain, `AuditTwoLiftWhitneyLoop]
  let allowed : Array Name := #[`propext, `Classical.choice, `Quot.sound]
  let mut counts : Std.HashMap Name Nat := {}
  let mut stack : Array Name := #[]
  let mut total := 0
  let mut privateCount := 0
  let mut generatedCount := 0
  for (n,ci) in env.constants.toList do
    let m := match env.getModuleIdxFor? n with
      | some idx => env.header.moduleNames[idx.toNat]!
      | none => `AuditTwoLiftWhitneyLoop
    if owned.contains m then
      if ci.isAxiom || ci.isUnsafe || ci.isPartial || (Lean.Compiler.getImplementedBy? env n).isSome then
        throwError "Forbidden owned declaration: {n}"
      counts := counts.insert m (counts.getD m 0 + 1)
      stack := stack.push n
      total := total + 1
      if isPrivateName n then privateCount := privateCount + 1
      if n.isInternalDetail then generatedCount := generatedCount + 1
      liftIO <| IO.println s!"OWNED\t{m}\t{n}"
  let mut seen : Std.HashSet Name := {}
  let mut axs : Std.HashSet Name := {}
  while !stack.isEmpty do
    let n := stack.back!
    stack := stack.pop
    unless seen.contains n do
      seen := seen.insert n
      match env.find? n with
      | none => throwError "Unknown proof dependency: {n}"
      | some ci =>
        if ci.isUnsafe then throwError "Unsafe dependency: {n}"
        if ci.isAxiom then
          unless allowed.contains n do throwError "Nonstandard transitive axiom: {n}"
          axs := axs.insert n
        let vals : Array Expr := match ci with
          | .thmInfo v => #[v.value] | .defnInfo v => #[v.value] | .opaqueInfo v => #[v.value] | _ => #[]
        for e in vals.push ci.type do
          for dep in e.getUsedConstants do
            unless seen.contains dep do stack := stack.push dep
  for required in #[`Poincare4D.ActualIncomingImmersedCap.actualIncomingImmersedCapTarget_holds,
      `Poincare4D.ActualIncomingJointCollar.jointCollarTarget_holds,
      `Poincare4D.ActualRoundedCompressionProfiles.compressionProfilesTarget_holds,
      `Poincare4D.ActualCompressionHemisphereRank.original_capCoord_derivative_injective,
      `Poincare4D.ActualPhaseLiftCompression.jointCap_lift_overlap,
      `Poincare4D.ActualPhaseLiftCompression.two_lift_lower_germ,
      `Poincare4D.ActualPhaseLiftCompression.two_lift_upper_germ,
      `Poincare4D.ActualPhaseLiftCompression.actualTwoLiftCompressionTarget_holds,
      `Poincare4D.ActualCompressionWholeImage.single_phase_rounded_nullhomotopic,
      `Poincare4D.ActualCompressionWholeImage.original_single_phase_producer_is_nullhomotopic,
      `Poincare4D.ActualCompressionWholeImage.whole_chart_or_cap,
      `Poincare4D.ActualCompressionWholeImage.original_annulus_in_ambient_neighborhood,
      `Poincare4D.ActualCompressionWholeImage.outsideIncidenceHomeomorph,
      `Poincare4D.ActualPhaseLiftCompression.signed_pair_from_cap_markings,
      `Poincare4D.ActualPhaseLiftCompression.twoLiftControlledWholeImageTarget_holds,
      `Poincare4D.ActualPhaseLiftCompression.twoLiftAmbientImageTarget_holds,
      `Poincare4D.ActualPhaseLiftCompression.two_lift_compact_opposing_piece_incidence_pairing,
      `Poincare4D.ActualPhaseLiftCompression.phaseBump_bounds,
      `Poincare4D.ActualPhaseLiftCompression.turnedArgument_ne_opposite,
      `Poincare4D.ActualPhaseLiftCompression.clock_monotone_of_actual_data,
      `Poincare4D.ActualPhaseLiftCompression.actual_outer_lift_small,
      `Poincare4D.ActualPhaseLiftCompression.actual_noncentral_coordinates,
      `Poincare4D.ActualPhaseLiftCompression.twoLiftOppositeFiberTarget_holds,
      `Poincare4D.ActualRetainedCylinderGeometry.nativeRetainedCylinderTarget_holds,
      `Poincare4D.ActualRoundedRetainedTorus.unique_trimmed_spherePoint,
      `Poincare4D.ActualPhaseLiftCompression.phase_injOn_trimmed,
      `Poincare4D.ActualPhaseLiftCompression.unique_central_opposite_hit,
      `Poincare4D.ActualPhaseLiftCompression.twoLiftUniqueOppositeTorusTarget_holds,
      `Poincare4D.ActualPhaseLiftCompression.actual_noncore_unit_coordinates,
      `Poincare4D.ActualPhaseLiftCompression.actual_radial_normal_hit,
      `Poincare4D.ActualPhaseLiftCompression.twoLiftNormalDiskTarget_holds,
      `Poincare4D.ActualPhaseLiftCompression.radial_disk_readout_germ,
      `Poincare4D.ActualPhaseLiftCompression.sphere_radial_readout_germ,
      `Poincare4D.ActualPhaseLiftCompression.radialPolynomial_deriv,
      `Poincare4D.ActualPhaseLiftCompression.paired_radial_equiv,
      `Poincare4D.ActualPhaseLiftCompression.native_transverse_from_central,
      `Poincare4D.ActualPhaseLiftCompression.twoLiftNormalTransverseTarget_holds,
      `Poincare4D.ActualCompressionWholeImage.exists_annulus_subset,
      `Poincare4D.ActualPhaseLiftCompression.turnedArgument_positive_half,
      `Poincare4D.ActualPhaseLiftCompression.actual_noncentral_positive_coordinates,
      `Poincare4D.ActualPhaseLiftCompression.exists_transition_annulus_avoiding_opposing,
      `Poincare4D.ActualPhaseLiftCompression.twoLiftOpposingLedgerTarget_holds,
      `Poincare4D.ActualPhaseLiftCompression.original_opposing_residual_involution,
      `Poincare4D.ActualPhaseLiftCompression.torus_radial_readout_germ,
      `Poincare4D.ActualPhaseLiftCompression.transverse_kernel_replacement,
      `Poincare4D.ActualPhaseLiftCompression.native_opposing_transverse_from_central,
      `Poincare4D.ActualPhaseLiftCompression.twoLiftOpposingTransverseTarget_holds,
      `Poincare4D.ActualPhaseLiftCompression.twoLiftWhitneyLoopTarget_holds,
      `Poincare4D.ActualPhaseLiftCompression.twoLiftOpposingWhitneyTarget_holds,
      `Poincare4D.ActualPhaseLiftCompression.actual_cap_pair_paths_null,
      `Poincare4D.ActualPhaseLiftCompression.original_angular_bridge_null,
      `Poincare4D.ActualPhaseLiftCompression.lowerHalfPath,
      `Poincare4D.ActualPhaseLiftCompression.paired_lift_paths_homotopic,
      `Poincare4D.ActualIncomingNativeCutNextSpec.ieWLoop_null,
      `Poincare4D.ActualIncomingNativeCutNextSpec.ieZLoop_null] do
    unless seen.contains required do throwError "Missing actual supplier: {required}"
  for m in owned do
    if m != `AuditTwoLiftWhitneyLoop && counts.getD m 0 == 0 then
      throwError "Missing owned mathematical module: {m}"
    liftIO <| IO.println s!"MODULE\t{m}\t{counts.getD m 0}"
  liftIO <| IO.println s!"ALL\t{total}\tPRIVATE\t{privateCount}\tGENERATED\t{generatedCount}"
  liftIO <| IO.println s!"UNION_CLOSURE\t{seen.size}\tAXIOMS\t{axs.toArray}"
  liftIO <| IO.println "TWO_LIFT_SAME_ORIGINAL_AMBIENT_PAIRED_PATH_NULLITY_AND_SAME_WITNESS_OPPOSING_TRANSVERSE_LEDGER_STD3_SAFETY_RAW_PASS; EMBEDDED_FRAMED_WHITNEY_AND_DET_NOT_CLAIMED"
