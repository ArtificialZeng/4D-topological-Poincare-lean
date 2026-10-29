import IncomingNativeOrientationCore
import IncomingParentDeterminantCore
import IncomingChildDeterminantCore
import IncomingChildInverseCore
import IncomingChildSeamCore
import IncomingParentSeamCore
import IncomingChildCrossCore
import IncomingJunctionParentCore
import OldJunctionParentCore
import IncomingJunctionSeamPositiveCore
import OldJunctionSeamPositiveCore
import IncomingRootCrossPositiveCore
import OldRootCrossPositiveCore
import IncomingJunctionCrossPositiveCore
import OldJunctionCrossPositiveCore
import IncomingCP3BasePositiveCore
import OldCP3BasePositiveCore
import IncomingJunctionJunctionPositiveCore
import OldJunctionJunctionPositiveCore
import IncomingPositivePhysicalChangesMain
import Lean

set_option autoImplicit false
open Lean Elab Command in
run_cmd do
  let env := (← getEnv).setExporting false
  let allowed : Array Name := #[`propext, `Classical.choice, `Quot.sound]
  let owned : Array Name := #[`OriginalIncomingOrientationTarget,`IncomingNativeOrientationCore,
    `IncomingParentDeterminantCore,`IncomingOrientationProbe,`AuditIncomingOrientationPartial,
    `IncomingChildDeterminantTarget,`IncomingChildDeterminantCore,`AuditIncomingChildOrientation,
    `IncomingChildInverseTarget,`IncomingChildInverseCore,`AuditIncomingChildInverse,
    `IncomingSeamSignsTarget,`IncomingSeamInverseCalculusCore,`IncomingChildSeamCore,`IncomingParentSeamCore,`AuditIncomingSeamSigns,`IncomingChildCrossTarget,`IncomingChildCrossCore,`AuditIncomingChildCross,`IncomingJunctionParentTarget,`IncomingJunctionParentCore,`AuditIncomingJunctionParent,`OldJunctionParentTarget,`OldJunctionParentCore,`AuditOldJunctionParent,`IncomingPositiveCompatibilityTarget,`PhysicalPositiveCompatibilityCore,
    `IncomingJunctionSeamPositiveCore,`OldPositiveCompatibilityTarget,`OldParentSeamInverseCore,
    `OldJunctionSeamPositiveCore,`AuditPhysicalSeamCompatibility,`CrossParentPhysicalTarget,`CrossParentInversePhysicalCore,
    `IncomingRootCrossPositiveCore,`OldRootCrossPositiveCore,`AuditPhysicalRootCross,`JunctionCrossPositiveTarget,`IncomingJunctionCrossPositiveCore,
    `OldJunctionCrossPositiveCore,`AuditPhysicalJunctionCross,`CP3BasePositiveTarget,`CP3PositiveCompatibilityTools,
    `IncomingCP3BasePositiveCore,`OldCP3BasePositiveCore,`AuditPhysicalCP3Base,`JunctionJunctionPositiveTarget,`PositiveCompatibilityCompositionCore,
    `IncomingJunctionJunctionPositiveCore,`OldJunctionJunctionPositiveCore,`AuditPhysicalJunctionJunction,`IncomingPositivePhysicalChangesTarget,`PhysicalFamilyAssemblyTools,
    `OutsideSeamPositiveAssembly,`LocalArcPositiveAssembly,`SeamPositiveAssembly,
    `IncomingNewPositiveAssembly,`IncomingPositivePhysicalChangesMain,`AuditIncomingPositivePhysicalChanges]
  let mut count := 0
  let mut priv := 0
  let mut gen := 0
  for (n,ci) in env.constants.toList do
    let m := match env.getModuleIdxFor? n with
      | some i => env.header.moduleNames[i.toNat]!
      | none => `AuditIncomingPositivePhysicalChanges
    if owned.contains m then
      let axs ← collectAxioms n
      unless axs.all allowed.contains do throwError "Nonstandard axioms {n}: {axs}"
      if ci.isAxiom || ci.isUnsafe || ci.isPartial || (Lean.Compiler.getImplementedBy? env n).isSome then
        throwError "Unaccepted owned declaration {n}"
      count := count + 1
      if isPrivateName n then priv := priv + 1
      if n.isInternalDetail then gen := gen + 1
      liftIO <| IO.println s!"AUDIT {m} {n} {axs}"
  if env.header.moduleNames.contains `OriginalCompletionNativeInteriorChartsCompat then
    throwError "Rejected wholesale NativeInterior alias imported"
  liftIO <| IO.println "NO_REJECTED_NATIVE_INTERIOR_ALIAS"
  let mut seen : Std.HashSet Name := {}
  let mut stack : Array Name := #[
    `Poincare4D.ActualOriginalIncomingOrientation.incoming_orientation_of_positive_native_chart_determinants,
    `Poincare4D.ActualOriginalIncomingOrientation.parent_coordinate_det_positive,
    `Poincare4D.ActualOriginalIncomingOrientation.originalIncomingOrientationTarget,
    `Poincare4D.ActualOriginalIncomingOrientation.childCoordinateSeamOrientationTarget_holds,
    `Poincare4D.ActualOriginalIncomingOrientation.childInverseWindowOrientationTarget_holds,
    `Poincare4D.ActualOriginalIncomingOrientation.incomingChildJunctionSignsTarget_holds,
    `Poincare4D.ActualOriginalIncomingOrientation.childInverseArcOrientationTarget_holds,
    `Poincare4D.ActualOriginalIncomingOrientation.incomingChildSeamSignsTarget_holds,
    `Poincare4D.ActualOriginalIncomingOrientation.incomingParentSeamSignsTarget_holds,
    `Poincare4D.ActualOriginalIncomingOrientation.incomingChildCrossSignsTarget_holds,
    `Poincare4D.ActualOriginalIncomingOrientation.incomingJunctionParentOrientationTarget_holds,
    `Poincare4D.ActualOriginalIncomingOrientation.incomingJunctionParentInverseOrientationTarget_holds,
    `Poincare4D.ActualOriginalIncomingOrientation.oldJunctionParentOrientationTarget_holds,
    `Poincare4D.ActualOriginalIncomingOrientation.oldJunctionParentInverseOrientationTarget_holds,
    `Poincare4D.ActualOriginalIncomingOrientation.incomingJunctionSeamPositiveCompatibilityTarget_holds,
    `Poincare4D.ActualOriginalIncomingOrientation.oldParentSeamInverseOrientationTarget_holds,
    `Poincare4D.ActualOriginalIncomingOrientation.oldJunctionSeamPositiveCompatibilityTarget_holds,
    `Poincare4D.ActualOriginalIncomingOrientation.incomingCrossParentInverseOrientationTarget_holds,
    `Poincare4D.ActualOriginalIncomingOrientation.oldCrossParentInverseOrientationTarget_holds,
    `Poincare4D.ActualOriginalIncomingOrientation.incomingRootCrossPositiveCompatibilityTarget_holds,
    `Poincare4D.ActualOriginalIncomingOrientation.oldRootCrossPositiveCompatibilityTarget_holds,
    `Poincare4D.ActualOriginalIncomingOrientation.incomingJunctionCrossPositiveCompatibilityTarget_holds,
    `Poincare4D.ActualOriginalIncomingOrientation.oldJunctionCrossPositiveCompatibilityTarget_holds,
    `Poincare4D.ActualOriginalIncomingOrientation.incomingCP3BasePositiveCompatibilityTarget_holds,
    `Poincare4D.ActualOriginalIncomingOrientation.oldCP3BasePositiveCompatibilityTarget_holds,
    `Poincare4D.ActualOriginalIncomingOrientation.incomingJunctionJunctionPositiveCompatibilityTarget_holds,
    `Poincare4D.ActualOriginalIncomingOrientation.oldJunctionJunctionPositiveCompatibilityTarget_holds,
    `Poincare4D.ActualOriginalIncomingOrientation.incomingPositivePhysicalChangesTarget_holds]
  while !stack.isEmpty do
    let n := stack.back!
    stack := stack.pop
    unless seen.contains n do
      seen := seen.insert n
      let some ci := env.find? n | throwError "Unknown proof closure constant {n}"
      if ci.isUnsafe then throwError "Unsafe closure constant {n}"
      let vals : Array Expr := match ci with
        | .thmInfo v => #[v.value]
        | .defnInfo v => #[v.value]
        | .opaqueInfo v => #[v.value]
        | _ => #[]
      for e in vals.push ci.type do
        for k in e.getUsedConstants do
          unless seen.contains k do stack := stack.push k
  for n in #[`Poincare4D.ThreeStageSmoothAtlas.Incoming.ieFamily,
    `Poincare4D.ThreeStageSmoothAtlas.lChartedSpace,`Poincare4D.ThreeStageSmoothAtlas.lIsManifold,
    `DifferentialGeometry.ManifoldOrientation,`DifferentialGeometry.tangentChartEquiv,
    `Orientation.map_eq_iff_det_pos,`Poincare4D.ThreeStageSmoothAtlas.parentCoord,
    `Poincare4D.ThreeStageSmoothAtlas.det_pos,`Poincare4D.ThreeStageSmoothAtlas.hasDerivAt_gamma_t,
    `Poincare4D.ThreeStageSmoothAtlas.hasDerivAt_gamma_u,`Poincare4D.ThreeStageSmoothAtlas.normalAngle_add_v,
    `Poincare4D.ThreeStageSmoothAtlas.norm_expI,`LinearMap.det_toMatrix,
    `Poincare4D.ThreeStageSmoothAtlas.childCoord,`Poincare4D.ThreeStageSmoothAtlas.seamSrc,
    `Poincare4D.ThreeStageSmoothAtlas.contDiff_childCoord,`Poincare4D.ThreeStageSmoothAtlas.norm_eArg,
    `Poincare4D.ActualOriginalIncomingOrientation.hasDerivAt_incoming_eArg,
    `Poincare4D.ActualOriginalIncomingOrientation.child_coordinate_det_eq,
    `Poincare4D.ActualOriginalIncomingOrientation.child_coordinate_det_positive,
    `Poincare4D.ThreeStageSmoothAtlas.childInvJ,`Poincare4D.ThreeStageSmoothAtlas.childInvJ_childCoord,
    `Poincare4D.ThreeStageSmoothAtlas.childCoord_mem_domJ,`Poincare4D.ThreeStageSmoothAtlas.contDiffOn_childInvJ,
    `Poincare4D.ThreeStageSmoothAtlas.Incoming.child_j,`Poincare4D.ThreeStageSmoothAtlas.Incoming.jWin,
    `Poincare4D.ThreeStageSmoothAtlas.Incoming.jR_lt,`Poincare4D.ThreeStageSmoothAtlas.Incoming.seamDelta_pos,
    `Poincare4D.ThreeStageSmoothAtlas.childInv,`Poincare4D.ThreeStageSmoothAtlas.childInv_childCoord,
    `Poincare4D.ThreeStageSmoothAtlas.contDiffOn_childInv,
    `Poincare4D.ThreeStageSmoothAtlas.Incoming.child_seam,`Poincare4D.ThreeStageSmoothAtlas.Incoming.childR_lt,
    `Poincare4D.ThreeStageSmoothAtlas.Incoming.parentQ,`Poincare4D.ThreeStageSmoothAtlas.Incoming.par_seam,
    `Poincare4D.ThreeStageSmoothAtlas.Incoming.parentCoord_image_open,
    `Poincare4D.ThreeStageSmoothAtlas.seamSrc_facts,
    `Poincare4D.ActualOriginalIncomingOrientation.inverse_det_positive_of_actual_germ,
    `Poincare4D.ThreeStageSmoothAtlas.Incoming.childcp3_cross,
    `Poincare4D.ThreeStageSmoothAtlas.Incoming.cross_facts,
    `Poincare4D.ThreeStageSmoothAtlas.Incoming.win_cross_child,
    `Poincare4D.ThreeStageSmoothAtlas.Incoming.jParentQ,
    `Poincare4D.ThreeStageSmoothAtlas.Incoming.jParent_inverse,
    `Poincare4D.ThreeStageSmoothAtlas.Incoming.contDiffOn_jParent,
    `Poincare4D.ThreeStageSmoothAtlas.convex_jPar,
    `Poincare4D.ThreeStageSmoothAtlas.jDisk_jOut,
    `ContinuousLinearMap.continuous_det,`IsPreconnected.intermediate_value,
    `Poincare4D.ThreeStageSmoothAtlas.jParentQ,
    `Poincare4D.ThreeStageSmoothAtlas.jParent_inverse,
    `Poincare4D.ThreeStageSmoothAtlas.contDiffOn_jParent,
    `Poincare4D.ActualOriginalIncomingOrientation.positiveCompatOn_of_local,
    `Poincare4D.ActualOriginalIncomingOrientation.isOpen_physical_overlap,
    `Poincare4D.ActualOriginalIncomingOrientation.physical_comp_det_positive,
    `Poincare4D.ThreeStageSmoothAtlas.Incoming.seam_j_par,
    `Poincare4D.ThreeStageSmoothAtlas.Incoming.seam_j_child,
    `Poincare4D.ThreeStageSmoothAtlas.Incoming.seam_j_neg,
    `Poincare4D.ThreeStageSmoothAtlas.Incoming.jChart_eq_seamChart,
    `Poincare4D.ThreeStageSmoothAtlas.seam_j_par,
    `Poincare4D.ThreeStageSmoothAtlas.seam_j_child,
    `Poincare4D.ThreeStageSmoothAtlas.seam_j_neg,
    `Poincare4D.ThreeStageSmoothAtlas.jChart_eq_seamChart,
    `Poincare4D.ThreeStageSmoothAtlas.parentQ,
    `Poincare4D.ActualCrossParentPositiveDeterminant.crossParentCoordinateOrientationTarget_holds,
    `Poincare4D.ThreeStageSmoothAtlas.Incoming.par_cross,
    `Poincare4D.ThreeStageSmoothAtlas.Incoming.crossParentInv_crossParent,
    `Poincare4D.ThreeStageSmoothAtlas.Incoming.contDiffOn_crossParentInvD,
    `Poincare4D.ThreeStageSmoothAtlas.par_cross,
    `Poincare4D.ThreeStageSmoothAtlas.crossParentInv_crossParent,
    `Poincare4D.ThreeStageSmoothAtlas.contDiffOn_crossParentInvD,
    `Poincare4D.ThreeStageSmoothAtlas.patchCoord,
    `Poincare4D.ThreeStageSmoothAtlas.patchCoordInv,
    `Poincare4D.PlumbingPushOffLocalSigns.det_signedSwap,
    `Poincare4D.ThreeStageSmoothAtlas.Incoming.cross_j_par,
    `Poincare4D.ThreeStageSmoothAtlas.Incoming.cross_j_child,
    `Poincare4D.ThreeStageSmoothAtlas.Incoming.cross_j_neg,
    `Poincare4D.ThreeStageSmoothAtlas.Incoming.jChart_eq_crossChart,
    `Poincare4D.ThreeStageSmoothAtlas.cross_j_par,
    `Poincare4D.ThreeStageSmoothAtlas.cross_j_child,
    `Poincare4D.ThreeStageSmoothAtlas.cross_j_neg,
    `Poincare4D.ThreeStageSmoothAtlas.jChart_eq_crossChart,
    `Poincare4D.ActualBlockPositivePhysicalChanges.actualBlockPositivePhysicalChangesTarget_holds,
    `Poincare4D.ActualOriginalIncomingOrientation.positive_child_window_compatibility,
    `Poincare4D.ActualOriginalIncomingOrientation.positive_parent_block_coordinate_compatibility,
    `Poincare4D.ThreeStageSmoothAtlas.Incoming.par_j,
    `Poincare4D.ThreeStageSmoothAtlas.par_j,
    `Poincare4D.ThreeStageSmoothAtlas.child_seam,
    `Poincare4D.ThreeStageSmoothAtlas.childcp3_cross,
    `Poincare4D.ThreeStageSmoothAtlas.child_j,
    `Poincare4D.ActualOriginalIncomingOrientation.positiveCompatOn_trans_of_intermediate,
    `Poincare4D.ThreeStageSmoothAtlas.Incoming.jj_child,
    `Poincare4D.ThreeStageSmoothAtlas.Incoming.jSW_disj,
    `Poincare4D.ThreeStageSmoothAtlas.jj_child,
    `Poincare4D.ThreeStageSmoothAtlas.jSW_disj,
    `Poincare4D.ThreeStageSmoothAtlas.jChart_ne_child,
    `Poincare4D.ThreeStageSmoothAtlas.isOpenEmbedding_gMap,
    `Poincare4D.ThreeStageSmoothAtlas.Incoming.isOpenEmbedding_nMap0,
    `Poincare4D.ActualOriginalIncomingOrientation.positive_os_values,
    `Poincare4D.ActualOriginalIncomingOrientation.positive_las_values,
    `Poincare4D.ActualOriginalIncomingOrientation.positive_sa_values,
    `Poincare4D.ActualOriginalIncomingOrientation.positive_new_values,
    `Poincare4D.ActualOriginalIncomingOrientation.positive_old_new_values,
    `Poincare4D.ActualOriginalIncomingOrientation.positive_ie_values,
    `Poincare4D.ActualOriginalIncomingOrientation.positiveCompatOn_mono,
    `Poincare4D.ThreeStageSmoothAtlas.Incoming.nRsrc_sub,
    `Poincare4D.ThreeStageSmoothAtlas.Incoming.old_new_ne,
    `Poincare4D.ThreeStageSmoothAtlas.Incoming.nMap0_newKind,
    `Poincare4D.ActualLocalFamilyNativeOrientation.PositivePhysicalChanges] do
    unless seen.contains n do throwError "Actual leaf supplier missing {n}"
    liftIO <| IO.println s!"USES {n}"
  let goal := `Poincare4D.ActualOriginalIncomingOrientation.originalIncomingOrientationTarget
  let main := `Poincare4D.ActualOriginalIncomingOrientation.originalIncomingOrientationTarget_holds
  if (env.find? main).isSome then throwError "Partial receipt must be upgraded before claiming a final producer"
  liftIO <| IO.println s!"UNSUPPLIED {goal}"
  let child := `Poincare4D.ActualOriginalIncomingOrientation.childCoordinateSeamOrientationTarget_holds
  let ct := `Poincare4D.ActualOriginalIncomingOrientation.childCoordinateSeamOrientationTarget
  let some ci := env.find? child | throwError "Missing child producer"
  unless ci.type == mkConst ct do throwError "Frozen child type changed"
  liftIO <| IO.println s!"CHILD_SUPPLIED {child} {ct}"
  for (p,t) in #[
    (`Poincare4D.ActualOriginalIncomingOrientation.childInverseWindowOrientationTarget_holds,
      `Poincare4D.ActualOriginalIncomingOrientation.childInverseWindowOrientationTarget),
    (`Poincare4D.ActualOriginalIncomingOrientation.incomingChildJunctionSignsTarget_holds,
      `Poincare4D.ActualOriginalIncomingOrientation.incomingChildJunctionSignsTarget),
    (`Poincare4D.ActualOriginalIncomingOrientation.childInverseArcOrientationTarget_holds,
      `Poincare4D.ActualOriginalIncomingOrientation.childInverseArcOrientationTarget),
    (`Poincare4D.ActualOriginalIncomingOrientation.incomingChildSeamSignsTarget_holds,
      `Poincare4D.ActualOriginalIncomingOrientation.incomingChildSeamSignsTarget),
    (`Poincare4D.ActualOriginalIncomingOrientation.incomingParentSeamSignsTarget_holds,
      `Poincare4D.ActualOriginalIncomingOrientation.incomingParentSeamSignsTarget),
    (`Poincare4D.ActualOriginalIncomingOrientation.incomingChildCrossSignsTarget_holds,
      `Poincare4D.ActualOriginalIncomingOrientation.incomingChildCrossSignsTarget),
    (`Poincare4D.ActualOriginalIncomingOrientation.incomingJunctionParentOrientationTarget_holds,
      `Poincare4D.ActualOriginalIncomingOrientation.incomingJunctionParentOrientationTarget),
    (`Poincare4D.ActualOriginalIncomingOrientation.incomingJunctionParentInverseOrientationTarget_holds,
      `Poincare4D.ActualOriginalIncomingOrientation.incomingJunctionParentInverseOrientationTarget),
    (`Poincare4D.ActualOriginalIncomingOrientation.oldJunctionParentOrientationTarget_holds,
      `Poincare4D.ActualOriginalIncomingOrientation.oldJunctionParentOrientationTarget),
    (`Poincare4D.ActualOriginalIncomingOrientation.oldJunctionParentInverseOrientationTarget_holds,
      `Poincare4D.ActualOriginalIncomingOrientation.oldJunctionParentInverseOrientationTarget),
    (`Poincare4D.ActualOriginalIncomingOrientation.incomingJunctionSeamPositiveCompatibilityTarget_holds,
      `Poincare4D.ActualOriginalIncomingOrientation.incomingJunctionSeamPositiveCompatibilityTarget),
    (`Poincare4D.ActualOriginalIncomingOrientation.oldParentSeamInverseOrientationTarget_holds,
      `Poincare4D.ActualOriginalIncomingOrientation.oldParentSeamInverseOrientationTarget),
    (`Poincare4D.ActualOriginalIncomingOrientation.oldJunctionSeamPositiveCompatibilityTarget_holds,
      `Poincare4D.ActualOriginalIncomingOrientation.oldJunctionSeamPositiveCompatibilityTarget),
    (`Poincare4D.ActualOriginalIncomingOrientation.incomingCrossParentInverseOrientationTarget_holds,
      `Poincare4D.ActualOriginalIncomingOrientation.incomingCrossParentInverseOrientationTarget),
    (`Poincare4D.ActualOriginalIncomingOrientation.oldCrossParentInverseOrientationTarget_holds,
      `Poincare4D.ActualOriginalIncomingOrientation.oldCrossParentInverseOrientationTarget),
    (`Poincare4D.ActualOriginalIncomingOrientation.incomingRootCrossPositiveCompatibilityTarget_holds,
      `Poincare4D.ActualOriginalIncomingOrientation.incomingRootCrossPositiveCompatibilityTarget),
    (`Poincare4D.ActualOriginalIncomingOrientation.oldRootCrossPositiveCompatibilityTarget_holds,
      `Poincare4D.ActualOriginalIncomingOrientation.oldRootCrossPositiveCompatibilityTarget),
    (`Poincare4D.ActualOriginalIncomingOrientation.incomingJunctionCrossPositiveCompatibilityTarget_holds,
      `Poincare4D.ActualOriginalIncomingOrientation.incomingJunctionCrossPositiveCompatibilityTarget),
    (`Poincare4D.ActualOriginalIncomingOrientation.oldJunctionCrossPositiveCompatibilityTarget_holds,
      `Poincare4D.ActualOriginalIncomingOrientation.oldJunctionCrossPositiveCompatibilityTarget),
    (`Poincare4D.ActualOriginalIncomingOrientation.incomingCP3BasePositiveCompatibilityTarget_holds,
      `Poincare4D.ActualOriginalIncomingOrientation.incomingCP3BasePositiveCompatibilityTarget),
    (`Poincare4D.ActualOriginalIncomingOrientation.oldCP3BasePositiveCompatibilityTarget_holds,
      `Poincare4D.ActualOriginalIncomingOrientation.oldCP3BasePositiveCompatibilityTarget),
    (`Poincare4D.ActualOriginalIncomingOrientation.incomingJunctionJunctionPositiveCompatibilityTarget_holds,
      `Poincare4D.ActualOriginalIncomingOrientation.incomingJunctionJunctionPositiveCompatibilityTarget),
    (`Poincare4D.ActualOriginalIncomingOrientation.oldJunctionJunctionPositiveCompatibilityTarget_holds,
      `Poincare4D.ActualOriginalIncomingOrientation.oldJunctionJunctionPositiveCompatibilityTarget)] do
    let some ci := env.find? p | throwError "Missing actual physical overlap producer {p}"
    unless ci.type == mkConst t do throwError "Frozen physical overlap type changed {p}"
    liftIO <| IO.println s!"OVERLAP_SUPPLIED {p} {t}"
  let physical := `Poincare4D.ActualOriginalIncomingOrientation.incomingPositivePhysicalChangesTarget_holds
  let physicalTarget := `Poincare4D.ActualOriginalIncomingOrientation.incomingPositivePhysicalChangesTarget
  let some pci := env.find? physical | throwError "Missing full actual PHYSICAL producer"
  unless pci.type == mkConst physicalTarget do throwError "Frozen full PHYSICAL target type changed"
  liftIO <| IO.println s!"PHYSICAL_SUPPLIED {physical} {physicalTarget}"
  liftIO <| IO.println s!"PHYSICAL_ALL {count} private {priv} generated {gen} CLOSURE {seen.size} STD3 {allowed}"
