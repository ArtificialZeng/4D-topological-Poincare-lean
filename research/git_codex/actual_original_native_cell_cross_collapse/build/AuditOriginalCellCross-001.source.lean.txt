import OriginalCellCrossForget
import Lean

noncomputable section
set_option autoImplicit false
namespace Poincare4D.ActualNativeCellCollapseGate
open Poincare4D.ActualNativeCellCollapse
theorem gate_original : originalCellCrossPairTarget := originalCellCrossPairTarget_holds
example : nativeCrossCollapseTarget := nativeCrossCollapseTarget_holds
example : jointCellCollapseTarget := jointCellCollapseTarget_holds
example : thinCollarCollapseTarget := thinCollarCollapseTarget_holds
example : allOriginalCrossCollapsesTarget := allOriginalCrossCollapsesTarget_holds
example : originalCellCrossFromReadyTarget := originalCellCrossFromReadyTarget_holds
example : originalCellCrossPairTarget := originalCellCrossPairTarget_holds
example : originalCellCrossForgetTarget := originalCellCrossForgetTarget_holds
example : originalCellCrossPairForgetTarget := originalCellCrossPairForgetTarget_holds
end Poincare4D.ActualNativeCellCollapseGate

open Lean Elab Command in
run_cmd do
  let env := (← getEnv).setExporting false
  let allowed : Array Name := #[`propext, `Classical.choice, `Quot.sound]
  let owned : Array Name := #[`AuditOriginalCellCross, `CollarCrossFormulaCore, `CrossContinuityCore, `CrossHomotopyCore, `CrossWeightCore, `DominantCollarControlCore, `JointCellCollapseCore, `JointCellCollapseTarget, `JointCellModelsCore, `NativeCrossCollapseMain, `NativeCrossCollapseTarget, `OriginalCellCrossCore, `OriginalCellCrossForget, `OriginalCellCrossForgetTarget, `OriginalCellCrossMain, `OriginalCellCrossTarget, `OriginalCrossCollarCore, `OriginalCrossCollarTarget, `OriginalCrossGeometryCore, `ThinCollarCollapseCore, `ThinCollarCollapseTarget]
  let mut count := 0
  let mut privateCount := 0
  let mut generated := 0
  let mut moduleCounts : Std.HashMap Name Nat := {}
  for (n,ci) in env.constants.toList do
    let m := match env.getModuleIdxFor? n with
      | some i => env.header.moduleNames[i.toNat]!
      | none => `AuditOriginalCellCross
    if owned.contains m then
      let axs ← collectAxioms n
      unless axs.all allowed.contains do throwError "Nonstandard axioms {n}: {axs}"
      if ci.isAxiom || ci.isUnsafe || ci.isPartial || (Lean.Compiler.getImplementedBy? env n).isSome then
        throwError "Unaccepted declaration {n}"
      count := count+1
      if isPrivateName n then privateCount := privateCount+1
      if n.isInternalDetail then generated := generated+1
      moduleCounts := moduleCounts.insert m (moduleCounts.getD m 0+1)
      liftIO <| IO.println s!"AUDIT {m} {n} {axs}"
  for m in owned do
    if moduleCounts.getD m 0 == 0 then throwError "Missing owned module {m}"
  let mut seen : Std.HashSet Name := {}
  let mut stack : Array Name := #[`Poincare4D.ActualNativeCellCollapse.originalCellCrossPairTarget_holds, `Poincare4D.ActualNativeCellCollapse.originalCellCrossPairForgetTarget_holds]
  while !stack.isEmpty do
    let n := stack.back!
    stack := stack.pop
    unless seen.contains n do
      seen := seen.insert n
      let some ci := env.find? n | throwError "Unknown closure constant {n}"
      if ci.isUnsafe then throwError "Unsafe in transitive closure: {n}"
      let vals : Array Expr := match ci with
        | .thmInfo v => #[v.value]
        | .defnInfo v => #[v.value]
        | .opaqueInfo v => #[v.value]
        | _ => #[]
      for e in vals.push ci.type do
        for k in e.getUsedConstants do
          unless seen.contains k do stack := stack.push k
  let required : Array Name := #[
    `Poincare4D.ActualNativeCellCollapse.cross_weight_nonneg,
    `Poincare4D.ActualNativeCellCollapse.cross_weight_le_one,
    `Poincare4D.ActualNativeCellCollapse.cross_weight_zero_of_le,
    `Poincare4D.ActualNativeCellCollapse.cross_weight_one_of_double,
    `Poincare4D.ActualNativeCellCollapse.cross_norm_decreases,
    `Poincare4D.ActualNativeCellCollapse.cross_maps_axes,
    `Poincare4D.ActualNativeCellCollapse.cross_left_retraction,
    `Poincare4D.ActualNativeCellCollapse.cross_right_retraction,
    `Poincare4D.ActualNativeCellCollapse.cross_fixed,
    `Poincare4D.ActualNativeCellCollapse.cross_norm_le,
    `Poincare4D.ActualNativeCellCollapse.cross_continuous_at_zero,
    `Poincare4D.ActualNativeCellCollapse.cross_retraction_continuous,
    `Poincare4D.ActualNativeCellCollapse.cross_homotopy_continuous,
    `Poincare4D.ActualNativeCellCollapse.cross_left_homotopy,
    `Poincare4D.ActualNativeCellCollapse.cross_right_homotopy,
    `Poincare4D.ActualNativeCellCollapse.cross_homotopy_norm,
    `Poincare4D.ActualNativeCellCollapse.cross_homotopy_closed,
    `Poincare4D.ActualNativeCellCollapse.actualJointModels,
    `Poincare4D.ActualNativeCellCollapse.cell_conjugate_continuous,
    `Poincare4D.ActualNativeCellCollapse.cell_conjugate_model,
    `Poincare4D.ActualNativeCellCollapse.original_iff_axis,
    `Poincare4D.ActualNativeCellCollapse.cell_conjugate_fixed,
    `Poincare4D.ActualNativeCellCollapse.cell_conjugate_endpoint,
    `Poincare4D.ActualNativeCellCollapse.cell_conjugate_range,
    `Poincare4D.ActualNativeCellCollapse.produce_joint_cell_collapse,
    `Poincare4D.ActualNativeCellCollapse.dominant_controlled_shrink,
    `Poincare4D.ActualNativeCellCollapse.collar_chart_source,
    `Poincare4D.ActualNativeCellCollapse.collar_interior_cut,
    `Poincare4D.ActualNativeCellCollapse.collar_native_cross_formula,
    `Poincare4D.ActualNativeCellCollapse.collar_physical_cross_formula,
    `Poincare4D.ActualNativeCellCollapse.produce_thin_collar_collapse,
    `Poincare4D.ActualNativeCellCollapse.original_collar_cell_agreement,
    `Poincare4D.ActualNativeCellCollapse.original_thin_support_old,
    `Poincare4D.ActualNativeCellCollapse.produce_all_original_cross_collapses,
    `Poincare4D.ActualNativeCellCollapse.originalCellCrossFromReadyTarget_holds,
    `Poincare4D.ActualOriginalClosedMixedPairs.closedMixedCellHomeomorph,
    `Poincare4D.ActualOriginalClosedMixedPairs.closedMixedCellHomeomorph_apply,
    `Poincare4D.ActualOriginalFiniteCollars.produce_controlled_collar_shrink,
    `Poincare4D.ActualOriginalFiniteCollars.bundle_core_chart,
    `Poincare4D.ActualOriginalFiniteCollars.bundle_core_cell,
    `Poincare4D.ActualOriginalFiniteCollars.branchBundle,
    `Poincare4D.ActualOriginalPlumbingNormalLoop.FullFootRoom.image_chart,
    `Poincare4D.ActualOriginalFootProduct.FootProductReparam.K_maps,
    `Poincare4D.ActualOriginalAttachingCollar.TwoSidedAttachingCollar.chart_identity,
    `Poincare4D.ActualNativeNormalLinearization.originalNativeLinearizationPairTarget_holds]
  for n in required do
    unless seen.contains n do throwError "Actual supplier missing from proof closure: {n}"
    liftIO <| IO.println s!"USES {n}"
  for (p,t) in #[
      (`Poincare4D.ActualNativeCellCollapse.nativeCrossCollapseTarget_holds,
        `Poincare4D.ActualNativeCellCollapse.nativeCrossCollapseTarget),
      (`Poincare4D.ActualNativeCellCollapse.jointCellCollapseTarget_holds,
        `Poincare4D.ActualNativeCellCollapse.jointCellCollapseTarget),
      (`Poincare4D.ActualNativeCellCollapse.thinCollarCollapseTarget_holds,
        `Poincare4D.ActualNativeCellCollapse.thinCollarCollapseTarget),
      (`Poincare4D.ActualNativeCellCollapse.allOriginalCrossCollapsesTarget_holds,
        `Poincare4D.ActualNativeCellCollapse.allOriginalCrossCollapsesTarget),
      (`Poincare4D.ActualNativeCellCollapse.originalCellCrossFromReadyTarget_holds,
        `Poincare4D.ActualNativeCellCollapse.originalCellCrossFromReadyTarget),
      (`Poincare4D.ActualNativeCellCollapse.originalCellCrossPairTarget_holds,
        `Poincare4D.ActualNativeCellCollapse.originalCellCrossPairTarget),
      (`Poincare4D.ActualNativeCellCollapse.originalCellCrossForgetTarget_holds,
        `Poincare4D.ActualNativeCellCollapse.originalCellCrossForgetTarget),
      (`Poincare4D.ActualNativeCellCollapse.originalCellCrossPairForgetTarget_holds,
        `Poincare4D.ActualNativeCellCollapse.originalCellCrossPairForgetTarget)] do
    let some ci := env.find? p | throwError "Missing producer {p}"
    unless ci.type == mkConst t do throwError "Frozen type changed: {p}"
    liftIO <| IO.println s!"SUPPLIED {p} {t}"
  liftIO <| IO.println s!"ALL {count} private {privateCount} generated {generated} CLOSURE {seen.size} STD3 {allowed}"
