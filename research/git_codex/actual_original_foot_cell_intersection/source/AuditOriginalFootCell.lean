import OriginalFootCellForget
import Lean

noncomputable section
set_option autoImplicit false
namespace Poincare4D.ActualOriginalFootCellGate
open Poincare4D.ActualOriginalFootCell
theorem gate_actual_original_inputs : originalFootCellPairTarget := originalFootCellPairTarget_holds
example : footCellAttachmentTarget := footCellAttachmentTarget_holds
example : footResidualOverlapTarget := footResidualOverlapTarget_holds
example : originalFootCellFromReadyTarget := originalFootCellFromReadyTarget_holds
example := originalFootCellCapReady_forget
example := originalFootCellCapPair_forget
end Poincare4D.ActualOriginalFootCellGate

open Lean Elab Command in
run_cmd do
  let env := (← getEnv).setExporting false
  let allowed : Array Name := #[`propext, `Classical.choice, `Quot.sound]
  let owned : Array Name := #[`FootCellAttachmentTarget, `OriginalFootCellTarget, `FootCellStrictCutCore, `FootCellChartCore, `FootCircleParameterCore, `FootMarkedTorusCore, `FootResidualOverlapCore, `OriginalFootCellSupply, `OriginalFootCellCore, `OriginalFootCellMain, `OriginalFootCellForget, `AuditOriginalFootCell]
  let mut count := 0
  let mut privateCount := 0
  let mut generated := 0
  let mut moduleCounts : Std.HashMap Name Nat := {}
  for (n,ci) in env.constants.toList do
    let m := match env.getModuleIdxFor? n with
      | some i => env.header.moduleNames[i.toNat]!
      | none => `AuditOriginalFootCell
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
  let mut stack : Array Name := #[`Poincare4D.ActualOriginalFootCell.originalFootCellPairTarget_holds]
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
    `Poincare4D.ActualOriginalFootProduct.originalFootProductPairTarget_holds,
    `Poincare4D.ActualOriginalFootCell.produce_strict_normal_cut,
    `Poincare4D.ActualOriginalFootCell.original_cell_isImage,
    `OpenPartialHomeomorph.IsImage.frontier,
    `Poincare4D.ActualOriginalFootCell.normalized_closedPolydisk,
    `Poincare4D.ActualOriginalFootCell.normalized_frontier_strict,
    `Poincare4D.ActualOriginalFootCell.product_point_in_chart,
    `Poincare4D.ActualOriginalFootCell.actual_cell_preimage,
    `Poincare4D.ActualOriginalFootCell.actual_frontier_preimage,
    `Poincare4D.ActualOriginalFootCell.footCircle_sphere,
    `Poincare4D.ActualOriginalFootCell.footCircle_injective,
    `Poincare4D.ActualOriginalFootCell.footCircle_surjective,
    `Poincare4D.ActualOriginalFootCell.marked_foot_embedding,
    `Poincare4D.ActualOriginalFootCell.marked_foot_chart,
    `Poincare4D.ActualOriginalFootCell.marked_foot_zero,
    `Poincare4D.ActualOriginalFootCell.marked_foot_range,
    `Poincare4D.ActualOriginalFootCell.ambient_product_continuous,
    `Poincare4D.ActualOriginalFootCell.ambient_product_injOn,
    `Poincare4D.ActualOriginalFootCell.produce_foot_cell_attachment,
    `Poincare4D.ActualOriginalFootCell.produce_foot_residual_overlap,
    `ContinuousOn.isOpen_inter_preimage,
    `Poincare4D.ActualImmersedNormalThickening.compact_source_normal_radius,
    `Poincare4D.ActualOriginalFootProduct.FootProductReparam.chart_product,
    `Poincare4D.ActualOriginalFootProduct.FootProductReparam.zero,
    `Poincare4D.ActualOriginalFootProduct.FootProductReparam.K_maps,
    `Poincare4D.ActualOriginalFootProduct.FootProductReparam.reverse_left,
    `Poincare4D.ActualOriginalFootProduct.FootProductReparam.reverse_right,
    `Poincare4D.ActualOriginalFootCell.cell_ready_of_product,
    `Poincare4D.ActualOriginalFootCell.all_original_foot_cells,
    `Poincare4D.ActualOriginalFootCell.originalFootCellFromReadyTarget_holds]
  for n in required do
    unless seen.contains n do throwError "Actual supplier missing from proof closure: {n}"
    liftIO <| IO.println s!"USES {n}"
  for (p,t) in #[
      (`Poincare4D.ActualOriginalFootCell.footCellAttachmentTarget_holds,
        `Poincare4D.ActualOriginalFootCell.footCellAttachmentTarget),
      (`Poincare4D.ActualOriginalFootCell.footResidualOverlapTarget_holds,
        `Poincare4D.ActualOriginalFootCell.footResidualOverlapTarget),
      (`Poincare4D.ActualOriginalFootCell.originalFootCellFromReadyTarget_holds,
        `Poincare4D.ActualOriginalFootCell.originalFootCellFromReadyTarget),
      (`Poincare4D.ActualOriginalFootCell.originalFootCellPairTarget_holds,
        `Poincare4D.ActualOriginalFootCell.originalFootCellPairTarget)] do
    let some ci := env.find? p | throwError "Missing producer {p}"
    unless ci.type == mkConst t do throwError "Frozen type changed: {p}"
    liftIO <| IO.println s!"SUPPLIED {p} {t}"
  liftIO <| IO.println s!"ALL {count} private {privateCount} generated {generated} CLOSURE {seen.size} STD3 {allowed}"
