import OriginalAttachingCollarForget
import Lean

noncomputable section
set_option autoImplicit false
namespace Poincare4D.ActualOriginalAttachingCollarGate
open Poincare4D.ActualOriginalAttachingCollar
theorem gate_actual_original_inputs : originalAttachingCollarPairTarget := originalAttachingCollarPairTarget_holds
example : attachingCollarRoomTarget := attachingCollarRoomTarget_holds
example : twoSidedAttachingCollarTarget := twoSidedAttachingCollarTarget_holds
example : originalAttachingCollarFromReadyTarget := originalAttachingCollarFromReadyTarget_holds
example := originalAttachingCollarCapReady_forget
example := originalAttachingCollarCapPair_forget
end Poincare4D.ActualOriginalAttachingCollarGate

open Lean Elab Command in
run_cmd do
  let env := (← getEnv).setExporting false
  let allowed : Array Name := #[`propext, `Classical.choice, `Quot.sound]
  let owned : Array Name := #[`AttachingCollarTarget, `OriginalAttachingCollarTarget, `CollarRadialParameterCore, `AttachingCollarRoomCore, `AttachingCollarGeometryCore, `AttachingCollarEmbeddingCore, `AttachingCollarRecoveryCore, `TwoSidedAttachingCollarCore, `OriginalAttachingCollarSupply, `OriginalAttachingCollarCore, `OriginalAttachingCollarMain, `OriginalAttachingCollarForget, `AuditOriginalAttachingCollar]
  let mut count := 0
  let mut privateCount := 0
  let mut generated := 0
  let mut moduleCounts : Std.HashMap Name Nat := {}
  for (n,ci) in env.constants.toList do
    let m := match env.getModuleIdxFor? n with
      | some i => env.header.moduleNames[i.toNat]!
      | none => `AuditOriginalAttachingCollar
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
  let mut stack : Array Name := #[`Poincare4D.ActualOriginalAttachingCollar.originalAttachingCollarPairTarget_holds]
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
    `Poincare4D.ActualOriginalFootCell.originalFootCellPairTarget_holds,
    `Poincare4D.ActualOriginalAttachingCollar.collar_radial_norm,
    `Poincare4D.ActualOriginalAttachingCollar.collar_radial_distance,
    `Poincare4D.ActualOriginalAttachingCollar.collarSource_continuous,
    `Poincare4D.ActualOriginalAttachingCollar.collarSource_injective,
    `Poincare4D.ActualOriginalAttachingCollar.produce_attaching_collar_room,
    `Poincare4D.ActualOriginalAttachingCollar.collar_chart_identity,
    `Poincare4D.ActualOriginalAttachingCollar.collar_normalized_identity,
    `Poincare4D.ActualOriginalAttachingCollar.collar_zero_core,
    `Poincare4D.ActualOriginalAttachingCollar.collar_old_torus_mark,
    `Poincare4D.ActualOriginalAttachingCollar.collar_cell_iff,
    `Poincare4D.ActualOriginalAttachingCollar.collar_frontier_iff,
    `Poincare4D.ActualOriginalAttachingCollar.collar_frontier_range,
    `Poincare4D.ActualOriginalAttachingCollar.actual_collar_continuous,
    `Poincare4D.ActualOriginalAttachingCollar.actual_collar_injective,
    `Poincare4D.ActualOriginalAttachingCollar.actual_collar_embedding,
    `Poincare4D.ActualOriginalAttachingCollar.actual_collar_compact,
    `Poincare4D.ActualOriginalAttachingCollar.collar_normalized_tangent_norm,
    `Poincare4D.ActualOriginalAttachingCollar.collar_radial_recovery,
    `Poincare4D.ActualOriginalAttachingCollar.collar_circle_recovery,
    `Poincare4D.ActualOriginalAttachingCollar.collar_normal_recovery,
    `Poincare4D.ActualOriginalAttachingCollar.collar_parameter_left,
    `Poincare4D.ActualOriginalAttachingCollar.collar_parameter_right,
    `Poincare4D.ActualOriginalAttachingCollar.produce_two_sided_attaching_collar,
    `Poincare4D.ActualOriginalAttachingCollar.collar_ready_of_cells,
    `Poincare4D.ActualOriginalAttachingCollar.all_original_attaching_collars,
    `Poincare4D.ActualOriginalAttachingCollar.originalAttachingCollarFromReadyTarget_holds,
    `Poincare4D.ActualOriginalFootCell.FootCellAttachment.cell_preimage,
    `Poincare4D.ActualOriginalFootCell.FootCellAttachment.frontier_preimage,
    `Poincare4D.ActualOriginalFootCell.FootCellAttachment.normal_bound,
    `Poincare4D.ActualOriginalFootCell.FootResidualOverlap.source_subset,
    `Poincare4D.ActualOriginalFootCell.FootResidualOverlap.old_domain,
    `Poincare4D.ActualOriginalFootCell.FootResidualOverlap.parameter_left,
    `Poincare4D.ActualOriginalFootCell.FootResidualOverlap.parameter_right,
    `Poincare4D.ActualOriginalFootProduct.FootProductReparam.chart_product,
    `Poincare4D.ActualOriginalFootProduct.FootProductReparam.ambient_zero]
  for n in required do
    unless seen.contains n do throwError "Actual supplier missing from proof closure: {n}"
    liftIO <| IO.println s!"USES {n}"
  for (p,t) in #[
      (`Poincare4D.ActualOriginalAttachingCollar.attachingCollarRoomTarget_holds,
        `Poincare4D.ActualOriginalAttachingCollar.attachingCollarRoomTarget),
      (`Poincare4D.ActualOriginalAttachingCollar.twoSidedAttachingCollarTarget_holds,
        `Poincare4D.ActualOriginalAttachingCollar.twoSidedAttachingCollarTarget),
      (`Poincare4D.ActualOriginalAttachingCollar.originalAttachingCollarFromReadyTarget_holds,
        `Poincare4D.ActualOriginalAttachingCollar.originalAttachingCollarFromReadyTarget),
      (`Poincare4D.ActualOriginalAttachingCollar.originalAttachingCollarPairTarget_holds,
        `Poincare4D.ActualOriginalAttachingCollar.originalAttachingCollarPairTarget)] do
    let some ci := env.find? p | throwError "Missing producer {p}"
    unless ci.type == mkConst t do throwError "Frozen type changed: {p}"
    liftIO <| IO.println s!"SUPPLIED {p} {t}"
  liftIO <| IO.println s!"ALL {count} private {privateCount} generated {generated} CLOSURE {seen.size} STD3 {allowed}"
