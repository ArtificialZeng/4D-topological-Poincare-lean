import OriginalFiniteCollarForget
import Lean

noncomputable section
set_option autoImplicit false
namespace Poincare4D.ActualOriginalFiniteCollarsGate
open Poincare4D.ActualOriginalFiniteCollars
theorem gate_actual_original_inputs : originalFiniteCollarPairTarget := originalFiniteCollarPairTarget_holds
example : controlledCollarShrinkTarget := controlledCollarShrinkTarget_holds
example : finiteOriginalCollarsTarget := finiteOriginalCollarsTarget_holds
example : originalFiniteCollarFromReadyTarget := originalFiniteCollarFromReadyTarget_holds
example := originalFiniteCollarCapReady_forget
example := originalFiniteCollarCapPair_forget
end Poincare4D.ActualOriginalFiniteCollarsGate

open Lean Elab Command in
run_cmd do
  let env := (← getEnv).setExporting false
  let allowed : Array Name := #[`propext, `Classical.choice, `Quot.sound]
  let owned : Array Name := #[`ControlledCollarShrinkTarget, `FiniteOriginalCollarTarget, `OriginalFiniteCollarTarget, `ControlledCollarRoomCore, `ControlledCollarShrinkCore, `OriginalBranchGeometryCore, `OriginalBranchSeparationCore, `FiniteDisjointCollarCore, `OriginalBranchPacketSupply, `OriginalFiniteCollarCore, `OriginalFiniteCollarMain, `OriginalFiniteCollarForget, `AuditOriginalFiniteCollar]
  let mut count := 0
  let mut privateCount := 0
  let mut generated := 0
  let mut moduleCounts : Std.HashMap Name Nat := {}
  for (n,ci) in env.constants.toList do
    let m := match env.getModuleIdxFor? n with
      | some i => env.header.moduleNames[i.toNat]!
      | none => `AuditOriginalFiniteCollar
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
  let mut stack : Array Name := #[`Poincare4D.ActualOriginalFiniteCollars.originalFiniteCollarPairTarget_holds]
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
    `Poincare4D.ActualOriginalAttachingCollar.originalAttachingCollarPairTarget_holds,
    `Poincare4D.ActualOriginalFiniteCollars.produce_controlled_room,
    `Poincare4D.ActualOriginalFiniteCollars.produce_controlled_collar_shrink,
    `Poincare4D.ActualOriginalFiniteCollars.bundleZeroParameter,
    `Poincare4D.ActualOriginalFiniteCollars.bundle_core_zero,
    `Poincare4D.ActualOriginalFiniteCollars.bundle_core_chart,
    `Poincare4D.ActualOriginalFiniteCollars.bundle_core_cell,
    `Poincare4D.ActualOriginalFiniteCollars.bundle_core_compact,
    `Poincare4D.ActualOriginalFiniteCollars.branch_radius_eq,
    `Poincare4D.ActualOriginalFiniteCollars.branch_chart_eq,
    `Poincare4D.ActualOriginalFiniteCollars.branch_cell_eq,
    `Poincare4D.ActualOriginalFiniteCollars.branch_side_eq,
    `Poincare4D.ActualOriginalFiniteCollars.original_branch_chart,
    `Poincare4D.ActualOriginalFiniteCollars.original_branch_cell,
    `Poincare4D.ActualOriginalFiniteCollars.original_branch_index_finite,
    `Poincare4D.ActualOriginalFiniteCollars.scaled_circle_ne_zero,
    `Poincare4D.ActualOriginalFiniteCollars.distinct_axis_circles,
    `Poincare4D.ActualOriginalFiniteCollars.original_core_disjoint,
    `Poincare4D.ActualOriginalFiniteCollars.finite_compact_open_separation,
    `Poincare4D.ActualOriginalFiniteCollars.finiteOriginalCollarsTarget_holds,
    `Poincare4D.ActualOriginalFiniteCollars.selected_packet_from_actual_ready,
    `Poincare4D.ActualOriginalFiniteCollars.actual_original_branch_packets,
    `Poincare4D.ActualOriginalFiniteCollars.originalFiniteCollarFromReadyTarget_holds,
    `Poincare4D.ActualOriginalFiniteCollars.parameterInclusion,
    `Poincare4D.ActualOriginalFiniteCollars.branchBundle,
    `Poincare4D.ActualImmersedNormalThickening.compact_source_normal_radius,
    `ContinuousOn.isOpen_inter_preimage,
    `Poincare4D.ActualOriginalFootCell.footCircle_surjective,
    `Poincare4D.ActualOriginalAttachingCollar.collar_radial_distance,
    `Poincare4D.ActualOriginalJointPlumbing.JointFinitePlumbing.cells_disjoint,
    `SeparatedNhds.of_isCompact_isCompact,
    `Pairwise.exists_mem_filter_basis_of_disjoint,
    `hasBasis_nhdsSet,
    `Poincare4D.ActualOriginalFootCell.ambient_product_continuous,
    `Poincare4D.ActualOriginalAttachingCollar.actual_collar_embedding,
    `Poincare4D.ActualOriginalAttachingCollar.collar_cell_iff,
    `Poincare4D.ActualOriginalAttachingCollar.collar_frontier_iff,
    `Poincare4D.ActualOriginalAttachingCollar.collar_circle_recovery,
    `Poincare4D.ActualOriginalFootProduct.FootProductReparam.ambient_zero]
  for n in required do
    unless seen.contains n do throwError "Actual supplier missing from proof closure: {n}"
    liftIO <| IO.println s!"USES {n}"
  for (p,t) in #[
      (`Poincare4D.ActualOriginalFiniteCollars.controlledCollarShrinkTarget_holds,
        `Poincare4D.ActualOriginalFiniteCollars.controlledCollarShrinkTarget),
      (`Poincare4D.ActualOriginalFiniteCollars.finiteOriginalCollarsTarget_holds,
        `Poincare4D.ActualOriginalFiniteCollars.finiteOriginalCollarsTarget),
      (`Poincare4D.ActualOriginalFiniteCollars.originalFiniteCollarFromReadyTarget_holds,
        `Poincare4D.ActualOriginalFiniteCollars.originalFiniteCollarFromReadyTarget),
      (`Poincare4D.ActualOriginalFiniteCollars.originalFiniteCollarPairTarget_holds,
        `Poincare4D.ActualOriginalFiniteCollars.originalFiniteCollarPairTarget)] do
    let some ci := env.find? p | throwError "Missing producer {p}"
    unless ci.type == mkConst t do throwError "Frozen type changed: {p}"
    liftIO <| IO.println s!"SUPPLIED {p} {t}"
  liftIO <| IO.println s!"ALL {count} private {privateCount} generated {generated} CLOSURE {seen.size} STD3 {allowed}"
