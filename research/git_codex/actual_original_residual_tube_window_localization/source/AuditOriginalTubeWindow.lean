import OriginalTubeWindowForget
import Lean

noncomputable section
set_option autoImplicit false
namespace Poincare4D.ActualOriginalTubeWindowsGate
open Poincare4D.ActualOriginalTubeWindows
theorem gate_actual_original_inputs : originalTubeWindowPairTarget := originalTubeWindowPairTarget_holds
example : existingTubeRefinementTarget := existingTubeRefinementTarget_holds
example : residualTubeWindowTarget := residualTubeWindowTarget_holds
example : originalTubeWindowFromReadyTarget := originalTubeWindowFromReadyTarget_holds
example := originalTubeWindowCapReady_forget
example := originalTubeWindowCapPair_forget
end Poincare4D.ActualOriginalTubeWindowsGate

open Lean Elab Command in
run_cmd do
  let env := (← getEnv).setExporting false
  let allowed : Array Name := #[`propext, `Classical.choice, `Quot.sound]
  let owned : Array Name := #[`ExistingTubeRefinementTarget, `ResidualTubeWindowTarget, `OriginalTubeWindowTarget, `ExistingTubeRefinementCore, `WindowOwnershipCore, `BoundaryWindowSupplyCore, `WholeTubeLocalizationCore, `InnerCommonCollarCore, `ResidualTubeWindowCore, `OriginalTubeWindowCore, `OriginalTubeWindowMain, `OriginalTubeWindowForget, `AuditOriginalTubeWindow]
  let mut count := 0
  let mut privateCount := 0
  let mut generated := 0
  let mut moduleCounts : Std.HashMap Name Nat := {}
  for (n,ci) in env.constants.toList do
    let m := match env.getModuleIdxFor? n with
      | some i => env.header.moduleNames[i.toNat]!
      | none => `AuditOriginalTubeWindow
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
  let mut stack : Array Name := #[`Poincare4D.ActualOriginalTubeWindows.originalTubeWindowPairTarget_holds]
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
    `Poincare4D.ActualOriginalTubeWindows.existingTubeRefinementTarget_holds,
    `Poincare4D.ActualOriginalTubeWindows.actual_tube_image_open,
    `Poincare4D.ActualOriginalTubeWindows.zero_inside_actual_tube,
    `Poincare4D.ActualOriginalTubeWindows.actual_tube_image_in,
    `Poincare4D.ActualOriginalTubeWindows.bundle_core_range,
    `Poincare4D.ActualOriginalTubeWindows.window_in_plumbing_neighborhood,
    `Poincare4D.ActualOriginalTubeWindows.window_in_old_tube,
    `Poincare4D.ActualOriginalTubeWindows.branch_neighborhood_eq,
    `Poincare4D.ActualOriginalTubeWindows.old_window_in_neighborhood,
    `Poincare4D.ActualOriginalTubeWindows.old_window_in_owner_tube,
    `Poincare4D.ActualOriginalTubeWindows.branch_sphere_in_window,
    `Poincare4D.ActualOriginalTubeWindows.window_mem_matching,
    `Poincare4D.ActualOriginalTubeWindows.joint_cell_in_neighborhood,
    `Poincare4D.ActualOriginalTubeWindows.cap_boundary_in_windows,
    `Poincare4D.ActualOriginalTubeWindows.opposing_boundary_in_windows,
    `Poincare4D.ActualOriginalTubeWindows.matching_subset_window_union,
    `Poincare4D.ActualOriginalTubeWindows.cap_source_boundary_subset,
    `Poincare4D.ActualOriginalTubeWindows.opposing_source_boundary_subset,
    `Poincare4D.ActualOriginalTubeWindows.caller_sets_open,
    `Poincare4D.ActualOriginalTubeWindows.cap_zero_in_caller,
    `Poincare4D.ActualOriginalTubeWindows.opposing_zero_in_caller,
    `Poincare4D.ActualOriginalTubeWindows.original_cores_in_refined_images,
    `Poincare4D.ActualOriginalTubeWindows.window_cell_index_eq,
    `Poincare4D.ActualOriginalTubeWindows.cap_tube_window_owner,
    `Poincare4D.ActualOriginalTubeWindows.opposing_tube_window_owner,
    `Poincare4D.ActualOriginalTubeWindows.cap_whole_tube_localized,
    `Poincare4D.ActualOriginalTubeWindows.opposing_whole_tube_localized,
    `Poincare4D.ActualOriginalTubeWindows.refined_tube_images_disjoint,
    `Poincare4D.ActualOriginalTubeWindows.produce_inner_common_collars,
    `Poincare4D.ActualOriginalTubeWindows.bundleWithCollar,
    `Poincare4D.ActualOriginalTubeWindows.innerBundle,
    `Poincare4D.ActualOriginalTubeWindows.residualTubeWindowTarget_holds,
    `Poincare4D.ActualOriginalTubeWindows.originalTubeWindowFromReadyTarget_holds,
    `Poincare4D.ActualOriginalOpenWindows.originalOpenWindowPairTarget_holds,
    `Poincare4D.ActualImmersedNormalThickening.compact_source_normal_radius,
    `ContinuousOn.isOpen_inter_preimage,
    `Poincare4D.ActualOriginalFiniteCollars.produce_controlled_collar_shrink,
    `Poincare4D.ActualOriginalJointPlumbing.JointFinitePlumbing.neighborhoods_disjoint,
    `Poincare4D.ActualOriginalResidualNormalTubes.ResidualTubePair.tube_images_disjoint,
    `Poincare4D.ActualOriginalResidualBoundary.ResidualSourceBoundary,
    `Poincare4D.ActualOriginalResidualNormalTubes.SubcoreTube.jet,
    `Poincare4D.ActualOriginalResidualNormalTubes.SubcoreTube.zero,
    `Poincare4D.ActualOriginalResidualNormalTubes.SubcoreTube.source_contains]
  for n in required do
    unless seen.contains n do throwError "Actual supplier missing from proof closure: {n}"
    liftIO <| IO.println s!"USES {n}"
  for (p,t) in #[
      (`Poincare4D.ActualOriginalTubeWindows.existingTubeRefinementTarget_holds,
        `Poincare4D.ActualOriginalTubeWindows.existingTubeRefinementTarget),
      (`Poincare4D.ActualOriginalTubeWindows.residualTubeWindowTarget_holds,
        `Poincare4D.ActualOriginalTubeWindows.residualTubeWindowTarget),
      (`Poincare4D.ActualOriginalTubeWindows.originalTubeWindowFromReadyTarget_holds,
        `Poincare4D.ActualOriginalTubeWindows.originalTubeWindowFromReadyTarget),
      (`Poincare4D.ActualOriginalTubeWindows.originalTubeWindowPairTarget_holds,
        `Poincare4D.ActualOriginalTubeWindows.originalTubeWindowPairTarget)] do
    let some ci := env.find? p | throwError "Missing producer {p}"
    unless ci.type == mkConst t do throwError "Frozen type changed: {p}"
    liftIO <| IO.println s!"SUPPLIED {p} {t}"
  liftIO <| IO.println s!"ALL {count} private {privateCount} generated {generated} CLOSURE {seen.size} STD3 {allowed}"
