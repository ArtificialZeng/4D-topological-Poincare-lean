import OriginalOpenNeighborhoodForget
import Lean

noncomputable section
set_option autoImplicit false
namespace Poincare4D.ActualOriginalOpenNeighborhoodGate
open Poincare4D.ActualOriginalOpenNeighborhood
theorem gate_actual_original_inputs : originalOpenNeighborhoodPairTarget := originalOpenNeighborhoodPairTarget_holds
example : jointCellInteriorTarget := jointCellInteriorTarget_holds
example : openPlumbingNeighborhoodTarget := openPlumbingNeighborhoodTarget_holds
example : originalOpenNeighborhoodFromReadyTarget := originalOpenNeighborhoodFromReadyTarget_holds
example := originalOpenNeighborhoodCapReady_forget
example := originalOpenNeighborhoodCapPair_forget
end Poincare4D.ActualOriginalOpenNeighborhoodGate

open Lean Elab Command in
run_cmd do
  let env := (← getEnv).setExporting false
  let allowed : Array Name := #[`propext, `Classical.choice, `Quot.sound]
  let owned : Array Name := #[`JointCellInteriorTarget, `OpenNeighborhoodTarget, `OriginalOpenNeighborhoodTarget, `MixedCellInteriorCore, `MixedInteriorSourceCore, `JointInteriorSourceCore, `JointCellInteriorCore, `OpenPlumbingNeighborhoodCore, `OriginalOpenNeighborhoodCore, `OriginalOpenNeighborhoodMain, `OriginalOpenNeighborhoodForget, `AuditOriginalOpenNeighborhood]
  let mut count := 0
  let mut privateCount := 0
  let mut generated := 0
  let mut moduleCounts : Std.HashMap Name Nat := {}
  for (n,ci) in env.constants.toList do
    let m := match env.getModuleIdxFor? n with
      | some i => env.header.moduleNames[i.toNat]!
      | none => `AuditOriginalOpenNeighborhood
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
  let mut stack : Array Name := #[`Poincare4D.ActualOriginalOpenNeighborhood.originalOpenNeighborhoodPairTarget_holds]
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
    `Poincare4D.ActualOriginalOpenNeighborhood.interior_closed_polydisk,
    `Poincare4D.ActualOriginalOpenNeighborhood.closure_open_polydisk,
    `Poincare4D.ActualOriginalOpenNeighborhood.open_polydisk_subset_closed,
    `Poincare4D.ActualOriginalOpenNeighborhood.mixed_interior_isImage,
    `Poincare4D.ActualOriginalOpenNeighborhood.mixed_interior_chart_source,
    `Poincare4D.ActualOriginalOpenNeighborhood.mixed_interior_chart,
    `Poincare4D.ActualOriginalOpenNeighborhood.mixed_interior_chart_maps,
    `Poincare4D.ActualOriginalOpenNeighborhood.mixed_interior_inverse_maps,
    `Poincare4D.ActualOriginalOpenNeighborhood.mixedInteriorHomeomorph,
    `Poincare4D.ActualOriginalOpenNeighborhood.closure_mixed_interior,
    `Poincare4D.ActualOriginalOpenNeighborhood.mixed_open_left_source,
    `Poincare4D.ActualOriginalOpenNeighborhood.mixed_open_right_source,
    `Poincare4D.ActualOriginalOpenNeighborhood.self_open_whole_source,
    `Poincare4D.ActualOriginalOpenNeighborhood.interior_preimage_of_closed_empty,
    `Poincare4D.ActualOriginalOpenNeighborhood.joint_cap_open_preimage,
    `Poincare4D.ActualOriginalOpenNeighborhood.joint_opposing_open_preimage,
    `Poincare4D.ActualOriginalOpenNeighborhood.joint_cap_open_union,
    `Poincare4D.ActualOriginalOpenNeighborhood.joint_opposing_open_union,
    `Poincare4D.ActualOriginalOpenNeighborhood.jointCellInteriorTarget_holds,
    `Poincare4D.ActualOriginalOpenNeighborhood.whole_cap_image_covered,
    `Poincare4D.ActualOriginalOpenNeighborhood.whole_opposing_image_covered,
    `Poincare4D.ActualOriginalOpenNeighborhood.actual_open_union_old_control,
    `Poincare4D.ActualOriginalOpenNeighborhood.openPlumbingNeighborhoodTarget_holds,
    `Poincare4D.ActualOriginalOpenNeighborhood.originalOpenNeighborhoodFromReadyTarget_holds,
    `Poincare4D.ActualOriginalOpenNeighborhood.openPlumbingUnion,
    `Poincare4D.ActualOriginalTubeWindows.originalTubeWindowPairTarget_holds,
    `Poincare4D.ActualOriginalFootCell.original_cell_isImage,
    `OpenPartialHomeomorph.IsImage.interior,
    `OpenPartialHomeomorph.IsImage.closure,
    `Poincare4D.ActualOriginalClosedMixedPairs.closedMixed_left_source_preimage,
    `Poincare4D.ActualOriginalClosedMixedPairs.closedMixed_right_source_preimage,
    `Poincare4D.ActualOriginalFiniteMixedPlumbing.mixedCell_isCompact,
    `Poincare4D.ActualOriginalInteriorSelfPlumbing.IsolatedSelfPlumbing.whole_source_decomposition,
    `Poincare4D.ActualOriginalTubeWindows.zero_inside_actual_tube,
    `Poincare4D.ActualOriginalTubeWindows.joint_cell_in_neighborhood,
    `Poincare4D.ActualOriginalTubeWindows.WindowLocalizedResidualTubes.cap_localized,
    `Poincare4D.ActualOriginalTubeWindows.WindowLocalizedResidualTubes.opposing_localized,
    `Poincare4D.ActualOriginalJointPlumbing.JointFinitePlumbing.cells_disjoint,
    `Poincare4D.ActualOriginalIsolatedMixedPlumbing.IsolatedMixedPlumbing.left_entire_axis,
    `Poincare4D.ActualOriginalIsolatedMixedPlumbing.IsolatedMixedPlumbing.right_entire_axis]
  for n in required do
    unless seen.contains n do throwError "Actual supplier missing from proof closure: {n}"
    liftIO <| IO.println s!"USES {n}"
  for (p,t) in #[
      (`Poincare4D.ActualOriginalOpenNeighborhood.jointCellInteriorTarget_holds,
        `Poincare4D.ActualOriginalOpenNeighborhood.jointCellInteriorTarget),
      (`Poincare4D.ActualOriginalOpenNeighborhood.openPlumbingNeighborhoodTarget_holds,
        `Poincare4D.ActualOriginalOpenNeighborhood.openPlumbingNeighborhoodTarget),
      (`Poincare4D.ActualOriginalOpenNeighborhood.originalOpenNeighborhoodFromReadyTarget_holds,
        `Poincare4D.ActualOriginalOpenNeighborhood.originalOpenNeighborhoodFromReadyTarget),
      (`Poincare4D.ActualOriginalOpenNeighborhood.originalOpenNeighborhoodPairTarget_holds,
        `Poincare4D.ActualOriginalOpenNeighborhood.originalOpenNeighborhoodPairTarget)] do
    let some ci := env.find? p | throwError "Missing producer {p}"
    unless ci.type == mkConst t do throwError "Frozen type changed: {p}"
    liftIO <| IO.println s!"SUPPLIED {p} {t}"
  liftIO <| IO.println s!"ALL {count} private {privateCount} generated {generated} CLOSURE {seen.size} STD3 {allowed}"
