import OriginalMarkedGluingForget
import Lean

noncomputable section
set_option autoImplicit false
namespace Poincare4D.ActualOriginalMarkedGluingGate
open Poincare4D.ActualOriginalPatchGluing
theorem gate_actual_original_inputs : originalMarkedGluingPairTarget := originalMarkedGluingPairTarget_holds
example : patchGeometryTarget := patchGeometryTarget_holds
example : markedPatchGluingTarget := markedPatchGluingTarget_holds
example : originalMarkedGluingFromReadyTarget := originalMarkedGluingFromReadyTarget_holds
example := originalMarkedGluingCapReady_forget
example := originalMarkedGluingCapPair_forget
end Poincare4D.ActualOriginalMarkedGluingGate

open Lean Elab Command in
run_cmd do
  let env := (← getEnv).setExporting false
  let allowed : Array Name := #[`propext, `Classical.choice, `Quot.sound]
  let owned : Array Name := #[`OriginalPatchGeometryTarget, `MarkedGraphGluingTarget, `OriginalMarkedGluingTarget, `NativePatchMapCore, `EmbeddingOverlapCore, `NativePatchTransitionCore, `GraphPatchRelationCore, `GraphQuotientTopologyCore, `OriginalPatchMarksCore, `MarkedPatchGluingCore, `OriginalMarkedGluingCore, `OriginalMarkedGluingMain, `OriginalMarkedGluingForget, `AuditOriginalMarkedGluing]
  let mut count := 0
  let mut privateCount := 0
  let mut generated := 0
  let mut moduleCounts : Std.HashMap Name Nat := {}
  for (n,ci) in env.constants.toList do
    let m := match env.getModuleIdxFor? n with
      | some i => env.header.moduleNames[i.toNat]!
      | none => `AuditOriginalMarkedGluing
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
  let mut stack : Array Name := #[`Poincare4D.ActualOriginalPatchGluing.originalMarkedGluingPairTarget_holds]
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
    `Poincare4D.ActualOriginalPatchGluing.cell_inverse_left,
    `Poincare4D.ActualOriginalPatchGluing.cell_inverse_right,
    `Poincare4D.ActualOriginalPatchGluing.cell_inverse_eq_native,
    `Poincare4D.ActualOriginalPatchGluing.cell_patch_embedding,
    `Poincare4D.ActualOriginalPatchGluing.cell_patch_range,
    `Poincare4D.ActualOriginalPatchGluing.tube_patch_embedding,
    `Poincare4D.ActualOriginalPatchGluing.tube_patch_range,
    `Poincare4D.ActualOriginalPatchGluing.actual_patch_embedding,
    `Poincare4D.ActualOriginalPatchGluing.actual_patch_range,
    `Poincare4D.ActualOriginalPatchGluing.actual_patch_image_in,
    `Poincare4D.ActualOriginalPatchGluing.actual_patch_onto,
    `Poincare4D.ActualOriginalPatchGluing.overlapForward,
    `Poincare4D.ActualOriginalPatchGluing.overlapForward_image,
    `Poincare4D.ActualOriginalPatchGluing.embeddingOverlapHomeomorph,
    `Poincare4D.ActualOriginalPatchGluing.embeddingOverlapHomeomorph_image,
    `Poincare4D.ActualOriginalPatchGluing.embeddingOverlapHomeomorph_inverse_image,
    `Poincare4D.ActualOriginalPatchGluing.tube_overlap_range_eq,
    `Poincare4D.ActualOriginalPatchGluing.cell_overlap_range_eq,
    `Poincare4D.ActualOriginalPatchGluing.nativeTransition,
    `Poincare4D.ActualOriginalPatchGluing.nativeTransition_image,
    `Poincare4D.ActualOriginalPatchGluing.nativeTransition_apply,
    `Poincare4D.ActualOriginalPatchGluing.nativeTransition_inverse,
    `Poincare4D.ActualOriginalPatchGluing.native_overlap_localized,
    `Poincare4D.ActualOriginalPatchGluing.patchGeometryTarget_holds,
    `Poincare4D.ActualOriginalPatchGluing.tube_value_mem,
    `Poincare4D.ActualOriginalPatchGluing.cell_value_mem,
    `Poincare4D.ActualOriginalPatchGluing.edge_physical,
    `Poincare4D.ActualOriginalPatchGluing.generated_physical,
    `Poincare4D.ActualOriginalPatchGluing.tube_cell_related,
    `Poincare4D.ActualOriginalPatchGluing.tube_tube_related,
    `Poincare4D.ActualOriginalPatchGluing.cell_cell_related,
    `Poincare4D.ActualOriginalPatchGluing.physical_generated,
    `Poincare4D.ActualOriginalPatchGluing.graph_relation_iff,
    `Poincare4D.ActualOriginalPatchGluing.physicalInto,
    `Poincare4D.ActualOriginalPatchGluing.physical_continuous,
    `Poincare4D.ActualOriginalPatchGluing.physical_open,
    `Poincare4D.ActualOriginalPatchGluing.physicalInto_continuous,
    `Poincare4D.ActualOriginalPatchGluing.physicalInto_open,
    `Poincare4D.ActualOriginalPatchGluing.quotientPhysical,
    `Poincare4D.ActualOriginalPatchGluing.quotientPhysical_continuous,
    `Poincare4D.ActualOriginalPatchGluing.quotientPhysical_injective,
    `Poincare4D.ActualOriginalPatchGluing.quotientPhysical_surjective,
    `Poincare4D.ActualOriginalPatchGluing.quotientPhysical_open,
    `Poincare4D.ActualOriginalPatchGluing.nativeGraphHomeomorph,
    `Poincare4D.ActualOriginalPatchGluing.nativeGraphHomeomorph_mk,
    `Poincare4D.ActualOriginalPatchGluing.native_quotient_patch_embedding,
    `Poincare4D.ActualOriginalPatchGluing.cap_zero_physical,
    `Poincare4D.ActualOriginalPatchGluing.opposing_zero_physical,
    `Poincare4D.ActualOriginalPatchGluing.left_axis_representative,
    `Poincare4D.ActualOriginalPatchGluing.right_axis_representative,
    `Poincare4D.ActualOriginalPatchGluing.original_foot_representative,
    `Poincare4D.ActualOriginalPatchGluing.branch_cell_eq,
    `Poincare4D.ActualOriginalPatchGluing.inner_cell_iff,
    `Poincare4D.ActualOriginalPatchGluing.inner_frontier_iff,
    `Poincare4D.ActualOriginalPatchGluing.inner_interior_iff,
    `Poincare4D.ActualOriginalPatchGluing.inner_tube_representative,
    `Poincare4D.ActualOriginalPatchGluing.inner_actual_graph,
    `Poincare4D.ActualOriginalPatchGluing.markedPatchGluingTarget_holds,
    `Poincare4D.ActualOriginalPatchGluing.originalMarkedGluingFromReadyTarget_holds,
    `Poincare4D.ActualOriginalPatchGluing.GlueEdge,
    `Poincare4D.ActualOriginalPatchGluing.glueSetoid,
    `Poincare4D.ActualOriginalOpenNeighborhood.originalOpenNeighborhoodPairTarget_holds,
    `Relation.EqvGen.setoid,
    `Continuous.quotient_lift,
    `Equiv.toHomeomorphOfContinuousOpen,
    `continuous_sigma,
    `isOpenMap_sigma,
    `continuous_quotient_mk',
    `Poincare4D.ActualOriginalResidualNormalTubes.SubcoreTube.open_embedding,
    `Poincare4D.ActualOriginalResidualNormalTubes.SubcoreTube.zero,
    `Poincare4D.ActualOriginalOpenNeighborhood.JointCellInteriors.toModel_apply,
    `Poincare4D.ActualOriginalOpenNeighborhood.PhysicalOpenNeighborhood.open_cells_disjoint,
    `Poincare4D.ActualOriginalAttachingCollar.TwoSidedAttachingCollar.cell_iff,
    `Poincare4D.ActualOriginalAttachingCollar.TwoSidedAttachingCollar.frontier_iff,
    `Poincare4D.ActualOriginalFiniteCollars.ControlledCollarShrink.image_in]
  for n in required do
    unless seen.contains n do throwError "Actual supplier missing from proof closure: {n}"
    liftIO <| IO.println s!"USES {n}"
  for (p,t) in #[
      (`Poincare4D.ActualOriginalPatchGluing.patchGeometryTarget_holds,
        `Poincare4D.ActualOriginalPatchGluing.patchGeometryTarget),
      (`Poincare4D.ActualOriginalPatchGluing.markedPatchGluingTarget_holds,
        `Poincare4D.ActualOriginalPatchGluing.markedPatchGluingTarget),
      (`Poincare4D.ActualOriginalPatchGluing.originalMarkedGluingFromReadyTarget_holds,
        `Poincare4D.ActualOriginalPatchGluing.originalMarkedGluingFromReadyTarget),
      (`Poincare4D.ActualOriginalPatchGluing.originalMarkedGluingPairTarget_holds,
        `Poincare4D.ActualOriginalPatchGluing.originalMarkedGluingPairTarget)] do
    let some ci := env.find? p | throwError "Missing producer {p}"
    unless ci.type == mkConst t do throwError "Frozen type changed: {p}"
    liftIO <| IO.println s!"SUPPLIED {p} {t}"
  liftIO <| IO.println s!"ALL {count} private {privateCount} generated {generated} CLOSURE {seen.size} STD3 {allowed}"
