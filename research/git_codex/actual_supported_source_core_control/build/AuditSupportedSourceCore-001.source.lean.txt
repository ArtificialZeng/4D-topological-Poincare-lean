import SupportedSourceCoreMain
import Lean

noncomputable section
set_option autoImplicit false
namespace Poincare4D.ActualSupportedSourceCoreControlGate
open Poincare4D.ActualSupportedSourceCoreControl
theorem gate_source_core : supportedSourceCoreControlTarget := supportedSourceCoreControlTarget_holds
end Poincare4D.ActualSupportedSourceCoreControlGate

open Lean Elab Command in
run_cmd do
  let env := (← getEnv).setExporting false
  let allowed : Array Name := #[`propext, `Classical.choice, `Quot.sound]
  let owned : Array Name := #[`SupportedSourceCoreTarget, `SourceCoreGeometryCore, `SupportedSourceCoreMain, `AuditSupportedSourceCore]
  let mut count := 0
  let mut privateCount := 0
  let mut generated := 0
  let mut moduleCounts : Std.HashMap Name Nat := {}
  for (n,ci) in env.constants.toList do
    let m := match env.getModuleIdxFor? n with
      | some i => env.header.moduleNames[i.toNat]!
      | none => `AuditSupportedSourceCore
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
  let mut stack : Array Name := #[`Poincare4D.ActualSupportedSourceCoreControl.supportedSourceCoreControlTarget_holds]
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
    `Poincare4D.ActualSupportedSourceCoreControl.originalCore,
    `Poincare4D.ActualSupportedSourceCoreControl.familySource,
    `Poincare4D.ActualSupportedSourceCoreControl.familyMap,
    `Poincare4D.ActualSupportedSourceCoreControl.familyResidual,
    `Poincare4D.ActualSupportedSourceCoreControl.cellInteriors,
    `Poincare4D.ActualSupportedSourceCoreControl.residualZeroImage,
    `Poincare4D.ActualSupportedSourceCoreControl.cap_image_residual_or_interior,
    `Poincare4D.ActualSupportedSourceCoreControl.opposing_image_residual_or_interior,
    `Poincare4D.ActualSupportedSourceCoreControl.original_core_residual_or_interior,
    `Poincare4D.ActualSupportedSourceCoreControl.original_closed_branch_foot_interior,
    `Poincare4D.ActualSupportedSourceCoreControl.nonpositive_collar_source_closed_foot,
    `Poincare4D.ActualSupportedSourceCoreControl.actual_supported_zero,
    `Poincare4D.ActualSupportedSourceCoreControl.actual_residual_zero_domain,
    `Poincare4D.ActualSupportedSourceCoreControl.actual_core_zero_or_interior,
    `Poincare4D.ActualSupportedSourceCoreControl.actual_overlap_source_interior,
    `Poincare4D.ActualOriginalOpenNeighborhood.jointCellInteriorTarget_holds,
    `Poincare4D.ActualOriginalOpenNeighborhood.JointCellInteriors.cap_preimage,
    `Poincare4D.ActualOriginalOpenNeighborhood.JointCellInteriors.opposing_preimage,
    `Poincare4D.ActualOriginalOpenNeighborhood.JointCellInteriors.cap_feet_union,
    `Poincare4D.ActualOriginalOpenNeighborhood.JointCellInteriors.opposing_feet_union,
    `Poincare4D.ActualOriginalOpenNeighborhood.joint_cap_open_preimage,
    `Poincare4D.ActualOriginalOpenNeighborhood.joint_opposing_open_preimage,
    `Poincare4D.ActualOriginalOpenNeighborhood.joint_cap_open_union,
    `Poincare4D.ActualOriginalOpenNeighborhood.joint_opposing_open_union,
    `Poincare4D.ActualOriginalJointResidual.capResidual,
    `Poincare4D.ActualOriginalJointResidual.opposingResidual,
    `Poincare4D.ActualOriginalJointResidual.capOpenFeet,
    `Poincare4D.ActualOriginalJointResidual.opposingOpenFeet,
    `Poincare4D.ActualSupportedCrossOverlapScaling.SupportedCrossOverlapScaling.localization,
    `Poincare4D.ActualSupportedCrossOverlapScaling.SupportedCrossOverlapScaling.matching,
    `Poincare4D.ActualOriginalSupportedOverlap.SupportedOverlapLocalization.recovered,
    `Poincare4D.ActualOriginalSupportedOverlap.SupportedOverlapLocalization.refinements,
    `Poincare4D.ActualOriginalSupportedOverlap.SupportedOverlapLocalization.common_pos,
    `Poincare4D.ActualOriginalSupportedOverlap.SourceWindowRecovered,
    `Poincare4D.ActualOriginalFiniteCollars.branch_cell_eq,
    `Poincare4D.ActualOriginalJointPlumbing.JointFinitePlumbing.cap_feet_interior,
    `Poincare4D.ActualOriginalJointPlumbing.JointFinitePlumbing.opposing_feet_interior,
    `Poincare4D.ActualOriginalAttachingCollar.AttachingCollarRoom.radial_pos,
    `Poincare4D.ActualOriginalAttachingCollar.collar_radial_norm,
    `Poincare4D.ActualOriginalFootCell.footCircle_sphere,
    `Poincare4D.ActualOriginalFiniteSupportedKAggregate.OriginalFiniteSupportedKAggregate.zero,
    `Poincare4D.ActualOriginalResidualNormalTubes.FullDiskNormalFamily.zero,
    `Poincare4D.ActualOriginalResidualNormalTubes.FullDiskNormalFamily.source_contains,
    `Poincare4D.ActualUniformZeroFamilyRoom.UniformZeroFamilyRoom.source_contains,
    `Poincare4D.ActualSupportedTubeCallerRefinement.SupportedTubeCallerRefinement.room,
    `Circle.norm_coe]
  for n in required do
    unless seen.contains n do throwError "Actual supplier missing from proof closure: {n}"
    liftIO <| IO.println s!"USES {n}"
  let producer := `Poincare4D.ActualSupportedSourceCoreControl.supportedSourceCoreControlTarget_holds
  let raw := `Poincare4D.ActualSupportedSourceCoreControl.supportedSourceCoreControlTarget
  let some ci := env.find? producer | throwError "Missing producer {producer}"
  unless ci.type == mkConst raw do throwError "Frozen type changed: {producer}"
  liftIO <| IO.println s!"SUPPLIED {producer} {raw}"
  liftIO <| IO.println s!"ALL {count} private {privateCount} generated {generated} CLOSURE {seen.size} STD3 {allowed}"
