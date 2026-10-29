import SupportedOpenUnionCore
import Lean

noncomputable section
set_option autoImplicit false
namespace Poincare4D.ActualSupportedOpenUnionHomotopyGate
open ActualSupportedOpenUnionHomotopy
theorem gate : supportedOpenUnionHomotopyTarget := supportedOpenUnionHomotopyTarget_holds
end Poincare4D.ActualSupportedOpenUnionHomotopyGate

open Lean Elab Command in
run_cmd do
  let env := (← getEnv).setExporting false
  let allowed : Array Name := #[`propext, `Classical.choice, `Quot.sound]
  let owned : Array Name := #[`SupportedOpenUnionTarget, `SupportedOpenTubeCore, `SupportedCellInteriorCore, `OpenPatchGluingCore, `SupportedLocalFlowCore, `SupportedUnionGluingCore, `SupportedOpenUnionCore, `AuditSupportedOpenUnion]
  let mut count := 0
  let mut privateCount := 0
  let mut generated := 0
  let mut moduleCounts : Std.HashMap Name Nat := {}
  for (n,ci) in env.constants.toList do
    let m := match env.getModuleIdxFor? n with
      | some i => env.header.moduleNames[i.toNat]!
      | none => `AuditSupportedOpenUnion
    if owned.contains m then
      let axs ← collectAxioms n
      unless axs.all allowed.contains do throwError "Nonstandard axioms {n}: {axs}"
      if ci.isAxiom || ci.isUnsafe || ci.isPartial || (Lean.Compiler.getImplementedBy? env n).isSome then
        throwError "Unaccepted declaration {n}"
      count := count + 1
      if isPrivateName n then privateCount := privateCount + 1
      if n.isInternalDetail then generated := generated + 1
      moduleCounts := moduleCounts.insert m (moduleCounts.getD m 0 + 1)
      liftIO <| IO.println s!"AUDIT {m} {n} {axs}"
  for m in owned do
    if moduleCounts.getD m 0 == 0 then throwError "Missing owned module {m}"
  let mut seen : Std.HashSet Name := {}
  let mut stack : Array Name := #[
    `Poincare4D.ActualSupportedOpenUnionHomotopy.supportedOpenUnionHomotopyTarget_holds]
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
    `Poincare4D.ActualSupportedOpenUnionHomotopy.callerSourceDomain,
    `Poincare4D.ActualSupportedOpenUnionHomotopy.callerTubeImage,
    `Poincare4D.ActualSupportedOpenUnionHomotopy.supportedOpenUnion,
    `Poincare4D.ActualSupportedOpenUnionHomotopy.extendedCore,
    `Poincare4D.ActualSupportedOpenUnionHomotopy.caller_domain_subset,
    `Poincare4D.ActualSupportedOpenUnionHomotopy.caller_domain_scale,
    `Poincare4D.ActualSupportedOpenUnionHomotopy.caller_endpoint_open_embedding,
    `Poincare4D.ActualSupportedOpenUnionHomotopy.caller_tube_open,
    `Poincare4D.ActualSupportedOpenUnionHomotopy.callerTubeChart,
    `Poincare4D.ActualSupportedOpenUnionHomotopy.caller_tubes_disjoint,
    `Poincare4D.ActualSupportedOpenUnionHomotopy.caller_zero_value,
    `Poincare4D.ActualSupportedOpenUnionHomotopy.stored_cell_interior_maps,
    `Poincare4D.ActualSupportedOpenUnionHomotopy.storedInteriorHomotopy,
    `Poincare4D.ActualSupportedOpenUnionHomotopy.stored_interior_joint_continuous,
    `Poincare4D.ActualSupportedOpenUnionHomotopy.callerSourceFlow,
    `Poincare4D.ActualSupportedOpenUnionHomotopy.callerTubeFlow,
    `Poincare4D.ActualSupportedOpenUnionHomotopy.caller_tube_flow_formula,
    `Poincare4D.ActualSupportedOpenUnionHomotopy.caller_cell_flow_agreement,
    `Poincare4D.ActualSupportedOpenUnionHomotopy.produce_supported_union_flow,
    `Poincare4D.ActualSupportedOpenUnionHomotopy.glue_open_patch_flows,
    `Poincare4D.ActualSupportedOpenUnionHomotopy.transportFlow,
    `Poincare4D.ActualSupportedSourceCoreControl.supportedSourceCoreControlTarget_holds,
    `Poincare4D.ActualSupportedSourceCoreControl.SupportedSourceCoreControl.core_cover,
    `Poincare4D.ActualOriginalOpenNeighborhood.jointCellInteriorTarget_holds,
    `Poincare4D.ActualOriginalOpenNeighborhood.JointCellInteriors.toModel,
    `Poincare4D.ActualOriginalOpenNeighborhood.JointCellInteriors.toModel_apply,
    `Poincare4D.ActualNativeCellCollapse.nativeCrossCollapseTarget_holds,
    `Poincare4D.ActualNativeCellCollapse.NativeCrossCollapse.open_maps,
    `Poincare4D.ActualNativeCellCollapse.JointCellCollapse.models,
    `Poincare4D.ActualNativeCellCollapse.JointCellCollapse.chart_formula,
    `Poincare4D.ActualNativeCellCollapse.JointCellCollapse.continuous,
    `Poincare4D.ActualNativeCellCollapse.JointCellCollapse.zero,
    `Poincare4D.ActualNativeCellCollapse.JointCellCollapse.fixed,
    `Poincare4D.ActualNativeCellCollapse.JointCellCollapse.endpoint_original,
    `Poincare4D.ActualSupportedCrossOverlapScaling.SupportedCrossOverlapScaling.cell_agreement,
    `Poincare4D.ActualSupportedCrossOverlapScaling.tube_normal_scale_product,
    `Poincare4D.ActualResidualFamilyPhysicalRoom.ResidualFamilyPhysicalRoom.physical_open_embedding,
    `Poincare4D.ActualResidualFamilyPhysicalRoom.ResidualFamilyPhysicalRoom.physical_zero,
    `Poincare4D.ActualOriginalResidualNormalTubes.ResidualTubePair.tube_images_disjoint,
    `Poincare4D.ActualOriginalJointPlumbing.JointFinitePlumbing.cells_disjoint,
    `ContinuousMap.liftCover,
    `Topology.IsEmbedding.toHomeomorph]
  for n in required do
    unless seen.contains n do throwError "Actual supplier missing from proof closure: {n}"
    liftIO <| IO.println s!"USES {n}"
  for n in #[`Poincare4D.ActualNativeCellCollapse.jointCellCollapseTarget_holds,
      `Poincare4D.ActualNativeCellCollapse.allOriginalCrossCollapsesTarget_holds] do
    if seen.contains n then throwError "Fresh cell/cross rechoice in proof closure: {n}"
    liftIO <| IO.println s!"NO_RECHOICE {n}"
  let p := `Poincare4D.ActualSupportedOpenUnionHomotopy.supportedOpenUnionHomotopyTarget_holds
  let t := `Poincare4D.ActualSupportedOpenUnionHomotopy.supportedOpenUnionHomotopyTarget
  let some ci := env.find? p | throwError "Missing producer {p}"
  unless ci.type == mkConst t do throwError "Frozen type changed: {p}"
  liftIO <| IO.println s!"SUPPLIED {p} {t}"
  liftIO <| IO.println s!"ALL {count} private {privateCount} generated {generated} CLOSURE {seen.size} STD3 {allowed}"
