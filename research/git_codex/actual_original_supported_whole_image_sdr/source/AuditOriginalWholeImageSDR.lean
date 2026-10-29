import OriginalWholeImageSDRForget
import AuditSupportedTwoStageSDR
import AuditSupportedOpenUnion
import AuditSupportedOuterZero
import AuditSupportedSourceCore
import AuditOuterOnlySourceClip
import Lean

noncomputable section
set_option autoImplicit false
namespace Poincare4D.ActualOriginalSupportedWholeImageSDRGate
open Poincare4D.ActualOriginalSupportedWholeImageSDR
theorem gate_original : originalSupportedWholeImagePairTarget := originalSupportedWholeImagePairTarget_holds
example : originalSupportedWholeImageFromReadyTarget := originalSupportedWholeImageFromReadyTarget_holds
example : originalSupportedWholeImageForgetTarget := originalSupportedWholeImageForgetTarget_holds
example : originalSupportedWholeImagePairForgetTarget := originalSupportedWholeImagePairForgetTarget_holds
end Poincare4D.ActualOriginalSupportedWholeImageSDRGate

open Lean Elab Command in
run_cmd do
  let env := (← getEnv).setExporting false
  let allowed : Array Name := #[`propext, `Classical.choice, `Quot.sound]
  let owned : Array Name := #[`OriginalWholeImageSDRReadyTarget, `OriginalWholeImageSDRForgetTarget, `OriginalWholeImageSDRReadyCore, `OriginalWholeImageSDRMain, `OriginalWholeImageSDRForget, `AuditOriginalWholeImageSDR, `SupportedTwoStageSDRTarget, `SupportedSecondLocalCore, `SupportedSecondGluingCore, `JoinedUnitFlowsCore, `SupportedTwoStageSDRCore, `AuditSupportedTwoStageSDR, `SupportedOpenUnionTarget, `SupportedOpenTubeCore, `SupportedCellInteriorCore, `OpenPatchGluingCore, `SupportedLocalFlowCore, `SupportedUnionGluingCore, `SupportedOpenUnionCore, `AuditSupportedOpenUnion, `SupportedOuterZeroTarget, `OuterZeroGeometryCore, `SupportedOuterZeroMain, `AuditSupportedOuterZero, `SupportedSourceCoreTarget, `SourceCoreGeometryCore, `SupportedSourceCoreMain, `AuditSupportedSourceCore, `OuterOnlyClipTarget, `OuterOnlyRadialCore, `OuterOnlyInvariantRoomMain, `AuditOuterOnlySourceClip]
  let mut count := 0
  let mut privateCount := 0
  let mut generated := 0
  let mut moduleCounts : Std.HashMap Name Nat := {}
  for (n,ci) in env.constants.toList do
    let m := match env.getModuleIdxFor? n with
      | some i => env.header.moduleNames[i.toNat]!
      | none => `AuditOriginalWholeImageSDR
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
  let mut stack : Array Name := #[`Poincare4D.ActualOriginalSupportedWholeImageSDR.originalSupportedWholeImagePairTarget_holds, `Poincare4D.ActualOriginalSupportedWholeImageSDR.originalSupportedWholeImagePairForgetTarget_holds]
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
    `Poincare4D.ActualOriginalSupportedWholeImageSDR.originalSupportedWholeImageFromReadyTarget_holds,
    `Poincare4D.ActualOriginalSupportedCrossCompatibility.originalSupportedCrossPairTarget_holds,
    `Poincare4D.ActualSupportedTwoStageSDR.supportedTwoStageSDRTarget_holds,
    `Poincare4D.FiniteKinkPorts.outerRadius_pos,
    `Poincare4D.ActualSupportedTwoStageSDR.secondTubeChart,
    `Poincare4D.ActualSupportedTwoStageSDR.secondTubeFlow,
    `Poincare4D.ActualSupportedTwoStageSDR.second_tube_flow_continuous,
    `Poincare4D.ActualSupportedTwoStageSDR.second_tube_flow_formula,
    `Poincare4D.ActualSupportedTwoStageSDR.storedInteriorEndpointFlow,
    `Poincare4D.ActualSupportedTwoStageSDR.stored_interior_endpoint_continuous,
    `Poincare4D.ActualSupportedTwoStageSDR.second_caller_cell_agreement,
    `Poincare4D.ActualSupportedTwoStageSDR.produce_supported_second_stage,
    `Poincare4D.ActualSupportedTwoStageSDR.join_unit_flows,
    `Poincare4D.ActualSupportedOpenUnionHomotopy.supportedOpenUnionHomotopyTarget_holds,
    `Poincare4D.ActualSupportedOpenUnionHomotopy.supportedOpenUnion,
    `Poincare4D.ActualSupportedOpenUnionHomotopy.callerSourceDomain,
    `Poincare4D.ActualSupportedOpenUnionHomotopy.callerTubeChart,
    `Poincare4D.ActualSupportedOpenUnionHomotopy.caller_tube_open,
    `Poincare4D.ActualSupportedOpenUnionHomotopy.caller_tubes_disjoint,
    `Poincare4D.ActualSupportedOpenUnionHomotopy.glue_open_patch_flows,
    `Poincare4D.ActualSupportedOpenUnionHomotopy.stored_cell_interior_maps,
    `Poincare4D.ActualSupportedOpenUnionHomotopy.storedInteriorHomotopy,
    `Poincare4D.ActualSupportedOpenUnionHomotopy.SupportedOpenUnionHomotopy.tube_formula,
    `Poincare4D.ActualSupportedOpenUnionHomotopy.SupportedOpenUnionHomotopy.cell_formula,
    `Poincare4D.ActualSupportedOpenUnionHomotopy.SupportedOpenUnionHomotopy.fixed_core,
    `Poincare4D.ActualSupportedOpenUnionHomotopy.SupportedOpenUnionHomotopy.core_subset,
    `Poincare4D.ActualSupportedOpenUnionHomotopy.SupportedOpenUnionHomotopy.union_open,
    `Poincare4D.ActualSupportedOuterClipZeroFamily.supportedOuterClipZeroFamilyTarget_holds,
    `Poincare4D.ActualSupportedOuterClipZeroFamily.localZeroClip,
    `Poincare4D.ActualSupportedOuterClipZeroFamily.clipZeroSource,
    `Poincare4D.ActualSupportedOuterClipZeroFamily.SupportedOuterClipZeroFamily.joint_continuous,
    `Poincare4D.ActualSupportedOuterClipZeroFamily.SupportedOuterClipZeroFamily.in_tube,
    `Poincare4D.ActualSupportedOuterClipZeroFamily.SupportedOuterClipZeroFamily.cell_agreement,
    `Poincare4D.ActualSupportedOuterClipZeroFamily.SupportedOuterClipZeroFamily.start,
    `Poincare4D.ActualSupportedOuterClipZeroFamily.SupportedOuterClipZeroFamily.finish,
    `Poincare4D.ActualSupportedOuterClipZeroFamily.SupportedOuterClipZeroFamily.fixed_disk_zero,
    `Poincare4D.ActualOuterOnlySourceClip.outerOnlyInvariantRoomTarget_holds,
    `Poincare4D.ActualOuterOnlySourceClip.outerOnlyHomotopy,
    `Poincare4D.ActualSupportedSourceCoreControl.supportedSourceCoreControlTarget_holds,
    `Poincare4D.ActualSupportedSourceCoreControl.SupportedSourceCoreControl.core_zero_cover,
    `Poincare4D.ActualSupportedSourceCoreControl.SupportedSourceCoreControl.zero_value,
    `Poincare4D.ActualNativeCellCollapse.JointCellCollapse.endpoint_original,
    `Poincare4D.ActualNativeCellCollapse.JointCellCollapse.fixed,
    `Poincare4D.ActualNativeCellCollapse.NativeCrossCollapse.open_maps,
    `Poincare4D.ActualOriginalJointPlumbing.JointFinitePlumbing.cells_disjoint,
    `Poincare4D.ActualOriginalResidualNormalTubes.ResidualTubePair.tube_images_disjoint,
    `ContinuousMap.liftCover,
    `ContinuousMap.Homotopy.trans,
    `ContinuousMap.Homotopy.trans_apply,
    `Topology.IsEmbedding.toHomeomorph
  ]
  for n in required do
    unless seen.contains n do throwError "Actual supplier missing from proof closure: {n}"
    liftIO <| IO.println s!"USES {n}"
  for (p,t) in #[
      (`Poincare4D.ActualOriginalSupportedWholeImageSDR.originalSupportedWholeImageFromReadyTarget_holds, `Poincare4D.ActualOriginalSupportedWholeImageSDR.originalSupportedWholeImageFromReadyTarget),
      (`Poincare4D.ActualOriginalSupportedWholeImageSDR.originalSupportedWholeImagePairTarget_holds, `Poincare4D.ActualOriginalSupportedWholeImageSDR.originalSupportedWholeImagePairTarget),
      (`Poincare4D.ActualOriginalSupportedWholeImageSDR.originalSupportedWholeImageForgetTarget_holds, `Poincare4D.ActualOriginalSupportedWholeImageSDR.originalSupportedWholeImageForgetTarget),
      (`Poincare4D.ActualOriginalSupportedWholeImageSDR.originalSupportedWholeImagePairForgetTarget_holds, `Poincare4D.ActualOriginalSupportedWholeImageSDR.originalSupportedWholeImagePairForgetTarget),
      (`Poincare4D.ActualSupportedTwoStageSDR.supportedTwoStageSDRTarget_holds, `Poincare4D.ActualSupportedTwoStageSDR.supportedTwoStageSDRTarget),
      (`Poincare4D.ActualSupportedOpenUnionHomotopy.supportedOpenUnionHomotopyTarget_holds, `Poincare4D.ActualSupportedOpenUnionHomotopy.supportedOpenUnionHomotopyTarget),
      (`Poincare4D.ActualSupportedOuterClipZeroFamily.supportedOuterClipZeroFamilyTarget_holds, `Poincare4D.ActualSupportedOuterClipZeroFamily.supportedOuterClipZeroFamilyTarget),
      (`Poincare4D.ActualSupportedSourceCoreControl.supportedSourceCoreControlTarget_holds, `Poincare4D.ActualSupportedSourceCoreControl.supportedSourceCoreControlTarget),
      (`Poincare4D.ActualOuterOnlySourceClip.outerOnlyClipTarget_holds, `Poincare4D.ActualOuterOnlySourceClip.outerOnlyClipTarget),
      (`Poincare4D.ActualOuterOnlySourceClip.outerOnlyInvariantRoomTarget_holds, `Poincare4D.ActualOuterOnlySourceClip.outerOnlyInvariantRoomTarget)] do
    let some ci := env.find? p | throwError "Missing producer {p}"
    unless ci.type == mkConst t do throwError "Frozen type changed: {p}"
    liftIO <| IO.println s!"SUPPLIED {p} {t}"
  liftIO <| IO.println s!"ALL {count} private {privateCount} generated {generated} CLOSURE {seen.size} STD3 {allowed}"
