import SupportedOuterZeroMain
import Lean

noncomputable section
set_option autoImplicit false
namespace Poincare4D.ActualSupportedOuterClipZeroFamilyGate
open Poincare4D.ActualSupportedOuterClipZeroFamily
theorem gate_outer_zero : supportedOuterClipZeroFamilyTarget := supportedOuterClipZeroFamilyTarget_holds
end Poincare4D.ActualSupportedOuterClipZeroFamilyGate

open Lean Elab Command in
run_cmd do
  let env := (← getEnv).setExporting false
  let allowed : Array Name := #[`propext, `Classical.choice, `Quot.sound]
  let owned : Array Name := #[`SupportedOuterZeroTarget, `OuterZeroGeometryCore, `SupportedOuterZeroMain, `AuditSupportedOuterZero]
  let mut count := 0
  let mut privateCount := 0
  let mut generated := 0
  let mut moduleCounts : Std.HashMap Name Nat := {}
  for (n,ci) in env.constants.toList do
    let m := match env.getModuleIdxFor? n with
      | some i => env.header.moduleNames[i.toNat]!
      | none => `AuditSupportedOuterZero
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
  let mut stack : Array Name := #[`Poincare4D.ActualSupportedOuterClipZeroFamily.supportedOuterClipZeroFamilyTarget_holds]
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
    `Poincare4D.ActualSupportedOuterClipZeroFamily.familyRadius,
    `Poincare4D.ActualSupportedOuterClipZeroFamily.clipZeroSource,
    `Poincare4D.ActualSupportedOuterClipZeroFamily.localZeroClip,
    `Poincare4D.ActualSupportedOuterClipZeroFamily.family_radius_positive,
    `Poincare4D.ActualSupportedOuterClipZeroFamily.family_disk_eq,
    `Poincare4D.ActualSupportedOuterClipZeroFamily.clip_zero_source_continuous,
    `Poincare4D.ActualSupportedOuterClipZeroFamily.produce_outer_caller_rooms,
    `Poincare4D.ActualSupportedOuterClipZeroFamily.outer_caller_domain,
    `Poincare4D.ActualSupportedOuterClipZeroFamily.outer_caller_clip,
    `Poincare4D.ActualSupportedOuterClipZeroFamily.local_zero_clip_continuous,
    `Poincare4D.ActualSupportedOuterClipZeroFamily.local_zero_clip_in_tube,
    `Poincare4D.ActualSupportedOuterClipZeroFamily.local_zero_clip_start,
    `Poincare4D.ActualSupportedOuterClipZeroFamily.local_zero_clip_finish,
    `Poincare4D.ActualSupportedOuterClipZeroFamily.local_zero_clip_fixed_disk,
    `Poincare4D.ActualSupportedOuterClipZeroFamily.local_zero_clip_cell_agreement,
    `Poincare4D.ActualSupportedOpenUnionHomotopy.callerSourceDomain,
    `Poincare4D.ActualSupportedOpenUnionHomotopy.callerTubeImage,
    `Poincare4D.ActualSupportedOpenUnionHomotopy.supportedOpenUnion,
    `Poincare4D.ActualOuterOnlySourceClip.outerOnlyInvariantRoomTarget_holds,
    `Poincare4D.ActualOuterOnlySourceClip.outerOnlyClipTarget_holds,
    `Poincare4D.ActualOuterOnlySourceClip.forward_caller_open,
    `Poincare4D.ActualOuterOnlySourceClip.forward_caller_invariant,
    `Poincare4D.ActualOuterOnlySourceClip.forward_caller_endpoint,
    `Poincare4D.ActualOuterOnlySourceClip.outer_homotopy_fixed,
    `Poincare4D.ActualOuterOnlySourceClip.outer_homotopy_semigroup,
    `Poincare4D.ActualOuterOnlySourceClip.OuterOnlyInvariantRoom.invariant,
    `Poincare4D.ActualOuterOnlySourceClip.OuterOnlyInvariantRoom.endpoint_in,
    `Poincare4D.ActualOuterOnlySourceClip.OuterOnlyInvariantRoom.caller_in,
    `Poincare4D.ActualOuterOnlySourceClip.OuterOnlyClipData.finish,
    `Poincare4D.ActualOuterOnlySourceClip.OuterOnlyClipData.clip_range,
    `Poincare4D.ActualSupportedSourceCoreControl.supportedSourceCoreControlTarget_holds,
    `Poincare4D.ActualSupportedSourceCoreControl.SupportedSourceCoreControl.overlap_source,
    `Poincare4D.ActualSupportedSourceCoreControl.SupportedSourceCoreControl.zero_value,
    `Poincare4D.ActualSupportedSourceCoreControl.actual_overlap_source_interior,
    `Poincare4D.ActualOriginalJointPlumbing.JointFinitePlumbing.cap_feet_interior,
    `Poincare4D.ActualOriginalJointPlumbing.JointFinitePlumbing.opposing_feet_interior,
    `Poincare4D.ActualResidualFamilyPhysicalRoom.ResidualFamilyPhysicalRoom.physical_native_smooth,
    `Poincare4D.ActualResidualFamilyPhysicalRoom.ResidualFamilyPhysicalRoom.physical_zero,
    `Poincare4D.ActualSupportedCrossOverlapScaling.SupportedCrossOverlapScaling.cell_agreement,
    `Poincare4D.ActualSupportedCrossOverlapScaling.SupportedCrossOverlapScaling.finish,
    `Poincare4D.ActualSupportedCrossOverlapScaling.SupportedCrossOverlapScaling.localization,
    `Poincare4D.ActualUniformZeroFamilyRoom.UniformZeroFamilyRoom.source_contains,
    `Poincare4D.ActualUniformZeroFamilyRoom.UniformZeroFamilyRoom.base_open,
    `Poincare4D.ActualOriginalSupportedOverlap.overlap_cap_domain,
    `Poincare4D.ActualOriginalSupportedOverlap.overlap_opposing_domain]
  for n in required do
    unless seen.contains n do throwError "Actual supplier missing from proof closure: {n}"
    liftIO <| IO.println s!"USES {n}"
  let producer := `Poincare4D.ActualSupportedOuterClipZeroFamily.supportedOuterClipZeroFamilyTarget_holds
  let raw := `Poincare4D.ActualSupportedOuterClipZeroFamily.supportedOuterClipZeroFamilyTarget
  let some ci := env.find? producer | throwError "Missing producer {producer}"
  unless ci.type == mkConst raw do throwError "Frozen type changed: {producer}"
  liftIO <| IO.println s!"SUPPLIED {producer} {raw}"
  liftIO <| IO.println s!"ALL {count} private {privateCount} generated {generated} CLOSURE {seen.size} STD3 {allowed}"
