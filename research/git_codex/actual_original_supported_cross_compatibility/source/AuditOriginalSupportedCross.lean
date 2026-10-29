import OriginalSupportedCrossForget
import AuditSupportedCrossOverlapScaling
import AuditSupportedInnerEndpoint
import Lean

noncomputable section
set_option autoImplicit false
namespace Poincare4D.ActualOriginalSupportedCrossCompatibilityGate
open Poincare4D.ActualOriginalSupportedCrossCompatibility
theorem gate_original : originalSupportedCrossPairTarget := originalSupportedCrossPairTarget_holds
example : originalSupportedCrossFromReadyTarget := originalSupportedCrossFromReadyTarget_holds
example : originalSupportedCrossForgetTarget := originalSupportedCrossForgetTarget_holds
example : originalSupportedCrossPairForgetTarget := originalSupportedCrossPairForgetTarget_holds
end Poincare4D.ActualOriginalSupportedCrossCompatibilityGate

open Lean Elab Command in
run_cmd do
  let env := (← getEnv).setExporting false
  let allowed : Array Name := #[`propext, `Classical.choice, `Quot.sound]
  let owned : Array Name := #[`OriginalSupportedCrossReadyTarget, `OriginalSupportedCrossForgetTarget, `OriginalSupportedCrossReadyCore, `OriginalSupportedCrossMain, `OriginalSupportedCrossForget, `AuditOriginalSupportedCross, `SupportedCrossOverlapScalingTarget, `SupportedNormalScalingCore, `RecoveredCrossAgreementCore, `SupportedCrossOverlapScalingCore, `AuditSupportedCrossOverlapScaling, `SupportedInnerEndpointTarget, `InnerEndpointAdaptationCore, `SupportedInnerEndpointMain, `AuditSupportedInnerEndpoint]
  let mut count := 0
  let mut privateCount := 0
  let mut generated := 0
  let mut moduleCounts : Std.HashMap Name Nat := {}
  for (n,ci) in env.constants.toList do
    let m := match env.getModuleIdxFor? n with
      | some i => env.header.moduleNames[i.toNat]!
      | none => `AuditOriginalSupportedCross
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
  let mut stack : Array Name := #[`Poincare4D.ActualOriginalSupportedCrossCompatibility.originalSupportedCrossPairTarget_holds, `Poincare4D.ActualOriginalSupportedCrossCompatibility.originalSupportedCrossPairForgetTarget_holds]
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
    `Poincare4D.ActualOriginalSupportedCrossCompatibility.originalSupportedCrossFromReadyTarget_holds,
    `Poincare4D.ActualOriginalSupportedOverlap.originalSupportedOverlapPairTarget_holds,
    `Poincare4D.ActualSupportedCrossOverlapScaling.supportedCrossOverlapScalingTarget_holds,
    `Poincare4D.ActualSupportedCrossOverlapScaling.actual_supported_overlap_cell_agreement,
    `Poincare4D.ActualSupportedCrossOverlapScaling.supported_overlap_normal_scale_domain,
    `Poincare4D.ActualSupportedCrossOverlapScaling.bounded_matching_map_same,
    `Poincare4D.ActualSupportedCrossOverlapScaling.tube_normal_scale_joint_continuous,
    `Poincare4D.ActualSupportedCrossOverlapScaling.tube_normal_scale_product,
    `Poincare4D.ActualSupportedCrossOverlapScaling.normalScale_parameter_inclusion,
    `Poincare4D.ActualSupportedCrossOverlapScaling.collarSource_normal_scale,
    `Poincare4D.ActualSupportedCrossOverlapScaling.current_bundle_map_same,
    `Poincare4D.ActualNativeCellCollapse.AllOriginalCrossCollapses.cell_agreement,
    `Poincare4D.ActualSupportedInnerEndpointCollars.supportedInnerEndpointCollarsTarget_holds,
    `Poincare4D.ActualSupportedInnerEndpointCollars.produce_inner_endpoint_choices,
    `Poincare4D.ActualSupportedInnerEndpointCollars.closed_strict_parameter_eq,
    `Poincare4D.ActualSupportedInnerEndpointCollars.new_endpoint_domain_eq_overlap,
    `Poincare4D.ActualSupportedInnerEndpointCollars.new_domain_endpoint_in_restricted_tube,
    `Poincare4D.ActualSupportedInnerEndpointCollars.inner_source_parameter_inclusion,
    `Poincare4D.ActualSupportedInnerEndpointCollars.inner_endpoint_as_outer_strict,
    `Poincare4D.ActualSupportedInnerEndpointCollars.inner_closed_in_outer_open,
    `Poincare4D.ActualSupportedInnerEndpointCollars.inner_closed_in_restricted_tube,
    `Poincare4D.ActualOriginalSupportedEndpointCollars.originalSupportedEndpointCollarsTarget_holds,
    `Poincare4D.ActualSupportedEndpointMatchingWindows.supportedEndpointMatchingWindowsTarget_holds,
    `Poincare4D.ActualOriginalSupportedOverlap.supportedOverlapLocalizationTarget_holds]
  for n in required do
    unless seen.contains n do throwError "Actual supplier missing from proof closure: {n}"
    liftIO <| IO.println s!"USES {n}"
  for (p,t) in #[
      (`Poincare4D.ActualOriginalSupportedCrossCompatibility.originalSupportedCrossFromReadyTarget_holds, `Poincare4D.ActualOriginalSupportedCrossCompatibility.originalSupportedCrossFromReadyTarget),
      (`Poincare4D.ActualOriginalSupportedCrossCompatibility.originalSupportedCrossPairTarget_holds, `Poincare4D.ActualOriginalSupportedCrossCompatibility.originalSupportedCrossPairTarget),
      (`Poincare4D.ActualOriginalSupportedCrossCompatibility.originalSupportedCrossForgetTarget_holds, `Poincare4D.ActualOriginalSupportedCrossCompatibility.originalSupportedCrossForgetTarget),
      (`Poincare4D.ActualOriginalSupportedCrossCompatibility.originalSupportedCrossPairForgetTarget_holds, `Poincare4D.ActualOriginalSupportedCrossCompatibility.originalSupportedCrossPairForgetTarget),
      (`Poincare4D.ActualSupportedCrossOverlapScaling.supportedCrossOverlapScalingTarget_holds, `Poincare4D.ActualSupportedCrossOverlapScaling.supportedCrossOverlapScalingTarget),
      (`Poincare4D.ActualSupportedInnerEndpointCollars.supportedInnerEndpointCollarsTarget_holds, `Poincare4D.ActualSupportedInnerEndpointCollars.supportedInnerEndpointCollarsTarget)] do
    let some ci := env.find? p | throwError "Missing producer {p}"
    unless ci.type == mkConst t do throwError "Frozen type changed: {p}"
    liftIO <| IO.println s!"SUPPLIED {p} {t}"
  liftIO <| IO.println s!"ALL {count} private {privateCount} generated {generated} CLOSURE {seen.size} STD3 {allowed}"
