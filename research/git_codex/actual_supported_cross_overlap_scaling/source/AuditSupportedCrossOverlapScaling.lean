import SupportedCrossOverlapScalingCore
import Lean

noncomputable section
set_option autoImplicit false
namespace Poincare4D.ActualSupportedCrossOverlapScalingGate
open ActualSupportedCrossOverlapScaling
theorem gate : supportedCrossOverlapScalingTarget := supportedCrossOverlapScalingTarget_holds
end Poincare4D.ActualSupportedCrossOverlapScalingGate

open Lean Elab Command in
run_cmd do
  let env := (← getEnv).setExporting false
  let allowed : Array Name := #[`propext, `Classical.choice, `Quot.sound]
  let owned : Array Name := #[`SupportedCrossOverlapScalingTarget, `SupportedCrossOverlapScalingCore, `SupportedNormalScalingCore, `RecoveredCrossAgreementCore,
    `AuditSupportedCrossOverlapScaling]
  let mut count := 0
  let mut privateCount := 0
  let mut generated := 0
  let mut moduleCounts : Std.HashMap Name Nat := {}
  for (n,ci) in env.constants.toList do
    let m := match env.getModuleIdxFor? n with
      | some i => env.header.moduleNames[i.toNat]!
      | none => `AuditSupportedCrossOverlapScaling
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
    `Poincare4D.ActualSupportedCrossOverlapScaling.supportedCrossOverlapScalingTarget_holds]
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
    `Poincare4D.ActualSupportedCrossOverlapScaling.tubeNormalScale,
    `Poincare4D.ActualSupportedCrossOverlapScaling.crossEpsBound,
    `Poincare4D.ActualSupportedCrossOverlapScaling.crossEtaBound,
    `Poincare4D.ActualSupportedCrossOverlapScaling.tube_normal_scale_joint_continuous,
    `Poincare4D.ActualSupportedCrossOverlapScaling.tube_normal_scale_product,
    `Poincare4D.ActualSupportedCrossOverlapScaling.normalScale_parameter_inclusion,
    `Poincare4D.ActualSupportedCrossOverlapScaling.collarSource_normal_scale,
    `Poincare4D.ActualSupportedCrossOverlapScaling.current_bundle_map_same,
    `Poincare4D.ActualSupportedCrossOverlapScaling.bounded_matching_map_same,
    `Poincare4D.ActualSupportedCrossOverlapScaling.supported_overlap_normal_scale_domain,
    `Poincare4D.ActualSupportedCrossOverlapScaling.actual_supported_overlap_cell_agreement,
    `Poincare4D.ActualSupportedEndpointMatchingWindows.supportedEndpointMatchingWindowsTarget_holds,
    `Poincare4D.ActualOriginalSupportedOverlap.supportedOverlapLocalizationTarget_holds,
    `Poincare4D.ActualOriginalSupportedOverlap.SupportedOverlapLocalization.recovered,
    `Poincare4D.ActualSupportedEndpointMatchingWindows.SupportedEndpointMatchingWindows.eps_bound_lt,
    `Poincare4D.ActualSupportedEndpointMatchingWindows.SupportedEndpointMatchingWindows.eta_bound_lt,
    `Poincare4D.ActualSupportedEndpointMatchingWindows.SupportedEndpointMatchingWindows.endpoint_agreement,
    `Poincare4D.ActualNativeCellCollapse.AllOriginalCrossCollapses.cell_agreement,
    `Poincare4D.ActualNativeCellCollapse.AllOriginalCrossCollapses.cells,
    `Poincare4D.ActualNativeCellCollapse.AllOriginalCrossCollapses.collars,
    `Poincare4D.ActualOriginalFiniteCollars.parameterInclusion,
    `Poincare4D.ActualNativeCellCollapse.normalScale,
    `Poincare4D.ActualNativeCellCollapse.currentCollarBundle,
    `Poincare4D.ActualOriginalSupportedOverlap.branch_endpoint_family]
  for n in required do
    unless seen.contains n do throwError "Actual supplier missing from proof closure: {n}"
    liftIO <| IO.println s!"USES {n}"
  for n in #[`Poincare4D.ActualNativeCellCollapse.jointCellCollapseTarget_holds,
      `Poincare4D.ActualNativeCellCollapse.allOriginalCrossCollapsesTarget_holds] do
    if seen.contains n then throwError "Fresh cell/cross rechoice in proof closure: {n}"
    liftIO <| IO.println s!"NO_RECHOICE {n}"
  let p := `Poincare4D.ActualSupportedCrossOverlapScaling.supportedCrossOverlapScalingTarget_holds
  let t := `Poincare4D.ActualSupportedCrossOverlapScaling.supportedCrossOverlapScalingTarget
  let some ci := env.find? p | throwError "Missing producer {p}"
  unless ci.type == mkConst t do throwError "Frozen type changed: {p}"
  liftIO <| IO.println s!"SUPPLIED {p} {t}"
  liftIO <| IO.println s!"ALL {count} private {privateCount} generated {generated} CLOSURE {seen.size} STD3 {allowed}"
