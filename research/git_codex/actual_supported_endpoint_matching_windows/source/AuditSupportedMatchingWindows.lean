import SupportedMatchingWindowsMain
import Lean

noncomputable section
set_option autoImplicit false
namespace Poincare4D.ActualSupportedEndpointMatchingWindowsGate
open Poincare4D.ActualSupportedEndpointMatchingWindows
theorem gate_bounded : supportedEndpointMatchingWindowsTarget := supportedEndpointMatchingWindowsTarget_holds
theorem gate_default : supportedEndpointMatchingWindowsDefaultTarget := supportedEndpointMatchingWindowsDefaultTarget_holds
end Poincare4D.ActualSupportedEndpointMatchingWindowsGate

open Lean Elab Command in
run_cmd do
  let env := (← getEnv).setExporting false
  let allowed : Array Name := #[`propext, `Classical.choice, `Quot.sound]
  let owned : Array Name := #[`SupportedMatchingWindowsTarget, `EndpointMatchingCollarCore, `NewSeparatedWindowCore, `SupportedMatchingWindowsMain, `AuditSupportedMatchingWindows]
  let mut count := 0
  let mut privateCount := 0
  let mut generated := 0
  let mut moduleCounts : Std.HashMap Name Nat := {}
  for (n,ci) in env.constants.toList do
    let m := match env.getModuleIdxFor? n with
      | some i => env.header.moduleNames[i.toNat]!
      | none => `AuditSupportedMatchingWindows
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
  let mut stack : Array Name := #[
    `Poincare4D.ActualSupportedEndpointMatchingWindows.supportedEndpointMatchingWindowsTarget_holds,
    `Poincare4D.ActualSupportedEndpointMatchingWindows.supportedEndpointMatchingWindowsDefaultTarget_holds]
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
    `Poincare4D.ActualSupportedEndpointMatchingWindows.matchingSource,
    `Poincare4D.ActualSupportedEndpointMatchingWindows.matchingParameter,
    `Poincare4D.ActualSupportedEndpointMatchingWindows.matchingInverseSource,
    `Poincare4D.ActualSupportedEndpointMatchingWindows.collarFromRestrictedRoom,
    `Poincare4D.ActualSupportedEndpointMatchingWindows.produce_matching_branch_data,
    `Poincare4D.ActualSupportedEndpointMatchingWindows.appendSeparatedCollars,
    `Poincare4D.ActualSupportedEndpointMatchingWindows.append_separated_V,
    `Poincare4D.ActualSupportedEndpointMatchingWindows.matching_parameter_value,
    `Poincare4D.ActualSupportedEndpointMatchingWindows.matching_circle_image_in_window,
    `Poincare4D.ActualSupportedEndpointMatchingWindows.matching_inverse_native_chart,
    `Poincare4D.ActualSupportedEndpointMatchingWindows.matching_inverse_cell,
    `Poincare4D.ActualSupportedEndpointMatchingWindows.matching_inverse_frontier,
    `Poincare4D.ActualOriginalSupportedEndpointCollars.OriginalSupportedEndpointCollar.source_domain,
    `Poincare4D.ActualOriginalSupportedEndpointCollars.OriginalSupportedEndpointCollar.endpoint_coordinate,
    `Poincare4D.ActualOriginalSupportedEndpointCollars.OriginalSupportedEndpointCollar.eps_old_lt,
    `Poincare4D.ActualOriginalSupportedEndpointCollars.OriginalSupportedEndpointCollar.eta_old_lt,
    `Poincare4D.ActualOriginalSupportedEndpointCollars.endpointPhysical,
    `Poincare4D.ActualOriginalSupportedEndpointCollars.branchEndpointDomain,
    `Poincare4D.ActualOriginalFiniteCollars.parameterInclusion,
    `Poincare4D.ActualOriginalFiniteCollars.branchBundle,
    `Poincare4D.ActualOriginalFiniteCollars.SeparatedOriginalCollars.V_disjoint,
    `Poincare4D.ActualOriginalFiniteCollars.SeparatedOriginalCollars.index_finite,
    `Poincare4D.ActualOriginalFiniteCollars.ControlledCollarShrink.image_in,
    `Poincare4D.ActualOriginalAttachingCollar.actual_collar_embedding,
    `Poincare4D.ActualOriginalAttachingCollar.actual_collar_compact,
    `Poincare4D.ActualOriginalAttachingCollar.collar_chart_identity,
    `Poincare4D.ActualOriginalAttachingCollar.collar_cell_iff,
    `Poincare4D.ActualOriginalAttachingCollar.collar_frontier_iff,
    `Poincare4D.ActualOriginalAttachingCollar.collar_parameter_left,
    `Poincare4D.ActualOriginalAttachingCollar.collar_parameter_right,
    `Poincare4D.ActualOriginalOpenWindows.finiteAttachingWindowsTarget_holds,
    `Poincare4D.ActualOriginalOpenWindows.attachingWindowRecognitionTarget_holds,
    `Poincare4D.ActualOriginalOpenWindows.actualWindowHomeomorph,
    `Poincare4D.ActualOriginalOpenWindows.actual_window_ambient_open,
    `Poincare4D.ActualOriginalOpenWindows.actual_window_closure,
    `Poincare4D.ActualOriginalOpenWindows.actual_closed_window_compact,
    `Poincare4D.ActualOriginalOpenWindows.AttachingWindowRecognition.homeomorph_apply,
    `Poincare4D.ActualOriginalOpenWindows.AttachingWindowRecognition.physical_side,
    `Poincare4D.ActualOriginalOpenWindows.AttachingWindowRecognition.physical_frontier,
    `Poincare4D.ActualOriginalOpenWindows.AttachingWindowRecognition.native_chart_mark,
    `Poincare4D.ActualOriginalOpenWindows.AttachingWindowRecognition.core_inside,
    `Poincare4D.ActualOriginalOpenWindows.AttachingWindowRecognition.closure_eq,
    `Poincare4D.ActualOriginalOpenWindows.AttachingWindowRecognition.closed_range,
    `Poincare4D.ActualOriginalTubeWindows.bundle_core_range,
    `Poincare4D.ActualOriginalOpenWindows.strictToClosed,
    `isCompact_iUnion]
  for n in required do
    unless seen.contains n do throwError "Actual supplier missing from proof closure: {n}"
    liftIO <| IO.println s!"USES {n}"
  for (producer,raw) in #[
      (`Poincare4D.ActualSupportedEndpointMatchingWindows.supportedEndpointMatchingWindowsTarget_holds,
        `Poincare4D.ActualSupportedEndpointMatchingWindows.supportedEndpointMatchingWindowsTarget),
      (`Poincare4D.ActualSupportedEndpointMatchingWindows.supportedEndpointMatchingWindowsDefaultTarget_holds,
        `Poincare4D.ActualSupportedEndpointMatchingWindows.supportedEndpointMatchingWindowsDefaultTarget)] do
    let some ci := env.find? producer | throwError "Missing producer {producer}"
    unless ci.type == mkConst raw do throwError "Frozen type changed: {producer}"
    liftIO <| IO.println s!"SUPPLIED {producer} {raw}"
  liftIO <| IO.println s!"ALL {count} private {privateCount} generated {generated} CLOSURE {seen.size} STD3 {allowed}"
