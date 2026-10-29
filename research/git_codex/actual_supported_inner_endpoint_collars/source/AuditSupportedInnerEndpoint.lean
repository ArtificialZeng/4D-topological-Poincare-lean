import SupportedInnerEndpointMain
import Lean

noncomputable section
set_option autoImplicit false
namespace Poincare4D.ActualSupportedInnerEndpointCollarsGate
open Poincare4D.ActualSupportedInnerEndpointCollars
theorem gate_inner : supportedInnerEndpointCollarsTarget := supportedInnerEndpointCollarsTarget_holds
end Poincare4D.ActualSupportedInnerEndpointCollarsGate

open Lean Elab Command in
run_cmd do
  let env := (← getEnv).setExporting false
  let allowed : Array Name := #[`propext, `Classical.choice, `Quot.sound]
  let owned : Array Name := #[`SupportedInnerEndpointTarget, `InnerEndpointAdaptationCore, `SupportedInnerEndpointMain, `AuditSupportedInnerEndpoint]
  let mut count := 0
  let mut privateCount := 0
  let mut generated := 0
  let mut moduleCounts : Std.HashMap Name Nat := {}
  for (n,ci) in env.constants.toList do
    let m := match env.getModuleIdxFor? n with
      | some i => env.header.moduleNames[i.toNat]!
      | none => `AuditSupportedInnerEndpoint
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
  let mut stack : Array Name := #[`Poincare4D.ActualSupportedInnerEndpointCollars.supportedInnerEndpointCollarsTarget_holds]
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
    `Poincare4D.ActualSupportedInnerEndpointCollars.closedInnerToStrictOuter,
    `Poincare4D.ActualSupportedInnerEndpointCollars.restrictedFamilyDomain,
    `Poincare4D.ActualSupportedInnerEndpointCollars.restrictedTubeImage,
    `Poincare4D.ActualSupportedInnerEndpointCollars.closed_strict_parameter_eq,
    `Poincare4D.ActualSupportedInnerEndpointCollars.produce_inner_endpoint_choices,
    `Poincare4D.ActualSupportedInnerEndpointCollars.new_common_radius_eq,
    `Poincare4D.ActualSupportedInnerEndpointCollars.new_endpoint_domain_eq_overlap,
    `Poincare4D.ActualSupportedInnerEndpointCollars.common_domain_in_restricted,
    `Poincare4D.ActualSupportedInnerEndpointCollars.new_domain_endpoint_in_restricted_tube,
    `Poincare4D.ActualSupportedInnerEndpointCollars.inner_source_parameter_inclusion,
    `Poincare4D.ActualSupportedInnerEndpointCollars.inner_endpoint_as_outer_strict,
    `Poincare4D.ActualSupportedInnerEndpointCollars.inner_closed_in_outer_open,
    `Poincare4D.ActualSupportedInnerEndpointCollars.inner_closed_in_restricted_tube,
    `Poincare4D.ActualOriginalSupportedEndpointCollars.originalSupportedEndpointCollarsTarget_holds,
    `Poincare4D.ActualOriginalSupportedEndpointCollars.produce_original_supported_endpoint_collar,
    `Poincare4D.ActualOriginalSupportedEndpointCollars.source_branch_circle_in_new_base,
    `Poincare4D.ActualOriginalSupportedEndpointCollars.source_branch_residual_inclusion,
    `Poincare4D.ActualOriginalSupportedEndpointCollars.OriginalSupportedEndpointCollar.circle_new_base,
    `Poincare4D.ActualOriginalSupportedEndpointCollars.OriginalSupportedEndpointCollar.source_domain,
    `Poincare4D.ActualOriginalSupportedEndpointCollars.endpointPhysical,
    `Poincare4D.ActualOriginalSupportedEndpointCollars.branchEndpointDomain,
    `Poincare4D.ActualSupportedEndpointMatchingWindows.supportedEndpointMatchingWindowsTarget_holds,
    `Poincare4D.ActualSupportedEndpointMatchingWindows.SupportedEndpointMatchingWindows.closed_source_domain,
    `Poincare4D.ActualSupportedEndpointMatchingWindows.SupportedEndpointMatchingWindows.endpoint_agreement,
    `Poincare4D.ActualSupportedEndpointMatchingWindows.SupportedEndpointMatchingWindows.eps_bound_lt,
    `Poincare4D.ActualSupportedEndpointMatchingWindows.SupportedEndpointMatchingWindows.eta_bound_lt,
    `Poincare4D.ActualSupportedEndpointMatchingWindows.SupportedEndpointMatchingWindows.closure_endpoint_range,
    `Poincare4D.ActualSupportedEndpointMatchingWindows.SupportedEndpointMatchingWindows.closed_in_old_V,
    `Poincare4D.ActualOriginalSupportedOverlap.overlap_cap_domain,
    `Poincare4D.ActualOriginalSupportedOverlap.overlap_opposing_domain,
    `Poincare4D.ActualOriginalSupportedOverlap.branch_endpoint_family,
    `Poincare4D.ActualOriginalSupportedOverlap.SupportedOverlapLocalization.refinements,
    `Poincare4D.ActualOriginalSupportedOverlap.SupportedOverlapLocalization.common_pos,
    `Poincare4D.ActualSupportedTubeCallerRefinement.SupportedTubeCallerRefinement.room,
    `Poincare4D.ActualUniformZeroFamilyRoom.UniformZeroFamilyRoom.source_contains,
    `Poincare4D.ActualOriginalOpenWindows.AttachingWindowRecognition.strict_range,
    `Poincare4D.ActualOriginalOpenWindows.AttachingWindowRecognition.compact_closed,
    `Poincare4D.ActualOriginalOpenWindows.AttachingWindowRecognition.closure_eq,
    `Poincare4D.ActualOriginalOpenWindows.AttachingWindowRecognition.core_inside,
    `Poincare4D.ActualOriginalAttachingCollar.TwoSidedAttachingCollar.cell_iff,
    `Poincare4D.ActualOriginalAttachingCollar.TwoSidedAttachingCollar.frontier_iff,
    `Poincare4D.ActualOriginalFiniteCollars.SeparatedOriginalCollars.V_disjoint,
    `Poincare4D.ActualOriginalFiniteCollars.SeparatedOriginalCollars.index_finite,
    `Poincare4D.ActualOriginalFiniteCollars.parameterInclusion,
    `Poincare4D.ActualOriginalOpenWindows.strictToClosed,
    `isCompact_iUnion]
  for n in required do
    unless seen.contains n do throwError "Actual supplier missing from proof closure: {n}"
    liftIO <| IO.println s!"USES {n}"
  let producer := `Poincare4D.ActualSupportedInnerEndpointCollars.supportedInnerEndpointCollarsTarget_holds
  let raw := `Poincare4D.ActualSupportedInnerEndpointCollars.supportedInnerEndpointCollarsTarget
  let some ci := env.find? producer | throwError "Missing producer {producer}"
  unless ci.type == mkConst raw do throwError "Frozen type changed: {producer}"
  liftIO <| IO.println s!"SUPPLIED {producer} {raw}"
  liftIO <| IO.println s!"ALL {count} private {privateCount} generated {generated} CLOSURE {seen.size} STD3 {allowed}"
