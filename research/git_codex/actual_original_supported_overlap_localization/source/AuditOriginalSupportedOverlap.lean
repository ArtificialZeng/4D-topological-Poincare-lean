import OriginalSupportedOverlapForget
import AuditSupportedTubeCallerRefinement
import AuditSupportedMatchingWindows
import Lean

noncomputable section
set_option autoImplicit false
namespace Poincare4D.ActualOriginalSupportedOverlapGate
open Poincare4D.ActualOriginalSupportedOverlap
theorem gate_original : originalSupportedOverlapPairTarget := originalSupportedOverlapPairTarget_holds
example : supportedOverlapRecoveryTarget := supportedOverlapRecoveryTarget_holds
example : supportedOverlapLocalizationTarget := supportedOverlapLocalizationTarget_holds
example : originalSupportedOverlapFromReadyTarget := originalSupportedOverlapFromReadyTarget_holds
example : originalSupportedOverlapForgetTarget := originalSupportedOverlapForgetTarget_holds
example : originalSupportedOverlapPairForgetTarget := originalSupportedOverlapPairForgetTarget_holds
end Poincare4D.ActualOriginalSupportedOverlapGate

open Lean Elab Command in
run_cmd do
  let env := (← getEnv).setExporting false
  let allowed : Array Name := #[`propext, `Classical.choice, `Quot.sound]
  let owned : Array Name := #[`SupportedOverlapRecoveryTarget, `SupportedOverlapRecoveryCore, `SupportedOverlapTarget, `SupportedOverlapRoomCore, `SupportedOverlapLocalizationCore, `OriginalSupportedOverlapReadyTarget, `OriginalSupportedOverlapForgetTarget, `OriginalSupportedOverlapReadyCore, `OriginalSupportedOverlapMain, `OriginalSupportedOverlapForget, `AuditOriginalSupportedOverlap, `SupportedTubeCallerRefinementTarget, `SupportedRoomRestrictionCore, `SupportedTubeCallerRefinementCore, `AuditSupportedTubeCallerRefinement, `SupportedMatchingWindowsTarget, `EndpointMatchingCollarCore, `NewSeparatedWindowCore, `SupportedMatchingWindowsMain, `AuditSupportedMatchingWindows]
  let mut count := 0
  let mut privateCount := 0
  let mut generated := 0
  let mut moduleCounts : Std.HashMap Name Nat := {}
  for (n,ci) in env.constants.toList do
    let m := match env.getModuleIdxFor? n with
      | some i => env.header.moduleNames[i.toNat]!
      | none => `AuditOriginalSupportedOverlap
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
  let mut stack : Array Name := #[`Poincare4D.ActualOriginalSupportedOverlap.originalSupportedOverlapPairTarget_holds, `Poincare4D.ActualOriginalSupportedOverlap.originalSupportedOverlapPairForgetTarget_holds]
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
    `Poincare4D.ActualOriginalSupportedOverlap.supportedOverlapRecoveryTarget_holds,
    `Poincare4D.ActualOriginalSupportedOverlap.supportedOverlapLocalizationTarget_holds,
    `Poincare4D.ActualOriginalSupportedOverlap.originalSupportedOverlapFromReadyTarget_holds,
    `Poincare4D.ActualOriginalSupportedOverlap.produce_overlap_refinements,
    `Poincare4D.ActualOriginalSupportedOverlap.overlap_common_old,
    `Poincare4D.ActualOriginalSupportedOverlap.overlap_branch_larger_domain,
    `Poincare4D.ActualOriginalSupportedOverlap.branch_endpoint_family,
    `Poincare4D.ActualOriginalSupportedOverlap.overlap_family_old_image,
    `Poincare4D.ActualOriginalSupportedOverlap.overlap_family_caller,
    `Poincare4D.ActualOriginalSupportedOverlap.caller_old_image_matching,
    `Poincare4D.ActualOriginalSupportedOverlap.overlap_endpoint_matching,
    `Poincare4D.ActualOriginalSupportedOverlap.matching_window_link,
    `Poincare4D.ActualOriginalFiniteSupportedKIsotopy.originalSupportedKPairTarget_holds,
    `Poincare4D.ActualSupportedEndpointMatchingWindows.supportedEndpointMatchingWindowsDefaultTarget_holds,
    `Poincare4D.ActualSupportedEndpointMatchingWindows.supportedEndpointMatchingWindowsTarget_holds,
    `Poincare4D.ActualSupportedEndpointMatchingWindows.produce_matching_branch_data,
    `Poincare4D.ActualSupportedEndpointMatchingWindows.appendSeparatedCollars,
    `Poincare4D.ActualSupportedTubeCallerRefinement.produce_supported_tube_caller_refinement,
    `Poincare4D.ActualSupportedTubeCallerRefinement.supported_physical_joint_continuous,
    `Poincare4D.ActualSupportedTubeCallerRefinement.restrictResidualFamilyRoom,
    `Poincare4D.ActualOriginalTubeWindows.caller_sets_open,
    `Poincare4D.ActualOriginalTubeWindows.cap_zero_in_caller,
    `Poincare4D.ActualOriginalTubeWindows.opposing_zero_in_caller,
    `Poincare4D.ActualOriginalTubeWindows.window_cell_index_eq,
    `Poincare4D.ActualOriginalTubeWindows.old_window_in_owner_tube,
    `Poincare4D.ActualOriginalSupportedEndpointCollars.endpointPhysical_injOn_new_domain,
    `Poincare4D.ActualOriginalOpenWindows.attachingWindowRecognitionTarget_holds,
    `generalized_tube_lemma]
  for n in required do
    unless seen.contains n do throwError "Actual supplier missing from proof closure: {n}"
    liftIO <| IO.println s!"USES {n}"
  for (p,t) in #[
      (`Poincare4D.ActualOriginalSupportedOverlap.supportedOverlapRecoveryTarget_holds, `Poincare4D.ActualOriginalSupportedOverlap.supportedOverlapRecoveryTarget),
      (`Poincare4D.ActualOriginalSupportedOverlap.supportedOverlapLocalizationTarget_holds, `Poincare4D.ActualOriginalSupportedOverlap.supportedOverlapLocalizationTarget),
      (`Poincare4D.ActualOriginalSupportedOverlap.originalSupportedOverlapFromReadyTarget_holds, `Poincare4D.ActualOriginalSupportedOverlap.originalSupportedOverlapFromReadyTarget),
      (`Poincare4D.ActualOriginalSupportedOverlap.originalSupportedOverlapPairTarget_holds, `Poincare4D.ActualOriginalSupportedOverlap.originalSupportedOverlapPairTarget),
      (`Poincare4D.ActualOriginalSupportedOverlap.originalSupportedOverlapForgetTarget_holds, `Poincare4D.ActualOriginalSupportedOverlap.originalSupportedOverlapForgetTarget),
      (`Poincare4D.ActualOriginalSupportedOverlap.originalSupportedOverlapPairForgetTarget_holds, `Poincare4D.ActualOriginalSupportedOverlap.originalSupportedOverlapPairForgetTarget),
      (`Poincare4D.ActualSupportedTubeCallerRefinement.supportedTubeCallerRefinementTarget_holds, `Poincare4D.ActualSupportedTubeCallerRefinement.supportedTubeCallerRefinementTarget),
      (`Poincare4D.ActualSupportedEndpointMatchingWindows.supportedEndpointMatchingWindowsTarget_holds, `Poincare4D.ActualSupportedEndpointMatchingWindows.supportedEndpointMatchingWindowsTarget),
      (`Poincare4D.ActualSupportedEndpointMatchingWindows.supportedEndpointMatchingWindowsDefaultTarget_holds, `Poincare4D.ActualSupportedEndpointMatchingWindows.supportedEndpointMatchingWindowsDefaultTarget)] do
    let some ci := env.find? p | throwError "Missing producer {p}"
    unless ci.type == mkConst t do throwError "Frozen type changed: {p}"
    liftIO <| IO.println s!"SUPPLIED {p} {t}"
  liftIO <| IO.println s!"ALL {count} private {privateCount} generated {generated} CLOSURE {seen.size} STD3 {allowed}"
