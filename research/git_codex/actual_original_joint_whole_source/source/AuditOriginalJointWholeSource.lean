import OriginalJointWholeSourceForget
import Lean

noncomputable section
set_option autoImplicit false
namespace Poincare4D.ActualOriginalJointWholeSourceGate
open Poincare4D.ActualOriginalJointWholeSource
theorem gate_actual_original_inputs : originalWholeSourceCapPairTarget :=
  originalWholeSourceCapPairTarget_holds
example : capSelfImagesAvoidOpposingTarget := capSelfImagesAvoidOpposingTarget_holds
example : jointWholeSourceTarget := jointWholeSourceTarget_holds
example : originalWholeSourceCapFromReadyTarget := originalWholeSourceCapFromReadyTarget_holds
example := originalWholeSourceCapReady_forget
example := originalWholeSourceCapPair_forget
end Poincare4D.ActualOriginalJointWholeSourceGate

open Lean Elab Command in
run_cmd do
  let env := (← getEnv).setExporting false
  let allowed : Array Name := #[`propext, `Classical.choice, `Quot.sound]
  let owned : Array Name := #[`JointWholeSourceTarget, `OriginalJointWholeSourceTarget, `JointOppositeAvoidanceCore, `JointCapRefinementCore, `JointWholeSourceLaws, `OriginalJointWholeSourceCore, `OriginalJointWholeSourceMain, `OriginalJointWholeSourceForget, `AuditOriginalJointWholeSource]
  let mut count := 0
  let mut privateCount := 0
  let mut generated := 0
  let mut moduleCounts : Std.HashMap Name Nat := {}
  for (n,ci) in env.constants.toList do
    let m := match env.getModuleIdxFor? n with
      | some i => env.header.moduleNames[i.toNat]!
      | none => `AuditOriginalJointWholeSource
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
  let mut stack : Array Name := #[`Poincare4D.ActualOriginalJointWholeSource.originalWholeSourceCapPairTarget_holds]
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
    `Poincare4D.ActualOriginalJointPlumbing.originalJointPlumbingCapPairTarget_holds,
    `Poincare4D.ActualOriginalJointPlumbing.jointFinitePlumbingTarget_holds,
    `Poincare4D.ActualOriginalJointPlumbing.jointCentersInjectiveTarget_holds,
    `Poincare4D.ActualOriginalJointWholeSource.capSelfImagesAvoidOpposingTarget_holds,
    `Poincare4D.ActualOriginalJointWholeSource.refine_cap_models,
    `Poincare4D.ActualOriginalJointWholeSource.whole_source_recognition,
    `Poincare4D.ActualOriginalJointWholeSource.union_inter_of_avoids,
    `Poincare4D.ActualOriginalJointWholeSource.source_preimage_empty_of_avoids,
    `Poincare4D.ActualOriginalJointWholeSource.jointWholeSourceTarget_holds,
    `Poincare4D.ActualOriginalJointWholeSource.originalWholeSourceCapFromReadyTarget_holds,
    `Poincare4D.ActualOriginalFiniteSelfPlumbing.self_image_not_mem_mixed_neighborhood,
    `Poincare4D.ActualOriginalFiniteSelfPlumbing.selfPlumbingShrinkTarget_holds,
    `Poincare4D.ActualOriginalInteriorSelfPlumbing.IsolatedSelfPlumbing.whole_source_preimage,
    `Poincare4D.ActualOriginalInteriorSelfPlumbing.IsolatedSelfPlumbing.whole_model_image,
    `Poincare4D.ActualOriginalClosedMixedPairs.ClosedMixedPairRecognition.left_source_preimage,
    `Poincare4D.ActualOriginalClosedMixedPairs.ClosedMixedPairRecognition.right_source_preimage,
    `Poincare4D.ActualOriginalClosedMixedPairs.ClosedMixedPairRecognition.left_model_image,
    `Poincare4D.ActualOriginalClosedMixedPairs.ClosedMixedPairRecognition.right_model_image,
    `Poincare4D.ActualOriginalFiniteMixedPlumbing.mixedCell_isCompact,
    `Poincare4D.ActualOriginalFiniteMixedPlumbing.mixedCell_subset_neighborhood]
  for n in required do
    unless seen.contains n do throwError "Actual supplier missing from proof closure: {n}"
    liftIO <| IO.println s!"USES {n}"
  for (p,t) in #[
      (`Poincare4D.ActualOriginalJointWholeSource.capSelfImagesAvoidOpposingTarget_holds,
        `Poincare4D.ActualOriginalJointWholeSource.capSelfImagesAvoidOpposingTarget),
      (`Poincare4D.ActualOriginalJointWholeSource.jointWholeSourceTarget_holds,
        `Poincare4D.ActualOriginalJointWholeSource.jointWholeSourceTarget),
      (`Poincare4D.ActualOriginalJointWholeSource.originalWholeSourceCapFromReadyTarget_holds,
        `Poincare4D.ActualOriginalJointWholeSource.originalWholeSourceCapFromReadyTarget),
      (`Poincare4D.ActualOriginalJointWholeSource.originalWholeSourceCapPairTarget_holds,
        `Poincare4D.ActualOriginalJointWholeSource.originalWholeSourceCapPairTarget)] do
    let some ci := env.find? p | throwError "Missing producer {p}"
    unless ci.type == mkConst t do throwError "Frozen type changed: {p}"
    liftIO <| IO.println s!"SUPPLIED {p} {t}"
  liftIO <| IO.println s!"ALL {count} private {privateCount} generated {generated} CLOSURE {seen.size} STD3 {allowed}"
