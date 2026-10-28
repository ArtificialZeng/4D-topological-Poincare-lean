import OriginalJointPlumbingForget
import Lean

noncomputable section
set_option autoImplicit false
namespace Poincare4D.ActualOriginalJointPlumbingGate
open Poincare4D.ActualOriginalJointPlumbing
theorem gate_actual_original_inputs : originalJointPlumbingCapPairTarget :=
  originalJointPlumbingCapPairTarget_holds
example : jointCentersInjectiveTarget := jointCentersInjectiveTarget_holds
example : jointFinitePlumbingTarget := jointFinitePlumbingTarget_holds
example : originalJointPlumbingCapFromReadyTarget := originalJointPlumbingCapFromReadyTarget_holds
example := originalJointPlumbingCapReady_forget
example := originalJointPlumbingCapPair_forget
end Poincare4D.ActualOriginalJointPlumbingGate

open Lean Elab Command in
run_cmd do
  let env := (← getEnv).setExporting false
  let allowed : Array Name := #[`propext, `Classical.choice, `Quot.sound]
  let owned : Array Name := #[`JointPlumbingTarget, `OriginalJointPlumbingTarget, `JointCentreCore, `JointShrinkCore, `OriginalJointPlumbingCore, `OriginalJointPlumbingMain, `OriginalJointPlumbingForget, `AuditOriginalJointPlumbing]
  let mut count := 0
  let mut privateCount := 0
  let mut generated := 0
  let mut moduleCounts : Std.HashMap Name Nat := {}
  for (n,ci) in env.constants.toList do
    let m := match env.getModuleIdxFor? n with
      | some i => env.header.moduleNames[i.toNat]!
      | none => `AuditOriginalJointPlumbing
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
  let mut stack : Array Name := #[`Poincare4D.ActualOriginalJointPlumbing.originalJointPlumbingCapPairTarget_holds]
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
    `Poincare4D.ActualOriginalCutMixedSource.originalCutMixedCapPairTarget_holds,
    `Poincare4D.ActualOriginalJointPlumbing.jointCentersInjectiveTarget_holds,
    `Poincare4D.ActualOriginalJointPlumbing.jointFinitePlumbingTarget_holds,
    `Poincare4D.ActualOriginalFiniteMixedPlumbing.finite_injective_open_separation,
    `Poincare4D.ActualOriginalFiniteSelfPlumbing.self_image_not_mem_mixed_neighborhood,
    `Poincare4D.ActualOriginalCutOpposingSelfPlumbing.right_self_image_not_mem_mixed,
    `Poincare4D.ActualOriginalFiniteMixedPlumbing.mixedPlumbingShrinkTarget_holds,
    `Poincare4D.ActualOriginalFiniteSelfPlumbing.selfPlumbingShrinkTarget_holds,
    `Poincare4D.ActualOriginalFiniteMixedPlumbing.left_source_mapsTo,
    `Poincare4D.ActualOriginalFiniteMixedPlumbing.right_source_mapsTo,
    `Poincare4D.ActualOriginalFiniteMixedPlumbing.mixedCell_isCompact,
    `Poincare4D.ActualOriginalClosedMixedPairs.finiteMixedPairRecognitionTarget_holds,
    `Poincare4D.ActualOriginalJointPlumbing.actual_left_foot,
    `Poincare4D.ActualOriginalJointPlumbing.actual_right_foot,
    `Poincare4D.ActualOriginalJointPlumbing.strict_foot_interior,
    `Poincare4D.ActualOriginalJointPlumbing.self_feet_mapsTo,
    `Poincare4D.ActualOriginalJointPlumbing.capAtlasForgetMixed,
    `Poincare4D.ActualOriginalJointPlumbing.opposingAtlasForgetMixed,
    `Poincare4D.ActualOriginalJointPlumbing.originalJointPlumbingCapFromReadyTarget_holds]
  for n in required do
    unless seen.contains n do throwError "Actual supplier missing from proof closure: {n}"
    liftIO <| IO.println s!"USES {n}"
  for (p,t) in #[
      (`Poincare4D.ActualOriginalJointPlumbing.jointCentersInjectiveTarget_holds,
        `Poincare4D.ActualOriginalJointPlumbing.jointCentersInjectiveTarget),
      (`Poincare4D.ActualOriginalJointPlumbing.jointFinitePlumbingTarget_holds,
        `Poincare4D.ActualOriginalJointPlumbing.jointFinitePlumbingTarget),
      (`Poincare4D.ActualOriginalJointPlumbing.originalJointPlumbingCapFromReadyTarget_holds,
        `Poincare4D.ActualOriginalJointPlumbing.originalJointPlumbingCapFromReadyTarget),
      (`Poincare4D.ActualOriginalJointPlumbing.originalJointPlumbingCapPairTarget_holds,
        `Poincare4D.ActualOriginalJointPlumbing.originalJointPlumbingCapPairTarget)] do
    let some ci := env.find? p | throwError "Missing producer {p}"
    unless ci.type == mkConst t do throwError "Frozen type changed: {p}"
    liftIO <| IO.println s!"SUPPLIED {p} {t}"
  liftIO <| IO.println s!"ALL {count} private {privateCount} generated {generated} CLOSURE {seen.size} STD3 {allowed}"
