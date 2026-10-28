import OriginalCutOpposingSelfForget
import AuditCutOpposingSelfLeaf
import Lean

noncomputable section
set_option autoImplicit false
namespace Poincare4D.ActualOriginalCutOpposingSelfPlumbingGate
open Poincare4D.ActualOriginalCutOpposingSelfPlumbing
theorem gate_actual_original_inputs : originalCutOpposingSelfCapPairTarget :=
  originalCutOpposingSelfCapPairTarget_holds
example : cutFullSelfPlumbingTarget := cutFullSelfPlumbingTarget_holds
example : finiteSelfAvoidingAtlasTarget := finiteSelfAvoidingAtlasTarget_holds
example : originalCutOpposingSelfCapFromReadyTarget := originalCutOpposingSelfCapFromReadyTarget_holds
example := originalCutOpposingSelfCapReady_forget
example := originalCutOpposingSelfCapPair_forget
end Poincare4D.ActualOriginalCutOpposingSelfPlumbingGate

open Lean Elab Command in
run_cmd do
  let env := (← getEnv).setExporting false
  let allowed : Array Name := #[`propext, `Classical.choice, `Quot.sound]
  let owned : Array Name := #[`CutOpposingSelfTarget, `OriginalCutOpposingSelfTarget, `CutOpposingSelfCore, `AuditCutOpposingSelfLeaf, `FiniteSelfAvoidingCore, `CutSelfObstacleLaws, `OriginalCutOpposingSelfCore, `OriginalCutOpposingSelfMain, `OriginalCutOpposingSelfForget, `AuditOriginalCutOpposingSelf]
  let mut count := 0
  let mut privateCount := 0
  let mut generated := 0
  let mut moduleCounts : Std.HashMap Name Nat := {}
  for (n,ci) in env.constants.toList do
    let m := match env.getModuleIdxFor? n with
      | some i => env.header.moduleNames[i.toNat]!
      | none => `AuditOriginalCutOpposingSelf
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
  let mut stack : Array Name := #[`Poincare4D.ActualOriginalCutOpposingSelfPlumbing.originalCutOpposingSelfCapPairTarget_holds]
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
    `Poincare4D.ActualOriginalOpposingCleanRadius.originalRadiusCutCapPairTarget_holds,
    `Poincare4D.ActualOriginalOpposingTripleExclusion.originalOpposingTripleFromWitnessTarget_holds,
    `Poincare4D.ActualOriginalCutOpposingSelfPlumbing.cut_pair_interior,
    `Poincare4D.ActualOriginalCutOpposingSelfPlumbing.cutFullSelfPlumbingTarget_holds,
    `Poincare4D.ActualOriginalCutOpposingSelfPlumbing.finiteSelfAvoidingAtlasTarget_holds,
    `Poincare4D.ActualOriginalFiniteMixedPlumbing.finiteMixedPlumbingTarget_holds,
    `Poincare4D.ActualOriginalFiniteSelfPlumbing.finiteSelfPlumbingTarget_holds,
    `Poincare4D.ActualOriginalFiniteSelfPlumbing.selfPlumbingShrinkTarget_holds,
    `Poincare4D.ActualOriginalInteriorSelfPlumbing.self_whole_source_laws,
    `Poincare4D.ActualOriginalFiniteMixedPlumbing.left_source_mapsTo,
    `Poincare4D.ActualOriginalFiniteMixedPlumbing.right_source_mapsTo,
    `Poincare4D.ActualOriginalCutOpposingSelfPlumbing.double_images_source_mono,
    `Poincare4D.ActualOriginalCutOpposingSelfPlumbing.mixed_right_injective,
    `Poincare4D.ActualOriginalCutOpposingSelfPlumbing.right_self_image_not_mem_mixed,
    `Poincare4D.ActualOriginalCutOpposingSelfPlumbing.cut_self_obstacle_disjoint,
    `Poincare4D.ActualOriginalCutOpposingSelfPlumbing.originalCutOpposingSelfCapFromReadyTarget_holds]
  for n in required do
    unless seen.contains n do throwError "Actual supplier missing from proof closure: {n}"
    liftIO <| IO.println s!"USES {n}"
  for (p,t) in #[
      (`Poincare4D.ActualOriginalCutOpposingSelfPlumbing.cutFullSelfPlumbingTarget_holds,
        `Poincare4D.ActualOriginalCutOpposingSelfPlumbing.cutFullSelfPlumbingTarget),
      (`Poincare4D.ActualOriginalCutOpposingSelfPlumbing.finiteSelfAvoidingAtlasTarget_holds,
        `Poincare4D.ActualOriginalCutOpposingSelfPlumbing.finiteSelfAvoidingAtlasTarget),
      (`Poincare4D.ActualOriginalCutOpposingSelfPlumbing.originalCutOpposingSelfCapFromReadyTarget_holds,
        `Poincare4D.ActualOriginalCutOpposingSelfPlumbing.originalCutOpposingSelfCapFromReadyTarget),
      (`Poincare4D.ActualOriginalCutOpposingSelfPlumbing.originalCutOpposingSelfCapPairTarget_holds,
        `Poincare4D.ActualOriginalCutOpposingSelfPlumbing.originalCutOpposingSelfCapPairTarget)] do
    let some ci := env.find? p | throwError "Missing producer {p}"
    unless ci.type == mkConst t do throwError "Frozen type changed: {p}"
    liftIO <| IO.println s!"SUPPLIED {p} {t}"
  liftIO <| IO.println s!"ALL {count} private {privateCount} generated {generated} CLOSURE {seen.size} STD3 {allowed}"
