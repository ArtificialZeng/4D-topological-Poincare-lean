import OriginalJointResidualForget
import Lean

noncomputable section
set_option autoImplicit false
namespace Poincare4D.ActualOriginalJointResidualGate
open Poincare4D.ActualOriginalJointResidual
theorem gate_actual_original_inputs : originalResidualCapPairTarget :=
  originalResidualCapPairTarget_holds
example : residualInjectiveDisjointTarget := residualInjectiveDisjointTarget_holds
example : residualEmbeddedTarget := residualEmbeddedTarget_holds
example : originalResidualCapFromReadyTarget := originalResidualCapFromReadyTarget_holds
example := originalResidualCapReady_forget
example := originalResidualCapPair_forget
end Poincare4D.ActualOriginalJointResidualGate

open Lean Elab Command in
run_cmd do
  let env := (← getEnv).setExporting false
  let allowed : Array Name := #[`propext, `Classical.choice, `Quot.sound]
  let owned : Array Name := #[`JointResidualTarget, `OriginalJointResidualTarget, `ResidualInjectivityCore, `ResidualCompactEmbeddingCore, `OriginalJointResidualCore, `OriginalJointResidualMain, `OriginalJointResidualForget, `AuditOriginalJointResidual]
  let mut count := 0
  let mut privateCount := 0
  let mut generated := 0
  let mut moduleCounts : Std.HashMap Name Nat := {}
  for (n,ci) in env.constants.toList do
    let m := match env.getModuleIdxFor? n with
      | some i => env.header.moduleNames[i.toNat]!
      | none => `AuditOriginalJointResidual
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
  let mut stack : Array Name := #[`Poincare4D.ActualOriginalJointResidual.originalResidualCapPairTarget_holds]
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
    `Poincare4D.ActualOriginalJointWholeSource.originalWholeSourceCapPairTarget_holds,
    `Poincare4D.ActualOriginalJointWholeSource.jointWholeSourceTarget_holds,
    `Poincare4D.ActualOriginalJointResidual.residualInjectiveDisjointTarget_holds,
    `Poincare4D.ActualOriginalJointResidual.residualEmbeddedTarget_holds,
    `Poincare4D.ActualOriginalJointResidual.atlas_residual_injective,
    `Poincare4D.ActualOriginalJointResidual.cap_open_feet,
    `Poincare4D.ActualOriginalJointResidual.opposing_open_feet,
    `Poincare4D.ActualOriginalCutOpposingSelfPlumbing.FiniteSelfAvoidingAtlas.all_preimages,
    `Poincare4D.ActualOriginalJointPlumbing.JointFinitePlumbing.cap_feet_interior,
    `Poincare4D.ActualOriginalJointPlumbing.JointFinitePlumbing.opposing_feet_interior,
    `Continuous.isClosedEmbedding,
    `isCompact_iff_compactSpace,
    `Poincare4D.ActualOriginalJointResidual.originalResidualCapFromReadyTarget_holds]
  for n in required do
    unless seen.contains n do throwError "Actual supplier missing from proof closure: {n}"
    liftIO <| IO.println s!"USES {n}"
  for (p,t) in #[
      (`Poincare4D.ActualOriginalJointResidual.residualInjectiveDisjointTarget_holds,
        `Poincare4D.ActualOriginalJointResidual.residualInjectiveDisjointTarget),
      (`Poincare4D.ActualOriginalJointResidual.residualEmbeddedTarget_holds,
        `Poincare4D.ActualOriginalJointResidual.residualEmbeddedTarget),
      (`Poincare4D.ActualOriginalJointResidual.originalResidualCapFromReadyTarget_holds,
        `Poincare4D.ActualOriginalJointResidual.originalResidualCapFromReadyTarget),
      (`Poincare4D.ActualOriginalJointResidual.originalResidualCapPairTarget_holds,
        `Poincare4D.ActualOriginalJointResidual.originalResidualCapPairTarget)] do
    let some ci := env.find? p | throwError "Missing producer {p}"
    unless ci.type == mkConst t do throwError "Frozen type changed: {p}"
    liftIO <| IO.println s!"SUPPLIED {p} {t}"
  liftIO <| IO.println s!"ALL {count} private {privateCount} generated {generated} CLOSURE {seen.size} STD3 {allowed}"
