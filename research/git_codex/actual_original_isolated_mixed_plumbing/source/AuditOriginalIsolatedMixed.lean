import OriginalIsolatedMixedForget
import AuditNativeDifference
import Lean

noncomputable section
set_option autoImplicit false
namespace Poincare4D.ActualOriginalIsolatedMixedPlumbingGate
open Poincare4D.ActualOriginalIsolatedMixedPlumbing
theorem gate_actual_original_inputs : originalIsolatedMixedCapPairTarget :=
  originalIsolatedMixedCapPairTarget_holds
example : originalIsolatedMixedCapReadyTarget := originalIsolatedMixedCapReadyTarget_holds
example := originalIsolatedMixedCapReady_forget
example := originalIsolatedMixedCapPair_forget
end Poincare4D.ActualOriginalIsolatedMixedPlumbingGate

open Lean Elab Command in
run_cmd do
  let env := (← getEnv).setExporting false
  let allowed : Array Name := #[`propext, `Classical.choice, `Quot.sound]
  let owned : Array Name := #[`IsolatedMixedPlumbingTarget, `OriginalIsolatedMixedTarget,
    `NativeComplementaryDifferenceCore, `AuditNativeDifference, `PlumbingAtRadius,
    `MixedBranchIsolation, `ControlledPlumbingRadius, `IsolatedMixedPlumbingCore,
    `MixedSourceGeometry, `OriginalIsolatedMixedCore, `OriginalIsolatedMixedMain,
    `OriginalIsolatedMixedForget, `AuditOriginalIsolatedMixed]
  let mut count := 0
  let mut privateCount := 0
  let mut generated := 0
  let mut moduleCounts : Std.HashMap Name Nat := {}
  for (n,ci) in env.constants.toList do
    let m := match env.getModuleIdxFor? n with
      | some i => env.header.moduleNames[i.toNat]!
      | none => `AuditOriginalIsolatedMixed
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
  let mut stack : Array Name := #[`Poincare4D.ActualOriginalIsolatedMixedPlumbing.originalIsolatedMixedCapPairTarget_holds]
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
    `Poincare4D.ActualOriginalJointMixedTriples.originalJointMixedCapPairTarget_holds,
    `Poincare4D.ActualDoublePointNormalForm.doublePointTarget_holds,
    `Poincare4D.ActualDoublePointPlumbing.inverse_chart_embedding,
    `Poincare4D.ActualDoublePointPlumbing.inverse_chart_fullrank,
    `Poincare4D.ActualDoublePointPlumbing.originalQuotientBasis,
    `Poincare4D.ActualDoublePointPlumbing.originalQuotientBasis_apply,
    `Poincare4D.ActualOriginalIsolatedMixedPlumbing.nativeComplementaryDifferenceTarget_holds,
    `Poincare4D.ActualOriginalIsolatedMixedPlumbing.mixed_branch_isolation,
    `Poincare4D.ActualOriginalIsolatedMixedPlumbing.controlled_mixed_plumbing_radius,
    `Poincare4D.ActualOriginalIsolatedMixedPlumbing.plumbing_at_radius,
    `Poincare4D.ActualOriginalIsolatedMixedPlumbing.mixed_source_unique,
    `Poincare4D.ActualOriginalIsolatedMixedPlumbing.mixed_source_interiors,
    `Poincare4D.ActualOriginalIsolatedMixedPlumbing.mixed_source_pair_image_injective,
    `Poincare4D.ActualOriginalIsolatedMixedPlumbing.isolatedMixedPlumbingTarget_holds,
    `Poincare4D.ActualOriginalIsolatedMixedPlumbing.originalIsolatedMixedCapReady_of_joint,
    `Poincare4D.ActualOriginalOpposingSelfTransversality.originalOpposingSelfTransverseTarget_holds]
  for n in required do
    unless seen.contains n do throwError "Actual supplier missing from proof closure: {n}"
    liftIO <| IO.println s!"USES {n}"
  for (p,t) in #[
      (`Poincare4D.ActualOriginalIsolatedMixedPlumbing.nativeComplementaryDifferenceTarget_holds,
        `Poincare4D.ActualOriginalIsolatedMixedPlumbing.nativeComplementaryDifferenceTarget),
      (`Poincare4D.ActualOriginalIsolatedMixedPlumbing.isolatedMixedPlumbingTarget_holds,
        `Poincare4D.ActualOriginalIsolatedMixedPlumbing.isolatedMixedPlumbingTarget),
      (`Poincare4D.ActualOriginalIsolatedMixedPlumbing.originalIsolatedMixedCapReadyTarget_holds,
        `Poincare4D.ActualOriginalIsolatedMixedPlumbing.originalIsolatedMixedCapReadyTarget),
      (`Poincare4D.ActualOriginalIsolatedMixedPlumbing.originalIsolatedMixedCapPairTarget_holds,
        `Poincare4D.ActualOriginalIsolatedMixedPlumbing.originalIsolatedMixedCapPairTarget)] do
    let some ci := env.find? p | throwError "Missing producer {p}"
    unless ci.type == mkConst t do throwError "Frozen type changed: {p}"
    liftIO <| IO.println s!"SUPPLIED {p} {t}"
  liftIO <| IO.println s!"ALL {count} private {privateCount} generated {generated} CLOSURE {seen.size} STD3 {allowed}"
