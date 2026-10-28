import OriginalOpposingCapMain
import Lean

noncomputable section
set_option autoImplicit false
namespace Poincare4D.ActualOriginalOpposingSelfTransversalityGate
open Poincare4D.ActualOriginalOpposingSelfTransversality
theorem gate_actual_original_inputs : originalGenericOpposingCapTarget :=
  originalGenericOpposingCapTarget_holds
example : originalOpposingSelfFromWitnessTarget := originalOpposingSelfFromWitnessTarget_holds
example : originalOpposingSelfTransverseTarget := originalOpposingSelfTransverseTarget_holds
example := originalOpposingSelfTransverse_raw
end Poincare4D.ActualOriginalOpposingSelfTransversalityGate

open Lean Elab Command in
run_cmd do
  let env := (← getEnv).setExporting false
  let allowed : Array Name := #[`propext, `Classical.choice, `Quot.sound]
  let owned : Array Name := #[`OriginalOpposingSelfTarget, `ProtectedCrossingSelfTarget,
    `ProtectedCrossingSelfCore, `ProtectedCrossingHomotopy, `OriginalOpposingSelfCore,
    `OriginalOpposingSelfMain, `OriginalOpposingCapTarget, `OriginalOpposingCapMain,
    `AuditOriginalOpposingSelf]
  let mut count := 0
  let mut privateCount := 0
  let mut generated := 0
  let mut moduleCounts : Std.HashMap Name Nat := {}
  for (n,ci) in env.constants.toList do
    let m := match env.getModuleIdxFor? n with
      | some i => env.header.moduleNames[i.toNat]!
      | none => `AuditOriginalOpposingSelf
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
  let mut stack : Array Name := #[`Poincare4D.ActualOriginalOpposingSelfTransversality.originalGenericOpposingCapTarget_holds]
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
    `Poincare4D.ActualOriginalControlledImmersion.originalNativeControlledImmersionTarget_holds,
    `Poincare4D.ActualControlledSelfTransversality.controlledSelfTransversalityTarget_holds,
    `Poincare4D.ActualControlledSelfTransversality.family_controlled_homotopy,
    `Poincare4D.ActualImmersionSelfPairs.exists_open_injOn_of_native_rank,
    `Poincare4D.ActualOriginalOpposingSelfTransversality.protectedCrossingSelfTarget_holds,
    `Poincare4D.ActualOriginalOpposingSelfTransversality.protected_crossing_homotopy_trans,
    `Poincare4D.ActualOriginalTorusCompactIncidence.torusCompactIncidenceTarget_holds,
    `Poincare4D.ActualOriginalNativeGermTransport.originalNativeGermTransportTarget_holds,
    `Poincare4D.ActualOriginalOpposingSelfTransversality.originalOpposingSelfFromWitnessTarget_holds,
    `Poincare4D.ActualOriginalOpposingSelfTransversality.originalOpposingSelfTransverseTarget_holds,
    `Poincare4D.ActualOriginalFixedSphereMixedTriples.originalMixedTripleCapReadyTarget_holds]
  for n in required do
    unless seen.contains n do throwError "Actual supplier missing from proof closure: {n}"
    liftIO <| IO.println s!"USES {n}"
  for (p,t) in #[
      (`Poincare4D.ActualOriginalOpposingSelfTransversality.protectedCrossingSelfTarget_holds,
        `Poincare4D.ActualOriginalOpposingSelfTransversality.protectedCrossingSelfTarget),
      (`Poincare4D.ActualOriginalOpposingSelfTransversality.originalOpposingSelfFromWitnessTarget_holds,
        `Poincare4D.ActualOriginalOpposingSelfTransversality.originalOpposingSelfFromWitnessTarget),
      (`Poincare4D.ActualOriginalOpposingSelfTransversality.originalOpposingSelfTransverseTarget_holds,
        `Poincare4D.ActualOriginalOpposingSelfTransversality.originalOpposingSelfTransverseTarget),
      (`Poincare4D.ActualOriginalOpposingSelfTransversality.originalGenericOpposingCapTarget_holds,
        `Poincare4D.ActualOriginalOpposingSelfTransversality.originalGenericOpposingCapTarget)] do
    let some ci := env.find? p | throwError "Missing producer {p}"
    unless ci.type == mkConst t do throwError "Frozen type changed: {p}"
    liftIO <| IO.println s!"SUPPLIED {p} {t}"
  liftIO <| IO.println s!"ALL {count} private {privateCount} generated {generated} CLOSURE {seen.size} STD3 {allowed}"
