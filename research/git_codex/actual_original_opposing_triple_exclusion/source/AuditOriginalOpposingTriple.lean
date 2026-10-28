import OriginalOpposingTripleForget
import Lean

noncomputable section
set_option autoImplicit false
namespace Poincare4D.ActualOriginalOpposingTripleExclusionGate
open Poincare4D.ActualOriginalOpposingTripleExclusion
theorem gate_actual_original_inputs : originalOpposingTripleCapPairTarget :=
  originalOpposingTripleCapPairTarget_holds
example : protectedCrossingTripleTarget := protectedCrossingTripleTarget_holds
example : originalOpposingTripleFromWitnessTarget := originalOpposingTripleFromWitnessTarget_holds
example : originalOpposingTripleTarget := originalOpposingTripleTarget_holds
example := originalOpposingTriple_forget
example := originalOpposingTripleCapPair_forget
end Poincare4D.ActualOriginalOpposingTripleExclusionGate

open Lean Elab Command in
run_cmd do
  let env := (← getEnv).setExporting false
  let allowed : Array Name := #[`propext, `Classical.choice, `Quot.sound]
  let owned : Array Name := #[`ProtectedCrossingTripleTarget, `OriginalOpposingTripleTarget, `ProtectedCrossingTripleCore, `OriginalOpposingTripleCore, `OriginalOpposingTripleMain, `OriginalOpposingTripleCapMain, `OriginalOpposingTripleForget, `AuditOriginalOpposingTriple]
  let mut count := 0
  let mut privateCount := 0
  let mut generated := 0
  let mut moduleCounts : Std.HashMap Name Nat := {}
  for (n,ci) in env.constants.toList do
    let m := match env.getModuleIdxFor? n with
      | some i => env.header.moduleNames[i.toNat]!
      | none => `AuditOriginalOpposingTriple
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
  let mut stack : Array Name := #[`Poincare4D.ActualOriginalOpposingTripleExclusion.originalOpposingTripleCapPairTarget_holds]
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
    `Poincare4D.ActualOriginalOpposingSelfTransversality.originalOpposingSelfTransverseTarget_holds,
    `Poincare4D.ActualControlledTripleExclusion.controlledTripleExclusionTarget_holds,
    `Poincare4D.ActualFiniteTripleExclusion.exists_finite_triple_free_master_parameter,
    `Poincare4D.ActualFiniteTripleExclusion.no_selfTriples_of_uniform_separation_and_processed,
    `Poincare4D.ActualControlledSelfTransversality.family_controlled_homotopy,
    `Poincare4D.ActualImmersionSelfPairs.exists_open_injOn_of_native_rank,
    `Poincare4D.ActualOriginalOpposingTripleExclusion.protectedCrossingTripleTarget_holds,
    `Poincare4D.ActualOriginalOpposingSelfTransversality.protected_crossing_homotopy_trans,
    `Poincare4D.ActualOriginalTorusCompactIncidence.torusCompactIncidenceTarget_holds,
    `Poincare4D.ActualOriginalNativeGermTransport.originalNativeGermTransportTarget_holds,
    `Poincare4D.ActualOriginalOpposingTripleExclusion.originalOpposingTripleFromWitnessTarget_holds,
    `Poincare4D.ActualOriginalOpposingTripleExclusion.originalOpposingTripleTarget_holds,
    `Poincare4D.ActualOriginalFiniteSelfPlumbing.originalSelfPhysicalCapReadyTarget_holds,
    `Poincare4D.ActualOriginalFiniteSelfPlumbing.finiteSelfPlumbingTarget_holds,
    `Poincare4D.ActualOriginalBoundarySelfCleaning.cleanup_fixed_base]
  for n in required do
    unless seen.contains n do throwError "Actual supplier missing from proof closure: {n}"
    liftIO <| IO.println s!"USES {n}"
  for (p,t) in #[
      (`Poincare4D.ActualOriginalOpposingTripleExclusion.protectedCrossingTripleTarget_holds,
        `Poincare4D.ActualOriginalOpposingTripleExclusion.protectedCrossingTripleTarget),
      (`Poincare4D.ActualOriginalOpposingTripleExclusion.originalOpposingTripleFromWitnessTarget_holds,
        `Poincare4D.ActualOriginalOpposingTripleExclusion.originalOpposingTripleFromWitnessTarget),
      (`Poincare4D.ActualOriginalOpposingTripleExclusion.originalOpposingTripleTarget_holds,
        `Poincare4D.ActualOriginalOpposingTripleExclusion.originalOpposingTripleTarget),
      (`Poincare4D.ActualOriginalOpposingTripleExclusion.originalOpposingTripleCapPairTarget_holds,
        `Poincare4D.ActualOriginalOpposingTripleExclusion.originalOpposingTripleCapPairTarget)] do
    let some ci := env.find? p | throwError "Missing producer {p}"
    unless ci.type == mkConst t do throwError "Frozen type changed: {p}"
    liftIO <| IO.println s!"SUPPLIED {p} {t}"
  liftIO <| IO.println s!"ALL {count} private {privateCount} generated {generated} CLOSURE {seen.size} STD3 {allowed}"
