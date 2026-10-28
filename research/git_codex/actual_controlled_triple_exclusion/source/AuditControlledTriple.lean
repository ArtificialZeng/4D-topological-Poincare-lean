import ControlledTripleCore
import Lean

noncomputable section
set_option autoImplicit false
namespace Poincare4D.ActualControlledTripleExclusionGate
open Poincare4D.ActualControlledTripleExclusion
theorem gate_actual_generic_inputs : controlledTripleExclusionTarget :=
  controlledTripleExclusionTarget_holds
end Poincare4D.ActualControlledTripleExclusionGate

open Lean Elab Command in
run_cmd do
  let env := (← getEnv).setExporting false
  let allowed : Array Name := #[`propext, `Classical.choice, `Quot.sound]
  let owned : Array Name := #[`ControlledTripleTarget, `ControlledTripleCore, `AuditControlledTriple]
  let mut count := 0
  let mut privateCount := 0
  let mut generated := 0
  let mut moduleCounts : Std.HashMap Name Nat := {}
  for (n,ci) in env.constants.toList do
    let m := match env.getModuleIdxFor? n with
      | some i => env.header.moduleNames[i.toNat]!
      | none => `AuditControlledTriple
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
  let mut stack : Array Name := #[`Poincare4D.ActualControlledTripleExclusion.controlledTripleExclusionTarget_holds]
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
    `Poincare4D.ActualFiniteTripleExclusion.exists_indexed_original_triple_data,
    `Poincare4D.ActualTripleMasterBall.tripleMasterBallTarget_holds,
    `Poincare4D.ActualFiniteTripleExclusion.exists_finite_triple_free_master_parameter,
    `Poincare4D.ActualFiniteTripleExclusion.no_selfTriples_of_uniform_separation_and_processed,
    `Poincare4D.ActualFiniteTripleExclusion.packetBumps_compact,
    `Poincare4D.ActualFiniteTripleExclusion.packetBumps_permitted,
    `Poincare4D.ActualFiniteTripleExclusion.triple_master_relative_replacement,
    `Poincare4D.ActualControlledSelfTransversality.family_controlled_homotopy,
    `Poincare4D.ActualCrossPreparationOpenControl.eventually_compact_open_constraint_parameters]
  for n in required do
    unless seen.contains n do throwError "Actual supplier missing from proof closure: {n}"
    liftIO <| IO.println s!"USES {n}"
  for (p,t) in #[
      (`Poincare4D.ActualControlledTripleExclusion.controlledTripleExclusionTarget_holds,
        `Poincare4D.ActualControlledTripleExclusion.controlledTripleExclusionTarget)] do
    let some ci := env.find? p | throwError "Missing producer {p}"
    unless ci.type == mkConst t do throwError "Frozen type changed: {p}"
    liftIO <| IO.println s!"SUPPLIED {p} {t}"
  liftIO <| IO.println s!"ALL {count} private {privateCount} generated {generated} CLOSURE {seen.size} STD3 {allowed}"
