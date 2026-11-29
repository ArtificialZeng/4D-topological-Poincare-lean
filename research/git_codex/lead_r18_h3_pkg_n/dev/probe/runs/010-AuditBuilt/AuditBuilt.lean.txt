import H3YModelNegligible
import Lean

/-! # AuditBuilt — Constant-walk & axiom audit of built MODEL modules in this scope.
Checks all owned declarations across `H3YModelNegHelper`, `H3YModelNegDomains`, `H3YModelNegligible`:
1. Zero `axiom`, `unsafe`, `partial`, `implemented_by`, or `_unsafe_rec` constants;
2. Transitive kernel dependency closure of built theorems ⊆ `{propext, Classical.choice, Quot.sound}`. -/

open Lean Elab Command

set_option maxHeartbeats 0 in
run_cmd do
  let env := (← getEnv).setExporting false
  let allowed : Array Name := #[`propext, `Classical.choice, `Quot.sound]
  let modules : Array Name := #[`H3YModelNegHelper, `H3YModelNegDomains, `H3YModelNegligible]
  let mut owned : Array Name := #[]
  for mod in modules do
    let some idx := env.header.moduleNames.idxOf? mod | throwError "Missing module {mod}"
    owned := owned ++ env.header.moduleData[idx]!.constNames
  for n in owned do
    let some ci := env.find? n | throwError "Missing owned constant {n}"
    if ci.isAxiom || ci.isUnsafe || ci.isPartial || (Lean.Compiler.getImplementedBy? env n).isSome then
      throwError "Prohibited declaration flag on {n}"
    if (n.toString.splitOn "_unsafe_rec").length > 1 then
      throwError "Generated recursion companion {n}"
  let used (ci : ConstantInfo) : Array Name :=
    ci.type.getUsedConstants ++ ((ci.value? true).map fun e => e.getUsedConstants).getD #[]
  let roots : Array Name := #[
    `Poincare4D.H3Y.Model.Mtop_simplyConnected,
    `Poincare4D.H3Y.Model.Wtop_simplyConnected,
    `Poincare4D.H3Y.Model.simplyConnected_liftOpen,
    `Poincare4D.H3Y.Model.addLift_step,
    `Poincare4D.H3Y.Model.contractible_halfAnnulus,
    `Poincare4D.H3Y.Model.contractible_complexHalfAnnulus,
    `Poincare4D.H3Y.Model.modelFour_simplyConnected,
    `Poincare4D.H3Y.Model.join_Wtop_x2]
  for n in roots do
    unless owned.contains n do throwError "Missing owned root {n}"
  let mut pending := roots
  let mut seen : Std.HashSet Name := {}
  while !pending.isEmpty do
    let n := pending.back!
    pending := pending.pop
    unless seen.contains n do
      seen := seen.insert n
      let some ci := env.find? n | throwError "Unknown kernel dependency {n}"
      if ci.isUnsafe || ci.isPartial || (ci.isAxiom && !allowed.contains n) then
        throwError "Prohibited kernel dependency {n}"
      for d in used ci do
        unless seen.contains d do pending := pending.push d
  logInfo m!"H3Y built MODEL audit passed: owned={owned.size}, closure={seen.size}"

#print axioms Poincare4D.H3Y.Model.Mtop_simplyConnected
#print axioms Poincare4D.H3Y.Model.Wtop_simplyConnected
#print axioms Poincare4D.H3Y.Model.simplyConnected_liftOpen
#print axioms Poincare4D.H3Y.Model.addLift_step
#print axioms Poincare4D.H3Y.Model.contractible_halfAnnulus
#print axioms Poincare4D.H3Y.Model.contractible_complexHalfAnnulus
#print axioms Poincare4D.H3Y.Model.modelFour_simplyConnected
#print axioms Poincare4D.H3Y.Model.join_Wtop_x2
