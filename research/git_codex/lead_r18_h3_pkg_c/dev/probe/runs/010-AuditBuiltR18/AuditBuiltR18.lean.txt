import H3YModelNegHelper
import H3YModelLift
import Lean

/-! # AuditBuiltR18 — Constant & axiom hygiene audit of the 7 officially built R18 modules
HONESTY LABEL: MODEL helpers in `ModelFour` only; NOT the anchored H2/H3 object; T1–T3 NOT BUILT. -/

open Lean Elab Command in
set_option maxHeartbeats 0 in
run_cmd do
  let env := (← getEnv).setExporting false
  let allowed : Array Name := #[`propext, `Classical.choice, `Quot.sound]
  let builtR18 : Array Name := #[
    `H3YModelNegHelper, `H3YModelNegHalf, `H3YModelNegDomains,
    `H3YModelNegLift, `H3YModelNegligible, `H3YModelNegChain, `H3YModelLift]
  let mut owned : Array Name := #[]
  for mod in builtR18 do
    let some idx := env.header.moduleNames.idxOf? mod | throwError "Missing built R18 module {mod}"
    owned := owned ++ env.header.moduleData[idx]!.constNames
  for n in owned do
    let some ci := env.find? n | throwError "Missing owned constant {n}"
    if ci.isAxiom || ci.isUnsafe || ci.isPartial || (Lean.Compiler.getImplementedBy? env n).isSome then
      throwError "Prohibited declaration flag on {n}"
    if (n.toString.splitOn "_unsafe_rec").length > 1 then
      throwError "Generated recursion companion {n}"

  let used (ci : ConstantInfo) : Array Name :=
    ci.type.getUsedConstants ++ ((ci.value? true).map fun e => e.getUsedConstants).getD #[]
  let mut pending := owned
  let mut seen : Std.HashSet Name := {}
  let mut axiomsFound : Array Name := #[]
  while !pending.isEmpty do
    let n := pending.back!
    pending := pending.pop
    unless seen.contains n do
      seen := seen.insert n
      let some ci := env.find? n | throwError "Unknown kernel dependency {n}"
      if ci.isUnsafe || ci.isPartial then
        throwError "Unsafe or partial kernel dependency {n}"
      if ci.isAxiom then
        unless allowed.contains n do
          throwError "Non-standard axiom {n}"
        unless axiomsFound.contains n do
          axiomsFound := axiomsFound.push n
      for d in used ci do
        unless seen.contains d do pending := pending.push d
  logInfo m!"AuditBuiltR18 passed: built_modules={builtR18.size}, owned_consts={owned.size}, closure={seen.size}, axioms={axiomsFound}"

#print axioms Poincare4D.H3Y.Model.Wtop_simplyConnected
#print axioms Poincare4D.H3Y.Model.halfHmap_one
#print axioms Poincare4D.H3Y.Model.cHalfHmapP_one
#print axioms Poincare4D.H3Y.Model.lvlGen_pathConnected
