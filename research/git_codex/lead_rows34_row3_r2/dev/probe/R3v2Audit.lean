import R3v2GeometryCharts
import Lean

set_option autoImplicit false
open Poincare4D.Thm51Rows34.R2

example : secondMeridianNullTarget := r2_secondMeridianNullTarget_holds
example : lowSpinePi1Target := r2_lowSpinePi1Target_holds
example : torusOffTarget := r2_torusOffTarget_holds
example : row3OutputTarget := r2_row3OutputTarget_holds

open Lean Elab Command in
run_cmd do
  let env := (← getEnv).setExporting false
  let modules : Array Name := #[`R3v2Transfer, `R3v2GeometryTopology, `R3v2GeometryCharts]
  let mut owned : Array Name := #[]
  for m in modules do
    let mut found := false
    for i in [0:env.header.moduleNames.size] do
      if env.header.moduleNames[i]! == m then
        found := true
        let names := env.header.moduleData[i]!.constNames
        if names.isEmpty then throwError "EMPTY_OWNED_MODULE {m}"
        owned := owned ++ names
    unless found do throwError "MISSING_OWNED_MODULE {m}"
  let mut localOwned : Array Name := #[]
  for (n,_) in env.constants.toList do
    if (env.getModuleIdxFor? n).isNone then
      localOwned := localOwned.push n
  owned := owned ++ localOwned
  logInfo m!"CURRENT_AUDIT_OWNED {localOwned.size}"
  for n in owned do
    let some ci := env.find? n | throwError "UNKNOWN_OWNED_CONSTANT {n}"
    if ci.isAxiom || ci.isUnsafe || ci.isPartial || (Lean.Compiler.getImplementedBy? env n).isSome then
      throwError "DISALLOWED_OWNED_CONSTANT {n}"
  let allowed : Array Name := #[`propext, `Classical.choice, `Quot.sound]
  let walk (roots : Array Name) : CommandElabM (Nat × Array Name) := do
    let mut pending := roots
    let mut seen : Std.HashSet Name := {}
    let mut axioms : Array Name := #[]
    while !pending.isEmpty do
      let n := pending.back!
      pending := pending.pop
      unless seen.contains n do
        seen := seen.insert n
        let some ci := env.find? n | throwError "UNKNOWN_CONSTANT_IN_CLOSURE {n}"
        if ci.isUnsafe || ci.isPartial then
          throwError "UNSAFE_PARTIAL_IN_CLOSURE {n}"
        if ci.isAxiom then
          unless allowed.contains n do throwError "NONSTANDARD_AXIOM {n}"
          axioms := axioms.push n
        pending := pending ++ ci.type.getUsedConstants
        if let some value := ci.value? (allowOpaque := true) then
          pending := pending ++ value.getUsedConstants
        match ci with
        | .inductInfo v => pending := pending ++ v.ctors.toArray
        | .recInfo v =>
          for rule in v.rules do pending := pending ++ rule.rhs.getUsedConstants
        | _ => pure ()
    return (seen.size,axioms)
  let ns := `Poincare4D.Thm51Rows34.R2
  for short in #[`r2_secondMeridianNullTarget_holds, `r2_lowSpinePi1Target_holds,
      `r2_torusOffTarget_holds, `r2_row3OutputTarget_holds] do
    let root := ns ++ short
    unless owned.contains root do throwError "UNOWNED_ROOT {root}"
    let (count,axioms) ← walk #[root]
    unless axioms.size == 3 do throwError "ROOT_STD3_MISMATCH {root}: {axioms}"
    logInfo m!"ROOT_CLOSURE_PASS {root} CONSTANTS {count} AXIOMS {axioms}"
  let (count,axioms) ← walk owned
  unless axioms.size == 3 do throwError "OWNED_STD3_MISMATCH {axioms}"
  logInfo m!"ALL_OWNED_SAFE_STD3_PASS OWNED {owned.size} CLOSURE {count} AXIOMS {axioms}"
  logInfo "FOUR_R2_EXACT_TYPES_PASS; GEOMETRY_TOPOLOGY_AND_ROOT_CHARTS_ONLY; TRANSVERSE_TARGET_OPEN; ORIGINAL_POINCARE_INCOMPLETE"
