import R4DSanity
import Lean

/-! Throwing audit of LEAD-CL-ROW4-DESIGN.  Walks the constant closure (types, bodies, constructors, recursor
rules) of every owned declaration; throws on an unknown constant, an unsafe/partial constant, an
`implemented_by` override of an owned constant, or an axiom other than `propext`, `Classical.choice`,
`Quot.sound`.  Checks that every frozen target is a Prop-valued DEFINITION, that the statement module contains
no theorem other than the listed helper, and that no owned theorem has a bare target as its type. -/

set_option autoImplicit false
open Poincare4D.Row4Design

-- the reductions have exactly the conditional types reported
example : a9Target → lemma31Target → towerNeighbourhoodTarget → Poincare4D.Thm51Rows34.R2.theorem41Target :=
  theorem41Target_of
example : theorem41Strong → subTowerTarget → graftTarget → graftPi1Target →
    Poincare4D.Thm51Rows34.R2.theorem42Target := theorem42Target_of
example : restrictTowerTarget → collarChainTarget → triangularStageTarget → addendumFiveTarget →
    Poincare4D.Thm51Rows34.R2.theorem43Target := theorem43Target_of
example : theorem43Strong → subTowerTarget → graftTarget → addendumSevenTarget →
    Poincare4D.Thm51Rows34.R2.theorem44Target := theorem44Target_of
example : Poincare4D.Thm51Rows34.R2.embeddedShadowTarget → collarCorrectionTarget →
    Poincare4D.Thm51Rows34.R2.cleanCollarTarget := cleanCollarTarget_of

open Lean Elab Command in
run_cmd do
  let env := (← getEnv).setExporting false
  let modules : Array Name := #[`R4DStatements, `R4DAssembly, `R4DSanity]
  let mut owned : Array Name := #[]
  let mut statementNames : Array Name := #[]
  for m in modules do
    let mut found := false
    for i in [0:env.header.moduleNames.size] do
      if env.header.moduleNames[i]! == m then
        found := true
        let names := env.header.moduleData[i]!.constNames
        if names.isEmpty then throwError "EMPTY_OWNED_MODULE {m}"
        owned := owned ++ names
        if m == `R4DStatements then statementNames := names
    unless found do throwError "MISSING_OWNED_MODULE {m}"
  for n in owned do
    let some ci := env.find? n | throwError "UNKNOWN_OWNED_CONSTANT {n}"
    if ci.isAxiom || ci.isUnsafe || ci.isPartial || (Lean.Compiler.getImplementedBy? env n).isSome then
      throwError "DISALLOWED_OWNED_CONSTANT {n}"
  -- frozen targets: Prop-valued definitions
  let ns := `Poincare4D.Row4Design
  let targets : Array Name := #[`a9Target, `lemma31MovesTarget, `geometricDualNegligibleTarget,
    `lemma31Target, `theorem41Strong, `theorem42Strong, `theorem43Strong, `theorem44Strong,
    `towerNeighbourhoodTarget, `subTowerTarget, `graftTarget, `graftPi1Target, `restrictTowerTarget,
    `embeddedShadowStrong, `collarCorrectionTarget, `cleanCollarStrong, `collarChainStepTarget,
    `collarChainTarget, `triangularStageTarget, `addendumFiveTarget, `addendumSevenTarget,
    `theorem41Terminal, `theorem42Terminal, `theorem43Terminal, `theorem44Terminal,
    `terminalRow4Reduction]
  let r2 := `Poincare4D.Thm51Rows34.R2
  let r2targets : Array Name := #[`theorem41Target, `theorem42Target, `theorem43Target, `theorem44Target,
    `embeddedShadowTarget, `cleanCollarTarget]
  for t in targets do
    let some ci := env.find? (ns ++ t) | throwError "MISSING_TARGET {t}"
    unless statementNames.contains (ns ++ t) do throwError "TARGET_NOT_IN_STATEMENT_MODULE {t}"
    match ci with
    | .defnInfo v => unless v.type.isProp do throwError "TARGET_NOT_PROP {t}"
    | _ => throwError "TARGET_NOT_DEFINITION {t}"
  -- the statement module proves nothing except the listed helper
  for n in statementNames do
    if let some (.thmInfo _) := env.find? n then
      unless n == ns ++ `MovedCores.spine_sub || n.isInternalDetail || !(n.getPrefix == ns) do
        throwError "THEOREM_IN_STATEMENT_MODULE {n}"
  -- no owned theorem has a bare target as its type
  let allTargets := targets.map (ns ++ ·) ++ r2targets.map (r2 ++ ·)
  let mut theorems := 0
  for n in owned do
    if let some (.thmInfo v) := env.find? n then
      theorems := theorems + 1
      if let .const c _ := v.type then
        if allTargets.contains c then throwError "UNCONDITIONAL_TARGET_THEOREM {n}"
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
  for short in #[`theorem41Strong_of, `theorem41Target_of, `theorem42Target_of, `theorem43Target_of,
      `theorem44Target_of, `cleanCollarTarget_of, `collarChainTarget_of, `row4_of_leaves,
      `pairing_of_whitneyPaired, `Row3WhitneyDual.toOutput, `compInternal, `negligible_of_three,
      `pinned_spines] do
    let root := ns ++ short
    unless owned.contains root do throwError "UNOWNED_ROOT {root}"
    let (count,axioms) ← walk #[root]
    for a in axioms do unless allowed.contains a do throwError "ROOT_AXIOM {root} {a}"
    logInfo m!"ROOT_CLOSURE_PASS {root} CONSTANTS {count} AXIOMS {axioms}"
  let (count,axioms) ← walk owned
  logInfo m!"ALL_OWNED_SAFE_PASS OWNED {owned.size} THEOREMS {theorems} TARGET_DEFS {targets.size} CLOSURE {count} AXIOMS {axioms}"
  logInfo "ROW4_DESIGN: REDUCTIONS_CONDITIONAL; NO_R2_TARGET_PROVED; ORIGINAL_POINCARE_INCOMPLETE"
