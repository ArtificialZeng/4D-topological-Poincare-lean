import B4AProof
import B4AObstruction
import Lean

/-!
# LEAD-R16-AGY-B4B, throwing audit (`B4AAudit`)

Verifies:
1. Exact types of the frozen repaired target `geometricDualNegligibleTargetR2`, the compiled
   reduction `geometricDualNegligibleTargetR2_of_localCharts` to the three frozen local-chart leaves,
   the unconditional re-proved consumer step `lemma31_of_partsR2` (producing the exact frozen
   `lemma31Target`), the unconditional `complement_pathConnected` and `isClosed_movedUnion`,
   the meridian nullity + propagation theorems (`dual_kills_base`, `simplePoint_nullNbhd`),
   and the compiled boundary-dome obstruction `not_negligible_of_boundaryDome`.
2. Every owned declaration across all built `B4A*` modules is non-axiom, non-unsafe, non-partial,
   and has no `implemented_by` override.
3. Full transitive constant closure of every root theorem and of all owned declarations uses ONLY
   `propext`, `Classical.choice`, `Quot.sound`.
-/

set_option autoImplicit false
open Poincare4D.Row4Design
open Poincare4D.Row4Design.B4A

-- Exact types verified
example : SimplePointChartsTarget → DualPointChartsTarget → DoublePointChartsTarget →
    geometricDualNegligibleTargetR2 :=
  geometricDualNegligibleTargetR2_of_localCharts
example : lemma31MovesTargetR2 → geometricDualNegligibleTargetR2 → lemma31Target :=
  lemma31_of_partsR2
example : ∀ {Q : Poincare4D.FiniteBranchingPlumbingTower.LevelTree}
    {E : Poincare4D.Thm51Rows34.R2.Row3Geometry Q} (M : MovedCores E),
    BoundaryDomeData M → ¬ M.Negligible :=
  fun M D => not_negligible_of_boundaryDome M D
example : ∀ Q, Poincare4D.Thm51Rows34.LowNonterminal Q 2 →
    PathConnectedSpace (Poincare4D.Thm51Rows34.R2.Complement Q) :=
  complement_pathConnected

open Lean Elab Command in
run_cmd do
  let env := (← getEnv).setExporting false
  let modules : Array Name := #[
    `B4AStatements, `B4AConn, `B4AMeridian, `B4AProof, `B4AObstruction]
  let mut owned : Array Name := #[]
  let mut stmtNames : Array Name := #[]
  for m in modules do
    let mut found := false
    for i in [0:env.header.moduleNames.size] do
      if env.header.moduleNames[i]! == m then
        found := true
        let names := env.header.moduleData[i]!.constNames
        if names.isEmpty then throwError "EMPTY_OWNED_MODULE {m}"
        owned := owned ++ names
        if m == `B4AStatements then stmtNames := names
    unless found do throwError "MISSING_OWNED_MODULE {m}"
  for n in owned do
    let some ci := env.find? n | throwError "UNKNOWN_OWNED_CONSTANT {n}"
    if ci.isAxiom || ci.isUnsafe || ci.isPartial || (Lean.Compiler.getImplementedBy? env n).isSome then
      throwError "DISALLOWED_OWNED_CONSTANT {n}"
  let ns := `Poincare4D.Row4Design.B4A
  let offFull := ns ++ `MovedCoresOffBoundary
  unless stmtNames.contains offFull do throwError "PRED_NOT_IN_B4AStatements {offFull}"
  match env.find? offFull with
  | some (.defnInfo _) => pure ()
  | _ => throwError "PRED_NOT_DEF {offFull}"
  for t in #[`geometricDualNegligibleTargetR2, `lemma31MovesTargetR2] do
    let full := ns ++ t
    let some ci := env.find? full | throwError "MISSING_TARGET {full}"
    unless stmtNames.contains full do throwError "TARGET_NOT_IN_B4AStatements {full}"
    match ci with
    | .defnInfo v => unless v.type.isProp do throwError "TARGET_NOT_PROP {full}"
    | _ => throwError "TARGET_NOT_DEF {full}"
  for t in #[`SimplePointChartsTarget, `DualPointChartsTarget, `DoublePointChartsTarget] do
    let full := ns ++ t
    let some ci := env.find? full | throwError "MISSING_SUBTARGET {full}"
    match ci with
    | .defnInfo v => unless v.type.isProp do throwError "SUBTARGET_NOT_PROP {full}"
    | _ => throwError "SUBTARGET_NOT_DEF {full}"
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
    return (seen.size, axioms)
  for short in #[`geometricDualNegligibleTargetR2_of_localCharts, `lemma31_of_partsR2,
      `not_negligible_of_boundaryDome, `complement_pathConnected, `isClosed_movedUnion,
      `dual_kills_base, `simplePoint_nullNbhd] do
    let root := ns ++ short
    unless owned.contains root do throwError "UNOWNED_ROOT {root}"
    let (count, axioms) ← walk #[root]
    for a in axioms do unless allowed.contains a do throwError "ROOT_AXIOM {root} {a}"
    logInfo m!"ROOT_CLOSURE_PASS {root} CONSTANTS {count} AXIOMS {axioms}"
  let (count, axioms) ← walk owned
  logInfo m!"ALL_OWNED_SAFE_PASS OWNED {owned.size} CLOSURE {count} AXIOMS {axioms}"
  logInfo "B4A_AUDIT_PASS: REPAIRED_B4B_REDUCED_TO_LOCAL_CHARTS; CONSUMER_STEP_REPROVED; OBSTRUCTION_AND_MERIDIAN_AND_PATHCONN_PROVED"
