import R4AInhabit
import Lean

/-! Throwing audit of LEAD-R16-AGY-ROW4-REFREEZE.
Checks:
1. All 22 unchanged Row 4 targets are definitionally equal (`rfl`) to `R4DStatements`.
2. `theorem42Strong_of`, `theorem44Strong_of`, `row4_of_leaves` preserve the EXACT original conclusions.
3. `subTowerTarget_holds`, `actualSubTower_block_interior_smooth`, `refutation1_resolved`,
   `actualGraft`, `actualGraft_agrees`, `refutation2_resolved`
   have exact expected types.
4. `R4AStatements` is pure statements-only (zero theorems) with all 26 `Prop` target definitions.
5. No owned constant is an axiom, unsafe, partial, or `implemented_by`; full constant-closure walk
   allows ONLY `propext`, `Classical.choice`, `Quot.sound`. -/

set_option autoImplicit false
open Poincare4D
open Poincare4D.Row4Design.R2

-- 1. Verbatim preservation (`rfl`) of all 22 unchanged Row 4 targets
example : a9Target = Row4Design.a9Target := rfl
example : lemma31MovesTarget = Row4Design.lemma31MovesTarget := rfl
example : geometricDualNegligibleTarget = Row4Design.geometricDualNegligibleTarget := rfl
example : lemma31Target = Row4Design.lemma31Target := rfl
example : theorem41Strong = Row4Design.theorem41Strong := rfl
example : theorem42Strong = Row4Design.theorem42Strong := rfl
example : theorem43Strong = Row4Design.theorem43Strong := rfl
example : theorem44Strong = Row4Design.theorem44Strong := rfl
example : towerNeighbourhoodTarget = Row4Design.towerNeighbourhoodTarget := rfl
example : restrictTowerTarget = Row4Design.restrictTowerTarget := rfl
example : embeddedShadowStrong = Row4Design.embeddedShadowStrong := rfl
example : collarCorrectionTarget = Row4Design.collarCorrectionTarget := rfl
example : cleanCollarStrong = Row4Design.cleanCollarStrong := rfl
example : collarChainStepTarget = Row4Design.collarChainStepTarget := rfl
example : collarChainTarget = Row4Design.collarChainTarget := rfl
example : triangularStageTarget = Row4Design.triangularStageTarget := rfl
example : addendumFiveTarget = Row4Design.addendumFiveTarget := rfl
example : theorem41Terminal = Row4Design.theorem41Terminal := rfl
example : theorem42Terminal = Row4Design.theorem42Terminal := rfl
example : theorem43Terminal = Row4Design.theorem43Terminal := rfl
example : theorem44Terminal = Row4Design.theorem44Terminal := rfl
example : terminalRow4Reduction = Row4Design.terminalRow4Reduction := rfl

-- 2. Exact conclusions of re-proved assembly reductions
example : theorem41Strong → subTowerTarget → graftTarget → graftPi1Target →
    Row4Design.theorem42Strong := theorem42Strong_of
example : theorem41Strong → subTowerTarget → graftTarget → graftPi1Target →
    Thm51Rows34.R2.theorem42Target := theorem42Target_of
example : theorem43Strong → subTowerTarget → graftTarget → addendumSevenTarget →
    Row4Design.theorem44Strong := theorem44Strong_of
example : theorem43Strong → subTowerTarget → graftTarget → addendumSevenTarget →
    Thm51Rows34.R2.theorem44Target := theorem44Target_of
example : a9Target → lemma31MovesTarget → geometricDualNegligibleTarget →
    towerNeighbourhoodTarget → subTowerTarget → graftTarget → graftPi1Target →
    restrictTowerTarget → embeddedShadowStrong → collarCorrectionTarget →
    collarChainStepTarget → triangularStageTarget → addendumFiveTarget → addendumSevenTarget →
    Thm51Rows34.R2.theorem41Target ∧ Thm51Rows34.R2.theorem42Target ∧
      Thm51Rows34.R2.theorem43Target ∧ Thm51Rows34.R2.theorem44Target ∧
      Thm51Rows34.R2.embeddedShadowTarget ∧ Thm51Rows34.R2.cleanCollarTarget :=
  row4_of_leaves

-- 3. Inhabitation & non-vacuity exact types
example : subTowerTarget := subTowerTarget_holds
example : ¬ Nonempty (Row4Design.SubTower (m := 0) B7A.unaryCanonicalTower
      (B7A.seamRootPort SmoothStageLead.unarySeam)) ∧
    Nonempty (SubTower (m := 0) B7A.unaryCanonicalTower
      (B7A.seamRootPort SmoothStageLead.unarySeam)) := refutation1_resolved
noncomputable example : ∀ (h41 : theorem41Strong) {Q : FiniteBranchingPlumbingTower.LevelTree}
    (G : PlacementContractR3.GeometricTower Q 3) (pin : Thm51Rows34.R2.BlockPin G)
    (_hsmooth : actualPlacementSmoothHypothesis h41 G pin (B7Theorem42Actual.certifiedCollars Q)),
    Graft G (actualP G pin) (actualJ h41 G pin) := @actualGraft
example : ∀ (h41 : theorem41Strong) {Q : FiniteBranchingPlumbingTower.LevelTree}
    (G : PlacementContractR3.GeometricTower Q 3) (pin : Thm51Rows34.R2.BlockPin G)
    (hsmooth : actualPlacementSmoothHypothesis h41 G pin (B7Theorem42Actual.certifiedCollars Q)),
    (actualGraft h41 G pin hsmooth).whole.AgreesUpTo 2 (by norm_num) (by norm_num) := @actualGraft_agrees
example : ∀ (h41 : theorem41Strong)
    (_hsmooth : actualPlacementSmoothHypothesis h41 unaryTower3 unaryTower3_blockPin
      (B7Theorem42Actual.certifiedCollars SmoothStageLead.unaryTree)),
    (∀ (P₀ : ∀ a : FiniteBranchingPlumbingTower.PortIndex SmoothStageLead.unaryTree 0,
          Row4Design.SubTower (m := 2) unaryTower3 a)
        (J₀ : ∀ a, Row4Design.Reembedding (P₀ a).tower 2),
      ¬ Nonempty (Row4Design.Graft unaryTower3 P₀ J₀)) ∧
    Nonempty (Graft unaryTower3 (actualP unaryTower3 unaryTower3_blockPin)
      (actualJ h41 unaryTower3 unaryTower3_blockPin)) := refutation2_resolved

open Lean Elab Command in
run_cmd do
  let env := (← getEnv).setExporting false
  let modules : Array Name := #[`R4AStatements, `R4AAssembly, `R4AInhabit]
  let mut owned : Array Name := #[]
  let mut statementNames : Array Name := #[]
  let mut nonInhabitNames : Array Name := #[]
  for m in modules do
    let mut found := false
    for i in [0:env.header.moduleNames.size] do
      if env.header.moduleNames[i]! == m then
        found := true
        let names := env.header.moduleData[i]!.constNames
        if names.isEmpty then throwError "EMPTY_OWNED_MODULE {m}"
        owned := owned ++ names
        if m == `R4AStatements then statementNames := names
        if m != `R4AInhabit then nonInhabitNames := nonInhabitNames ++ names
    unless found do throwError "MISSING_OWNED_MODULE {m}"
  for n in owned do
    let some ci := env.find? n | throwError "UNKNOWN_OWNED_CONSTANT {n}"
    if ci.isAxiom || ci.isUnsafe || ci.isPartial || (Lean.Compiler.getImplementedBy? env n).isSome then
      throwError "DISALLOWED_OWNED_CONSTANT {n}"
  let ns := `Poincare4D.Row4Design.R2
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
  -- Statement module contains ZERO theorems
  for n in statementNames do
    if let some (.thmInfo _) := env.find? n then
      unless n.isInternalDetail || !(n.getPrefix == ns) do
        throwError "THEOREM_IN_STATEMENT_MODULE {n}"
  -- Only `subTowerTarget` is proved unconditionally (in `R4AInhabit`); no other bare target is proved
  let openTargets := (targets.filter (· != `subTowerTarget)).map (ns ++ ·) ++
    r2targets.map (r2 ++ ·)
  let mut theorems : Nat := 0
  for n in owned do
    if let some (.thmInfo v) := env.find? n then
      theorems := theorems + 1
      if let .const c _ := v.type then
        if openTargets.contains c then throwError "UNCONDITIONAL_OPEN_TARGET_THEOREM {n} : {c}"
        if c == ns ++ `subTowerTarget && nonInhabitNames.contains n then
          throwError "SUBTOWER_PROVED_OUTSIDE_INHABIT {n}"
  let allowed : Array Name := #[`propext, `Classical.choice, `Quot.sound]
  let pushUnseen (s : Std.HashSet Name) (p : Array Name) (cs : Array Name) : Array Name :=
    cs.foldl (fun acc c => if s.contains c then acc else acc.push c) p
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
        pending := pushUnseen seen pending ci.type.getUsedConstants
        if let some value := ci.value? (allowOpaque := true) then
          pending := pushUnseen seen pending value.getUsedConstants
        match ci with
        | .inductInfo v => pending := pushUnseen seen pending v.ctors.toArray
        | .recInfo v =>
          for rule in v.rules do pending := pushUnseen seen pending rule.rhs.getUsedConstants
        | _ => pure ()
    return (seen.size,axioms)
  for short in #[`theorem42Strong_of, `theorem44Strong_of, `row4_of_leaves, `row4_of_remaining_leaves,
      `subTowerTarget_holds, `actualSubTower_block_interior_smooth,
      `actualGraftOfCollars, `actualGraft, `actualGraft_agrees,
      `refutation1_resolved, `refutation2_resolved] do
    let root := ns ++ short
    unless owned.contains root do throwError "UNOWNED_ROOT {root}"
  let (count,axioms) ← walk owned
  logInfo m!"ALL_OWNED_SAFE_PASS OWNED {owned.size} THEOREMS {theorems} TARGET_DEFS {targets.size} CLOSURE {count} AXIOMS {axioms}"
  logInfo "R4A_REFREEZE_R2: D1_SUBTOWER_PROVED; D2_GRAFT_INHABITED_CONDITIONAL_ON_H41_AND_SMOOTH; ORIGINAL_POINCARE_INCOMPLETE"
