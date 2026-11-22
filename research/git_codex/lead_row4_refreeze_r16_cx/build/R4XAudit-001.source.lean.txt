import R4XAssembly
import R4XInhabit
import Lean

/-! Exact interfaces and a throwing audit of the complete owned kernel dependency closure. -/

set_option autoImplicit false

namespace Poincare4D.Row4Revision2
open Thm51Rows34

example : Row4Design.theorem41Strong → subTowerTarget → graftTarget → graftPi1Target →
    Row4Design.theorem42Strong := theorem42Strong_of

example : Row4Design.theorem43Strong → subTowerTarget → graftTarget → addendumSevenTarget →
    Row4Design.theorem44Strong := theorem44Strong_of

example : Row4Design.a9Target → Row4Design.lemma31MovesTarget → Row4Design.geometricDualNegligibleTarget →
    Row4Design.towerNeighbourhoodTarget → subTowerTarget → graftTarget → graftPi1Target →
    Row4Design.restrictTowerTarget → Row4Design.embeddedShadowStrong → Row4Design.collarCorrectionTarget →
    Row4Design.collarChainStepTarget → Row4Design.triangularStageTarget → Row4Design.addendumFiveTarget →
    addendumSevenTarget → R2.theorem41Target ∧ R2.theorem42Target ∧ R2.theorem43Target ∧
      R2.theorem44Target ∧ R2.embeddedShadowTarget ∧ R2.cleanCollarTarget := row4_of_leaves

example : subTowerTarget := subTowerTarget_holds

example {Q : FiniteBranchingPlumbingTower.LevelTree} (h41 : Row4Design.theorem41Strong)
    (G : PlacementContractR3.GeometricTower Q 3) (pin : R2.BlockPin G)
    (hSmooth : actualPlacementSmooth h41 G pin) :
    (actualGraft h41 G pin hSmooth).whole.into =
      (B7Theorem42Actual.actualPlacement h41 G pin).I := rfl

example {Q : FiniteBranchingPlumbingTower.LevelTree} (h41 : Row4Design.theorem41Strong)
    (G : PlacementContractR3.GeometricTower Q 3) (pin : R2.BlockPin G)
    (hSmooth : actualPlacementSmooth h41 G pin) :
    (actualGraft h41 G pin hSmooth).upper.collars = actualChildCollar h41 G pin := rfl

end Poincare4D.Row4Revision2

open Lean Elab Command in
run_cmd do
  unless Lean.versionString == "4.35.0" do
    throwError "Unexpected Lean version {Lean.versionString}"
  let env := (← getEnv).setExporting false
  let mut roots : Array Name := #[]
  for moduleName in #[`R4XStatements, `R4XAssembly, `R4XInhabit] do
    let some idx := env.getModuleIdx? moduleName | throwError "Missing module {moduleName}"
    let some data := env.header.moduleData[idx.toNat]? | throwError "Missing module data {moduleName}"
    if data.constNames.isEmpty then
      throwError "Empty module {moduleName}"
    for name in data.constNames do
      unless (env.getModuleIdxFor? name).map ModuleIdx.toNat == some idx.toNat do
        throwError "Unexpected owned origin {name}"
      let some info := env.find? name | throwError "Missing owned constant {name}"
      if info.isAxiom || info.isUnsafe || info.isPartial ||
          (Lean.Compiler.getImplementedBy? env name).isSome then
        throwError "Unaccepted owned constant {name}"
      roots := roots.push name
    logInfo m!"OWNED_MODULE {moduleName} {data.constNames.size}"

  let allowed := #[`propext, `Classical.choice, `Quot.sound]
  let mut seen : Std.HashSet Name := {}
  let mut axioms : Std.HashSet Name := {}
  let mut pending := roots
  while !pending.isEmpty do
    let name := pending.back!
    pending := pending.pop
    unless seen.contains name do
      seen := seen.insert name
      let some info := env.find? name | throwError "Missing closure constant {name}"
      if info.isUnsafe || info.isPartial then
        throwError "Unsafe or partial closure constant {name}"
      if info.isAxiom then
        unless allowed.contains name do
          throwError "Nonstandard closure axiom {name}"
        axioms := axioms.insert name
      let values := match info with
        | .thmInfo v => #[v.value]
        | .defnInfo v => #[v.value]
        | .opaqueInfo v => #[v.value]
        | .recInfo v => v.rules.toArray.map RecursorRule.rhs
        | _ => #[]
      let structural := match info with
        | .inductInfo v => v.all ++ v.ctors
        | .ctorInfo v => [v.induct]
        | .recInfo v => v.all ++ v.rules.map RecursorRule.ctor
        | _ => []
      for dependency in structural do
        unless seen.contains dependency do
          pending := pending.push dependency
      for expression in values.push info.type do
        for dependency in expression.getUsedConstants do
          unless seen.contains dependency do
            pending := pending.push dependency
  logInfo m!"R4X_AUDIT_PASS owned={roots.size} constants={seen.size} axioms={axioms.toList}"
