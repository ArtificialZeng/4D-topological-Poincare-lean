import B4XNative

open Lean Elab Command
open Poincare4D Poincare4D.Row4Design Poincare4D.Row4Design.B4X
open Poincare4D.FiniteBranchingPlumbingTower (LevelTree)
open Poincare4D.Thm51Rows34 Poincare4D.Thm51Rows34.R2 Poincare4D.PlacementContractR3

example : geometricDualNegligibleTarget =
    (∀ Q : LevelTree, LowNonterminal Q 2 →
      ∀ (E : Row3Geometry Q) (M : MovedCores E), M.Negligible) := rfl

example : geometricDualNegligibleTarget := geometricDualNegligibleTarget_holds

example : ∀ Q : LevelTree, LowNonterminal Q 2 → IsEmpty (Row3Geometry Q) :=
  row3Geometry_isEmpty_of_lowNonterminal

example (Q : LevelTree) (hQ : LowNonterminal Q 2)
    (G : GeometricTower Q 2) (pin : BlockPin G) : ¬ a9Target := by
  intro ha
  obtain ⟨_,E,_⟩ := ha Q G pin
  exact (row3Geometry_isEmpty_of_lowNonterminal Q hQ).false E

run_cmd do
  let env ← getEnv
  let moduleNames := #[`B4XNative, `B4XRelative]
  let mut pending : Array Name := #[``geometricDualNegligibleTarget]
  for mod in moduleNames do
    let some idx := env.getModuleIdx? mod | throwError "Missing module {mod}"
    let some data := env.header.moduleData[idx.toNat]? | throwError "Missing module data {mod}"
    unless !data.constNames.isEmpty do throwError "Empty module {mod}"
    for name in data.constNames do
      unless (env.getModuleIdxFor? name).map ModuleIdx.toNat == some idx.toNat do
        throwError "Unexpected origin for {name}"
      let some info := env.find? name | throwError "Missing owned constant {name}"
      if info.isAxiom || info.isUnsafe || info.isPartial ||
          (Lean.Compiler.getImplementedBy? env name).isSome then
        throwError "Unaccepted owned constant {name}"
      pending := pending.push name
    logInfo m!"B4X module {mod}: {data.constNames.size} constants"
  let owned := pending.size - 1
  let allowed := #[`propext,`Classical.choice,`Quot.sound]
  for name in #[``geometricDualNegligibleTarget_holds,``row3Geometry_isEmpty_of_lowNonterminal] do
    let axioms ← collectAxioms name
    unless axioms.all allowed.contains do throwError "Unaccepted axioms in {name}: {axioms}"
    logInfo m!"B4X exact root {name}: {axioms}"
  let mut seen : Std.HashSet Name := {}
  let mut axioms : Std.HashSet Name := {}
  while !pending.isEmpty do
    let name := pending.back!
    pending := pending.pop
    unless seen.contains name do
      seen := seen.insert name
      let some info := env.find? name | throwError "Missing dependency {name}"
      if info.isUnsafe || info.isPartial then throwError "Unaccepted closure constant {name}"
      if info.isAxiom then
        unless allowed.contains name do throwError "Unaccepted closure axiom {name}"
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
        unless seen.contains dependency do pending := pending.push dependency
      for expression in values.push info.type do
        for dependency in expression.getUsedConstants do
          unless seen.contains dependency do pending := pending.push dependency
  logInfo m!"B4X exact types and closure passed: {owned} owned constants, {seen.size} closure constants, axioms {axioms.toArray}"
