import B7BExactGraftBoundary
import Lean

set_option autoImplicit false

open Lean Elab Command
open Set
open Poincare4D Poincare4D.Row4Design
open Poincare4D.FiniteBranchingPlumbingTower (LevelTree PortIndex)
open Poincare4D.PlacementContractR3 (GeometricTower physicalBoundary rootMark)
open Poincare4D.SmoothStageLead (StageBase SeamIndex SeamCollar)

run_cmd do
  unless Lean.versionString == "4.35.0" do
    throwError "Unexpected Lean version {Lean.versionString}"
  let env := (← getEnv).setExporting false
  let moduleName := `B7BExactGraftBoundary
  let some idx := env.getModuleIdx? moduleName | throwError "Missing module {moduleName}"
  let contracts : Array (Name × TSyntax `term) := #[
    (`Poincare4D.Row4Design.branch_root_boundary_subset, ← `(
      ∀ {Q : LevelTree} {m : ℕ} {G : GeometricTower Q (m + 1)}
        {P : ∀ a : PortIndex Q 0, SubTower G a}
        {J : ∀ a : PortIndex Q 0, Reembedding (P a).tower m}
        (W : Graft G P J) (a : PortIndex Q 0),
        ((P a).into '' range (rootMark (P a).tree m)) ∩ physicalBoundary Q (m + 1) ⊆
          range (rootMark Q (m + 1)))),
    (`Poincare4D.Row4Design.seam_rim_witness, ← `(
      ∀ {Q : LevelTree} {m : ℕ} {G : GeometricTower Q (m + 1)}
        (P : ∀ a : PortIndex Q 0, SubTower G a)
        {B : StageBase Q (m + 1)} {s : SeamIndex Q (m + 1)} (C : SeamCollar B s)
        (hs : s.d = 0),
        let a := rootPortOf Q s.d s.w
        C.Γ (0, (s.delta : ℂ)) ∈
          (((P a).into '' range (rootMark (P a).tree m)) ∩ physicalBoundary Q (m + 1)) \
            range (rootMark Q (m + 1)))),
    (`Poincare4D.Row4Design.not_nonempty_graft_of_root_seam, ← `(
      ∀ {Q : LevelTree} {m : ℕ} {G : GeometricTower Q (m + 1)}
        (P : ∀ a : PortIndex Q 0, SubTower G a)
        (J : ∀ a : PortIndex Q 0, Reembedding (P a).tower m)
        {B : StageBase Q (m + 1)} {s : SeamIndex Q (m + 1)} (C : SeamCollar B s)
        (hs : s.d = 0),
        ¬ Nonempty (Graft G P J)))]
  let binderInfos := fun (type : Expr) => Id.run do
    let mut type := type
    let mut infos : Array BinderInfo := #[]
    while let .forallE _ _ body info := type.consumeMData do
      infos := infos.push info
      type := body
    return infos
  for (name, syntaxType) in contracts do
    unless (env.getModuleIdxFor? name).map ModuleIdx.toNat == some idx.toNat do
      throwError "Unexpected declaration origin {name}"
    let some (.thmInfo info) := env.find? name | throwError "Missing theorem {name}"
    let expected ← liftTermElabM do
      let type ← Term.elabType syntaxType
      Term.synthesizeSyntheticMVarsNoPostponing
      instantiateMVars type
    unless info.levelParams.isEmpty && !expected.hasMVar &&
        binderInfos info.type == binderInfos expected &&
        (← liftTermElabM <| Meta.isDefEq info.type expected) do
      throwError "Exact type mismatch for {name}:\nactual: {info.type}\nexpected: {expected}"
    logInfo m!"EXACT_TYPE_PASS {name}"

  let some data := env.header.moduleData[idx.toNat]? | throwError "Missing module data {moduleName}"
  let roots := data.constNames
  unless roots.size ≥ contracts.size do
    throwError "Missing owned declarations"
  let allowed := #[`propext, `Classical.choice, `Quot.sound]
  for name in roots do
    unless (env.getModuleIdxFor? name).map ModuleIdx.toNat == some idx.toNat do
      throwError "Unexpected owned origin {name}"
    let some info := env.find? name | throwError "Missing owned constant {name}"
    if info.isAxiom || info.isUnsafe || info.isPartial ||
        (Lean.Compiler.getImplementedBy? env name).isSome then
      throwError "Unaccepted owned constant {name}"
    let axioms ← collectAxioms name
    unless axioms.all allowed.contains do
      throwError "Nonstandard transitive axioms for {name}: {axioms}"
    logInfo m!"OWNED_PASS {name} private={isPrivateName name} axioms={axioms}"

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
  unless allowed.all axioms.contains do
    throwError "Unexpected closure axiom set {axioms.toList}"
  logInfo m!"CLOSURE_PASS owned={roots.size} constants={seen.size} axioms={axioms.toList}"
