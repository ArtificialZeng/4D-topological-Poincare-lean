import B7TopologicalSubTower
import Lean

set_option autoImplicit false

open Lean Elab Command
open Set Topology
open scoped ContinuousMap
open Poincare4D Poincare4D.Row4Design
open FiniteBranchingPlumbingTower (LevelTree PortIndex childCount)
open PlacementContractR3
open Thm51Rows34 (castTorus)
open Thm51Rows34.R2 (BlockPin)

section LiteralConsumer

variable (Q : LevelTree) (m : ℕ) (G : GeometricTower Q (m+1)) (pin : BlockPin G)
    (a : PortIndex Q 0)

example : (B7A.topologicalSubTower Q m G pin a).tree = B7A.tree Q a := rfl
example : (B7A.topologicalSubTower Q m G pin a).into = B7A.into Q a m := rfl
example : (B7A.topologicalSubTower Q m G pin a).tower =
    B7A.tower G a (Classical.choice
      (ParentCollarLead.smoothStageTarget_holds_nov18 (B7A.tree Q a) m)) := rfl
example : (B7A.topologicalSubTower Q m G pin a).pin =
    B7A.tower_pin G a (Classical.choice
      (ParentCollarLead.smoothStageTarget_holds_nov18 (B7A.tree Q a) m)) := rfl
example : range (B7A.topologicalSubTower Q m G pin a).into = branchSet Q m a :=
  (B7A.topologicalSubTower Q m G pin a).range_eq

example (h41 : theorem41Strong) (G₀ : GeometricTower Q 3) (pin₀ : BlockPin G₀) :
    let P : ∀ b : PortIndex Q 0, TopologicalSubTower (m := 2) G₀ b :=
      fun b => B7A.topologicalSubTower Q 2 G₀ pin₀ b
    ∃ J : ∀ b, Reembedding (P b).tower 2,
      (∀ b, (J b).AgreesUpTo 1 (by decide) (by decide)) ∧
      (∀ b, (J b).into.Negligible (P b).tower.spines) := by
  let C := theorem42ChildReembeddings h41 G₀ pin₀
  exact ⟨C.J, C.agrees, C.negligible⟩

example (h41 : theorem41Strong) (G₀ : GeometricTower Q 3) (pin₀ : BlockPin G₀) :
    let P := theorem42Branches G₀ pin₀
    (theorem42ChildReembeddings h41 G₀ pin₀).J a =
      (h41 (P a).tree (P a).tower (P a).pin).choose := rfl

example (h41 : theorem41Strong) (G₀ : GeometricTower Q 3) (pin₀ : BlockPin G₀)
    (i : ℕ) (hi : i ≤ 1) :
    let P := theorem42Branches G₀ pin₀
    let J := (theorem42ChildReembeddings h41 G₀ pin₀).J
    ((P a).into ∘ (J a).into.into) '' lowerSpine (J a).tower.spines ⟨i, by omega⟩ =
      branchSet Q 2 a ∩ lowerSpine G₀.spines ⟨i+1, by omega⟩ :=
  (theorem42Branches G₀ pin₀ a).reembeddingInto_spine_eq
    ((theorem42ChildReembeddings h41 G₀ pin₀).J a) (by decide) (by decide)
    ((theorem42ChildReembeddings h41 G₀ pin₀).agrees a) i hi

end LiteralConsumer

run_cmd do
  unless Lean.versionString == "4.35.0" do
    throwError "Unexpected Lean version {Lean.versionString}"
  let env := (← getEnv).setExporting false
  let moduleName := `B7TopologicalSubTower
  let some idx := env.getModuleIdx? moduleName | throwError "Missing module {moduleName}"
  let some data := env.header.moduleData[idx.toNat]? | throwError "Missing module data {moduleName}"
  let old := `Poincare4D.Row4Design.SubTower
  let new := `Poincare4D.Row4Design.TopologicalSubTower
  let fields := #[`tree, `tower, `pin, `into, `embedding, `range_eq, `spine_eq, `root_eq]
  let binderInfos := fun (type : Expr) => Id.run do
    let mut type := type
    let mut infos : Array BinderInfo := #[]
    while let .forallE _ _ body info := type.consumeMData do
      infos := infos.push info
      type := body
    return infos
  unless getStructureFields env new == fields &&
      (getStructureFields env old).filter (· != `smooth) == fields do
    throwError "Unexpected branch structure fields"
  let mut projectionMap := [(old, new)]
  for field in fields do
    let some oldInfo := getFieldInfo? env old field | throwError "Missing old field {field}"
    let some newInfo := getFieldInfo? env new field | throwError "Missing new field {field}"
    unless oldInfo.binderInfo == newInfo.binderInfo do
      throwError "Mismatched binder annotation for field {field}"
    projectionMap := (oldInfo.projFn, newInfo.projFn) :: projectionMap
  for (oldName, newName) in projectionMap.reverse do
    let some oldInfo := env.find? oldName | throwError "Missing old declaration {oldName}"
    let some newInfo := env.find? newName | throwError "Missing new declaration {newName}"
    let expected := oldInfo.type.replace fun expr => match expr with
      | .const name levels => (projectionMap.lookup name).map (fun dest => .const dest levels)
      | .proj name index body => if name == old then
          some (.proj new (if index > 6 then index - 1 else index) body) else none
      | _ => none
    unless oldInfo.levelParams == newInfo.levelParams &&
        binderInfos newInfo.type == binderInfos expected &&
        (← liftTermElabM <| Meta.isDefEq newInfo.type expected) do
      throwError "Frozen field type mismatch {newName}: {newInfo.type} vs {expected}"
    logInfo m!"FROZEN_TYPE_PASS {newName}"
  let contracts : Array (Name × TSyntax `term) := #[
    (`Poincare4D.B7A.topologicalSubTower, ← `(
      ∀ (Q : LevelTree) (m : ℕ) (G : GeometricTower Q (m+1)), BlockPin G →
        ∀ a : PortIndex Q 0, TopologicalSubTower G a)),
    (`Poincare4D.Row4Design.theorem42Branches, ← `(
      ∀ {Q : LevelTree} (G : GeometricTower Q 3), BlockPin G →
        ∀ a : PortIndex Q 0, TopologicalSubTower (m := 2) G a)),
    (`Poincare4D.Row4Design.theorem42ChildReembeddings, ← `(
      theorem41Strong → ∀ {Q : LevelTree} (G : GeometricTower Q 3) (pin : BlockPin G),
        Theorem42ChildReembeddings (fun a => B7A.topologicalSubTower Q 2 G pin a))),
    (`Poincare4D.Row4Design.TopologicalSubTower.reembeddingInto, ← `(
      ∀ {Q : LevelTree} {m : ℕ} {G : GeometricTower Q (m+1)} {a : PortIndex Q 0}
        (P : TopologicalSubTower G a) {n : ℕ} (J : Reembedding P.tower n),
          C(Stage J.tree n, Stage Q (m+1)))),
    (`Poincare4D.Row4Design.theorem42_branch_rootMark_eq, ← `(
      ∀ {Q : LevelTree} {G : GeometricTower Q 3} {pin : BlockPin G} {a : PortIndex Q 0}
        (J : Reembedding (theorem42Branches G pin a).tower 2) (x : RootTorus J.tree),
          ((theorem42Branches G pin a).into ∘ J.into.into) (rootMark J.tree 2 x) =
            blockIn Q 3 0 (Nat.zero_le _) a.1
              (CoreFramedTubeBridge.explicitAttachMap (Q.sign 0 a.1)
                (fun k => childCount Q 0 ⟨a.1,k⟩) a.2
                (castTorus (J.into.rootKinks_eq.trans (B7A.branchRootKinks_eq Q a)) x))))]
  for (name, syntaxType) in contracts do
    unless (env.getModuleIdxFor? name).map ModuleIdx.toNat == some idx.toNat do
      throwError "Unexpected declaration origin {name}"
    let some info := env.find? name | throwError "Missing declaration {name}"
    let expected ← liftTermElabM do
      let type ← Term.elabType syntaxType
      Term.synthesizeSyntheticMVarsNoPostponing
      instantiateMVars type
    unless info.levelParams.isEmpty && !expected.hasMVar &&
        binderInfos info.type == binderInfos expected &&
        (← liftTermElabM <| Meta.isDefEq info.type expected) do
      throwError "Exact type mismatch {name}: {info.type} vs {expected}"
    logInfo m!"EXACT_TYPE_PASS {name}"

  let supplierOrigins : Array (Name × Array Name) := #[
    (`B7AReduce, #[`Poincare4D.B7A.tower, `Poincare4D.B7A.tower_pin]),
    (`B7AMap, #[`Poincare4D.B7A.into, `Poincare4D.B7A.into_embedding, `Poincare4D.B7A.into_range]),
    (`B7ASpines, #[`Poincare4D.B7A.spine_eq, `Poincare4D.B7A.root_eq]),
    (`Nov18SmoothStageClosed, #[`Poincare4D.ParentCollarLead.smoothStageTarget_holds_nov18])]
  let some (.defnInfo producer) := env.find? `Poincare4D.B7A.topologicalSubTower |
    throwError "Missing actual branch definition"
  -- Lean can extract the proof passed to Classical.choice into an owned auxiliary theorem.
  let mut producerPending := producer.value.getUsedConstants
  let mut producerDependencies : Std.HashSet Name := {}
  while !producerPending.isEmpty do
    let name := producerPending.back!
    producerPending := producerPending.pop
    unless producerDependencies.contains name do
      producerDependencies := producerDependencies.insert name
      if (env.getModuleIdxFor? name).map ModuleIdx.toNat == some idx.toNat then
        let some info := env.find? name | throwError "Missing producer dependency {name}"
        if let some value := info.value? (allowOpaque := true) then
          producerPending := producerPending ++ value.getUsedConstants
  for (supplier, names) in supplierOrigins do
    let some supplierIdx := env.getModuleIdx? supplier | throwError "Missing import {supplier}"
    for name in names do
      unless producerDependencies.contains name &&
          (env.getModuleIdxFor? name).map ModuleIdx.toNat == some supplierIdx.toNat do
        throwError "Branch definition does not consume {name} from {supplier}"
    logInfo m!"SUPPLIER_PASS {supplier} {names}"

  let roots := data.constNames
  let allowed := #[`propext, `Classical.choice, `Quot.sound]
  for name in roots do
    unless (env.getModuleIdxFor? name).map ModuleIdx.toNat == some idx.toNat do
      throwError "Unexpected owned origin {name}"
    let some info := env.find? name | throwError "Missing owned constant {name}"
    if info.isAxiom || info.isUnsafe || info.isPartial ||
        (Lean.Compiler.getImplementedBy? env name).isSome then
      throwError "Unaccepted owned declaration {name}"
    let axioms ← collectAxioms name
    unless axioms.all allowed.contains do
      throwError "Nonstandard transitive axioms for {name}: {axioms}"
    logInfo m!"OWNED_PASS {name} private={isPrivateName name} axioms={axioms}"

  let mut pending := roots
  let mut visited : Std.HashSet Name := {}
  let mut axioms : Std.HashSet Name := {}
  let mut runtimeOverrides : Array Name := #[]
  while !pending.isEmpty do
    let name := pending.back!
    pending := pending.pop
    unless visited.contains name do
      visited := visited.insert name
      if #[old, `Poincare4D.Row4Design.subTowerTarget, `Poincare4D.Row4Design.Graft].contains name then
        throwError "Obsolete branch or graft dependency {name}"
      let some info := env.find? name | throwError "Missing closure constant {name}"
      if info.isUnsafe || info.isPartial then
        throwError "Unaccepted closure declaration {name}"
      if (Lean.Compiler.getImplementedBy? env name).isSome then
        runtimeOverrides := runtimeOverrides.push name
      if info.isAxiom then
        unless allowed.contains name do
          throwError "Nonstandard closure axiom {name}"
        axioms := axioms.insert name
      let values := match info with
        | .thmInfo value => #[value.value]
        | .defnInfo value => #[value.value]
        | .opaqueInfo value => #[value.value]
        | .recInfo value => value.rules.toArray.map RecursorRule.rhs
        | _ => #[]
      let structural := match info with
        | .inductInfo value => value.all ++ value.ctors
        | .ctorInfo value => [value.induct]
        | .recInfo value => value.all ++ value.rules.map RecursorRule.ctor
        | _ => []
      for dependency in structural do
        unless visited.contains dependency do
          pending := pending.push dependency
      for expression in values.push info.type do
        for dependency in expression.getUsedConstants do
          unless visited.contains dependency do
            pending := pending.push dependency
  unless allowed.all axioms.contains do
    throwError "Unexpected closure axiom set {axioms.toList}"
  logInfo m!"INHERITED_RUNTIME_OVERRIDES {runtimeOverrides}"
  logInfo m!"CLOSURE_PASS owned={roots.size} constants={visited.size} axioms={axioms.toList}"
