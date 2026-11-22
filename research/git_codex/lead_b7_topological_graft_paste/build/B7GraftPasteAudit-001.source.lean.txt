import B7GraftPaste
import Lean

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxRecDepth 4096
set_option backward.isDefEq.respectTransparency false

open Lean Elab Command
open Set Topology
open scoped ContinuousMap
open Poincare4D
open Poincare4D.B7GraftSource
open Poincare4D.B7GraftPaste
open Poincare4D.FiniteBranchingPlumbingTower (LevelTree PortIndex rootVertex rootVertex_unique childCount)
open Poincare4D.PlacementContractR3
open Poincare4D.Thm51Rows34 (InternalTower castTorus upperPart)

-- The entrance is the source attachment with exactly the specified torus cast.
example (Q : LevelTree) (T : PortIndex Q 0 → LevelTree) (a : PortIndex Q 0) (x : RootTorus (T a)) :
    attachInRoot Q T a x =
      cast (congrArg (fun v => Block (Q.sign 0 v)) (rootVertex_unique Q a.1))
        (CoreFramedTubeBridge.explicitAttachMap (Q.sign 0 a.1)
          (fun k => childCount (tree Q T) 0 (rootPortEquiv Q T ⟨a.1,k⟩)) a.2
          (castTorus (entrance_childCount Q T a).symm x)) := rfl

run_cmd do
  unless Lean.versionString == "4.35.0" do
    throwError "Unexpected Lean version {Lean.versionString}"
  let env := (← getEnv).setExporting false
  let contracts : Array (Name × Name × TSyntax `term) := #[
    (`B7GraftPastePieces, ``rootBlock_attach, ← `(
      ∀ (Q : LevelTree) (T : PortIndex Q 0 → LevelTree) (n : ℕ)
        (a : PortIndex Q 0) (x : RootTorus (T a)),
        rootBlock Q T n (rootVertex Q) (attachInRoot Q T a x) = rootAttach Q T n a x)),
    (`B7GraftPastePieces, ``root_child_eq_iff, ← `(
      ∀ (Q : LevelTree) (T : PortIndex Q 0 → LevelTree) (n : ℕ) {m : ℕ}
        (R : C(RootBlock Q, Stage Q (m+1)))
        (a : PortIndex Q 0) (J : C(Stage (T a) n, Stage Q (m+1))),
        IsEmbedding R → IsEmbedding J →
        (range R ∩ range J = range (fun x : RootTorus (T a) => J (rootMark (T a) n x))) →
        (∀ x, R (attachInRoot Q T a x) = J (rootMark (T a) n x)) →
        ∀ (p : RootBlock Q) (y : Stage (T a) n),
          rootBlock Q T n (rootVertex Q) p = into Q T a n y ↔ R p = J y)),
    (`B7GraftPaste, ``internalTower, ← `(
      ∀ (Q : LevelTree) (T : PortIndex Q 0 → LevelTree) (n : ℕ) {m : ℕ}
        (R : C(RootBlock Q, Stage Q (m+1)))
        (J : ∀ a : PortIndex Q 0, C(Stage (T a) n, Stage Q (m+1))),
        IsEmbedding R →
        (∀ a, IsEmbedding (J a)) →
        Pairwise (fun a b => Disjoint (range (J a)) (range (J b))) →
        (∀ a, range R ∩ range (J a) =
          range (fun x : RootTorus (T a) => J a (rootMark (T a) n x))) →
        (∀ a x, R (attachInRoot Q T a x) = J a (rootMark (T a) n x)) →
        (∀ x : RootTorus Q, R (FiniteCorrectedOuterMark.correctedMark (Q.sign 0 (rootVertex Q)) x) =
          rootMark Q (m+1) x) →
        range R ∩ physicalBoundary Q (m+1) = range (rootMark Q (m+1)) →
        (∀ a, Disjoint (range (J a)) (physicalBoundary Q (m+1))) →
        InternalTower Q (m+1) (tree Q T) (n+1))),
    (`B7GraftPaste, ``topologicalGraftTarget_holds, ← `(
      ∀ (Q : LevelTree) (T : PortIndex Q 0 → LevelTree) (m n : ℕ)
        (R : C(RootBlock Q, Stage Q (m+1)))
        (J : ∀ a : PortIndex Q 0, C(Stage (T a) n, Stage Q (m+1))),
        IsEmbedding R →
        (∀ a, IsEmbedding (J a)) →
        (∀ x : RootTorus Q, R (FiniteCorrectedOuterMark.correctedMark (Q.sign 0 (rootVertex Q)) x) =
          rootMark Q (m+1) x) →
        range R ∩ physicalBoundary Q (m+1) = range (rootMark Q (m+1)) →
        (∀ a, Disjoint (range (J a)) (physicalBoundary Q (m+1))) →
        Pairwise (fun a b => Disjoint (range (J a)) (range (J b))) →
        (∀ a, range R ∩ range (J a) =
          range (fun x : RootTorus (T a) => J a (rootMark (T a) n x))) →
        (∀ a x, R (attachInRoot Q T a x) = J a (rootMark (T a) n x)) →
        ∃ I : InternalTower Q (m+1) (tree Q T) (n+1),
          I.rootKinks_eq = rootKinks_eq Q T ∧
          (∀ p, I.into (rootBlock Q T n (rootVertex Q) p) = R p) ∧
          (∀ a x, I.into (into Q T a n x) = J a x) ∧
          range I.into = range R ∪ (⋃ a, range (J a)) ∧
          I.into '' upperPart (tree Q T) (n+1) = ⋃ a, range (J a)))]
  let binderInfos := fun (type : Expr) => Id.run do
    let mut type := type
    let mut infos : Array BinderInfo := #[]
    while let .forallE _ _ body info := type.consumeMData do
      infos := infos.push info
      type := body
    return infos
  for (moduleName, name, syntaxType) in contracts do
    let some idx := env.getModuleIdx? moduleName | throwError "Missing module {moduleName}"
    unless (env.getModuleIdxFor? name).map ModuleIdx.toNat == some idx.toNat do
      throwError "Unexpected declaration origin {name}"
    let some info := env.find? name | throwError "Missing declaration {name}"
    let expected ← liftTermElabM do
      let type ← Term.elabType syntaxType
      Term.synthesizeSyntheticMVarsNoPostponing
      instantiateMVars type
    let actual ← liftTermElabM <| Meta.whnf info.type
    unless info.levelParams.isEmpty && !expected.hasMVar &&
        binderInfos actual == binderInfos expected &&
        (← liftTermElabM <| Meta.isDefEq actual expected) do
      throwError "Exact type mismatch for {name}:\nactual: {actual}\nexpected: {expected}"
    logInfo m!"EXACT_TYPE_PASS {name}"

  let modules := #[`B7GraftPasteTarget, `B7GraftPastePieces, `B7GraftPaste]
  let allowed := #[`propext, `Classical.choice, `Quot.sound]
  let mut roots : Array Name := #[]
  for moduleName in modules do
    let some idx := env.getModuleIdx? moduleName | throwError "Missing import {moduleName}"
    let some data := env.header.moduleData[idx.toNat]? | throwError "Missing module data {moduleName}"
    for name in data.constNames do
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
    roots := roots ++ data.constNames
    logInfo m!"MODULE_PASS {moduleName} owned={data.constNames.size}"

  let mut pending := roots
  let mut visited : Std.HashSet Name := {}
  let mut axioms : Std.HashSet Name := {}
  let mut overrides : Array Name := #[]
  while !pending.isEmpty do
    let name := pending.back!
    pending := pending.pop
    unless visited.contains name do
      visited := visited.insert name
      if #[`Poincare4D.Row4Design.Graft, `Poincare4D.Row4Design.graftTarget,
          `Poincare4D.Row4Design.theorem42Strong, `Poincare4D.Row4Design.graftPi1Target].contains name then
        throwError "Unexpected whole-graft dependency {name}"
      let some info := env.find? name | throwError "Missing closure constant {name}"
      if info.isUnsafe || info.isPartial then
        throwError "Unaccepted closure declaration {name}"
      if (Lean.Compiler.getImplementedBy? env name).isSome then
        overrides := overrides.push name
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
  let suppliers : Array (Name × Name) := #[
    (`B7GraftSeams, ``rootBlock_inter_child), (`B7GraftSeams, ``rootBlock_union_children),
    (`B7GraftSeams, ``disjoint_child_ranges), (`B7GraftStage, ``into_rootMark),
    (`B7GraftStage, ``upperPart_eq), (`B7GraftStage, ``rootMark_eq),
    (`B7GraftTree, ``rootKinks_eq), (`R34Row4, ``InternalTower),
    (`Mathlib.Topology.Homeomorph.Lemmas, ``IsEmbedding.toHomeomorph),
    (`Mathlib.Topology.LocallyFinite, ``LocallyFinite.continuous)]
  for (moduleName, name) in suppliers do
    let some idx := env.getModuleIdx? moduleName | throwError "Missing supplier module {moduleName}"
    unless visited.contains name &&
        (env.getModuleIdxFor? name).map ModuleIdx.toNat == some idx.toNat do
      throwError "Missing genuine supplier {name}"
    logInfo m!"SUPPLIER_PASS {moduleName} {name}"
  logInfo m!"INHERITED_RUNTIME_OVERRIDES {overrides}"
  logInfo m!"CLOSURE_PASS owned={roots.size} constants={visited.size} axioms={axioms.toList}"
