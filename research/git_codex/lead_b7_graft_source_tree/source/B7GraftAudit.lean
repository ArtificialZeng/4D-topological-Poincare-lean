import B7GraftSeams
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
open Poincare4D.FiniteBranchingPlumbingTower (LevelTree PortIndex Vertex childCount rootVertex)
open Poincare4D.PlacementContractR3
open Poincare4D.Row4Design
open Poincare4D.Thm51Rows34 (castTorus upperPart)
open Poincare4D.Thm51Rows34.R2 (BlockPin)

-- The root data and the selected source tower fields are definitional equalities.
example (Q : LevelTree) (T : PortIndex Q 0 → LevelTree) : (tree Q T).width 0 = Q.width 0 := rfl

example (Q : LevelTree) (T : PortIndex Q 0 → LevelTree) (v : Vertex Q 0) :
    (tree Q T).kinkCount 0 v = Q.kinkCount 0 v := rfl

example (Q : LevelTree) (T : PortIndex Q 0 → LevelTree) (v : Vertex Q 0) :
    (tree Q T).sign 0 v = Q.sign 0 v := rfl

example (Q : LevelTree) (T : PortIndex Q 0 → LevelTree) (a : PortIndex Q 0) :
    rootPortEquiv Q T a = a := rfl

example {Q : LevelTree} {m n : ℕ} (G : GeometricTower Q (m+1)) {T : PortIndex Q 0 → LevelTree}
    (H : ∀ a, GeometricTower (T a) n) :
    (sourceTower G H).calibration = G.calibration := rfl

example {Q : LevelTree} {m n : ℕ} (G : GeometricTower Q (m+1)) {T : PortIndex Q 0 → LevelTree}
    (H : ∀ a, GeometricTower (T a) n) :
    (sourceTower G H).spines = SpinesR3Assembly.finiteSpines (tree Q T) (n+1) := rfl

example {Q : LevelTree} {m n : ℕ} (G : GeometricTower Q (m+1)) {T : PortIndex Q 0 → LevelTree}
    (H : ∀ a, GeometricTower (T a) n) :
    (sourceTower G H).smoothStage =
      (ParentCollarLead.smoothStageTarget_holds_nov18 (tree Q T) (n+1)).some := rfl

run_cmd do
  let modules := #[`B7GraftTree, `B7GraftTargets, `B7GraftTower, `B7GraftStage, `B7GraftSeams]
  unless Lean.versionString == "4.35.0" do
    throwError "Unexpected Lean version {Lean.versionString}"
  let env := (← getEnv).setExporting false
  let contracts : Array (Name × Name × TSyntax `term) := #[
    (`B7GraftTree, ``entrance_childCount, ← `(
      ∀ (Q : LevelTree) (T : PortIndex Q 0 → LevelTree) (a : PortIndex Q 0),
        childCount (tree Q T) 0 (rootPortEquiv Q T a) = CoreCassonTarget.rootKinks (T a))),
    (`B7GraftTree, ``children_comm, ← `(
      ∀ (Q : LevelTree) (T : PortIndex Q 0 → LevelTree) (a : PortIndex Q 0)
        (d : ℕ) (v : Vertex (T a) (d+1)),
        (tree Q T).children (d+1) (vertex Q T a (d+1) v) = port Q T a d ((T a).children d v))),
    (`B7GraftTower, ``sourceTowerTarget_holds, ← `(
      ∀ (Q : LevelTree) (m n : ℕ) (G : GeometricTower Q (m+1))
        (P : ∀ a : PortIndex Q 0, TopologicalSubTower G a)
        (J : ∀ a : PortIndex Q 0, Reembedding (P a).tower n),
        ∃ S : GeometricTower (tree Q (fun a => (J a).tree)) (n+1),
          S.calibration = G.calibration ∧ BlockPin S)),
    (`B7GraftTower, ``theorem42Tower, ← `(
      ∀ (h41 : theorem41Strong) {Q : LevelTree} (G : GeometricTower Q 3) (pin : BlockPin G),
        GeometricTower (tree Q (fun a => ((theorem42ChildReembeddings h41 G pin).J a).tree)) 3)),
    (`B7GraftStage, ``childStagesTarget_holds, ← `(
      ∀ (Q : LevelTree) (T : PortIndex Q 0 → LevelTree) (n : ℕ),
        ∃ f : ∀ a : PortIndex Q 0, C(Stage (T a) n, Stage (tree Q T) (n+1)),
          (∀ a, IsEmbedding (f a)) ∧
          (∀ a d (hd : d ≤ n) v p, f a (blockIn (T a) n d hd v p) =
            blockIn (tree Q T) (n+1) (d+1) (Nat.succ_le_succ hd)
              (vertex Q T a d v) (vertexBlock Q T a d v p)) ∧
          (∀ a x, f a (rootMark (T a) n x) = rootAttach Q T n a x) ∧
          upperPart (tree Q T) (n+1) = ⋃ a, range (f a))),
    (`B7GraftStage, ``into_rootMark, ← `(
      ∀ (Q : LevelTree) (T : PortIndex Q 0 → LevelTree) (a : PortIndex Q 0) (n : ℕ) (x : RootTorus (T a)),
        into Q T a n (rootMark (T a) n x) =
          rootBlock Q T n a.1 (CoreFramedTubeBridge.explicitAttachMap (Q.sign 0 a.1)
            (fun k => childCount (tree Q T) 0 (rootPortEquiv Q T ⟨a.1,k⟩)) a.2
            (castTorus (entrance_childCount Q T a).symm x)))),
    (`B7GraftStage, ``rootMark_eq, ← `(
      ∀ (Q : LevelTree) (T : PortIndex Q 0 → LevelTree) (n : ℕ) (x : RootTorus Q),
        rootMark (tree Q T) (n+1) (castTorus (rootKinks_eq Q T).symm x) =
          rootBlock Q T n (rootVertex Q)
            (FiniteCorrectedOuterMark.correctedMark (Q.sign 0 (rootVertex Q)) x))),
    (`B7GraftSeams, ``rootBlock_inter_child, ← `(
      ∀ (Q : LevelTree) (T : PortIndex Q 0 → LevelTree) (a : PortIndex Q 0) (n : ℕ),
        range (rootBlock Q T n a.1) ∩ range (into Q T a n) = range (rootAttach Q T n a))),
    (`B7GraftSeams, ``disjoint_child_ranges, ← `(
      ∀ (Q : LevelTree) (T : PortIndex Q 0 → LevelTree) (n : ℕ),
        Pairwise (fun a b : PortIndex Q 0 => Disjoint (range (into Q T a n)) (range (into Q T b n))))),
    (`B7GraftSeams, ``rootBlock_union_children, ← `(
      ∀ (Q : LevelTree) (T : PortIndex Q 0 → LevelTree) (n : ℕ),
        range (rootBlock Q T n (rootVertex Q)) ∪ (⋃ a, range (into Q T a n)) = univ)),
    (`B7GraftSeams, ``canonical_into_rootMark, ← `(
      ∀ (Q : LevelTree) {m n : ℕ} (G : GeometricTower Q (m+1)) (pin : BlockPin G)
        (J : ∀ a : PortIndex Q 0, Reembedding (B7A.topologicalSubTower Q m G pin a).tower n)
        (a : PortIndex Q 0) (x : RootTorus (J a).tree),
        into Q (fun b => (J b).tree) a n (rootMark (J a).tree n x) =
          rootBlock Q (fun b => (J b).tree) n a.1
            (CoreFramedTubeBridge.explicitAttachMap (Q.sign 0 a.1)
              (fun k => childCount Q 0 ⟨a.1,k⟩) a.2
              (castTorus ((J a).into.rootKinks_eq.trans (B7A.branchRootKinks_eq Q a)) x))))]
  for (moduleName, name, syntaxType) in contracts do
    let some idx := env.getModuleIdx? moduleName | throwError "Missing module {moduleName}"
    unless (env.getModuleIdxFor? name).map ModuleIdx.toNat == some idx.toNat do
      throwError "Unexpected declaration origin {name}"
    let some info := env.find? name | throwError "Missing declaration {name}"
    let expected ← liftTermElabM do
      let type ← Term.elabType syntaxType
      Term.synthesizeSyntheticMVarsNoPostponing
      instantiateMVars type
    unless info.levelParams.isEmpty && !expected.hasMVar &&
        (← liftTermElabM <| Meta.isDefEq info.type expected) do
      throwError "Exact type mismatch for {name}:\nactual: {info.type}\nexpected: {expected}"
    logInfo m!"EXACT_TYPE_PASS {name}"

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
          `Poincare4D.Row4Design.SubTower, `Poincare4D.Row4Design.subTowerTarget].contains name then
        throwError "Obsolete branch or graft dependency {name}"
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
  let suppliers := #[``ParentCollarLead.smoothStageTarget_holds_nov18, ``SpinesR3Assembly.finiteSpines,
    ``theorem42ChildReembeddings, ``B7A.branchRootKinks_eq,
    ``Poincare4D.CassonDesignRealization.ArbitraryTree.node_trace,
    ``Poincare4D.CassonDesignRealization.ArbitraryTree.node_overlap]
  for name in suppliers do
    unless visited.contains name do
      throwError "Missing genuine supplier {name}"
    logInfo m!"SUPPLIER_PASS {name}"
  logInfo m!"INHERITED_RUNTIME_OVERRIDES {overrides}"
  logInfo m!"CLOSURE_PASS owned={roots.size} constants={visited.size} axioms={axioms.toList}"
