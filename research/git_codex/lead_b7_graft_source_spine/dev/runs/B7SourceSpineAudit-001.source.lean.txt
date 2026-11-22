import B7SourceSpineAgreement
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
open Poincare4D.FiniteBranchingPlumbingTower (LevelTree PortIndex Vertex rootVertex childCount)
open Poincare4D.PlacementContractR3
open Poincare4D.Row4Design
open Poincare4D.Thm51Rows34 (InternalTower)
open Poincare4D.Thm51Rows34.R2 (BlockPin)
open Poincare4D.SmoothStageLead Poincare4D.B7BBranch
open Poincare4D.B7GraftPaste (RootBlock attachInRoot)

run_cmd do
  unless Lean.versionString == "4.35.0" do
    throwError "Unexpected Lean version {Lean.versionString}"
  let env := (← getEnv).setExporting false
  let contracts : Array (Name × Name × TSyntax `term) := #[
    (`B7SourceSpineTransport, ``cylinderParameterCast_coordinates, ← `(
      ∀ {r s : ℕ} (h : r = s) (z : CylinderParameter r),
        ((cylinderParameterCast h z).1.val, (cylinderParameterCast h z).2) = (z.1.val, z.2))),
    (`B7SourceSpineTransport, ``into_coreDisk, ← `(
      ∀ (Q : LevelTree) (T : PortIndex Q 0 → LevelTree) (a : PortIndex Q 0) (n d : ℕ)
        (hd : d ≤ n) (v : Vertex (T a) d) (x : FiniteKinkCore.SourceDisk ((T a).kinkCount d v)),
        into Q T a n (blockIn (T a) n d hd v (FiniteKinkCore.coreDisk ((T a).sign d v) x)) =
          blockIn (tree Q T) (n+1) (d+1) (Nat.succ_le_succ hd) (vertex Q T a d v)
            (FiniteKinkCore.coreDisk ((tree Q T).sign (d+1) (vertex Q T a d v))
              (coreParameterCast (kinkCount_vertex Q T a d v).symm x)))),
    (`B7SourceSpineTransport, ``into_localConnecting, ← `(
      ∀ (Q : LevelTree) (T : PortIndex Q 0 → LevelTree) (a : PortIndex Q 0) (n d : ℕ)
        (hd : d ≤ n) (p : PortIndex (T a) d) (z : CylinderParameter (childCount (T a) d p)),
        into Q T a n (blockIn (T a) n d hd p.1 (B7A.localConnecting ((T a).sign d p.1)
          p.2 (childCount (T a) d p) z)) =
          blockIn (tree Q T) (n+1) (d+1) (Nat.succ_le_succ hd) (port Q T a d p).1
            (B7A.localConnecting ((tree Q T).sign (d+1) (port Q T a d p).1)
              (port Q T a d p).2 (childCount (tree Q T) (d+1) (port Q T a d p))
              (cylinderParameterCast (childCount_port Q T a d p).symm z)))),
    (`B7SourceSpine, ``sourceSpineTarget_holds, ← `(
      ∀ {Q : LevelTree} {m n : ℕ} (G : GeometricTower Q (m+1))
        {T : PortIndex Q 0 → LevelTree} (H : ∀ a, GeometricTower (T a) n),
        (∀ a, BlockPin (H a)) →
        ∀ (j : ℕ) (hj : j ≤ n),
          lowerSpine (sourceTower G H).spines ⟨j+1, Nat.succ_lt_succ (Nat.lt_succ_of_le hj)⟩ =
            (B7A.coreRange (tree Q T) (n+1) 0 (Nat.zero_le _) (rootVertex Q) ∪
              ⋃ a, B7A.cylinderRange (tree Q T) (n+1) 0 (Nat.zero_le _) (rootPortEquiv Q T a)) ∪
            (⋃ a, into Q T a n '' lowerSpine (H a).spines ⟨j, Nat.lt_succ_of_le hj⟩))),
    (`B7SourceSpineTheorem42, ``theorem42_sourceLowerSpine, ← `(
      ∀ (h41 : theorem41Strong) {Q : LevelTree} (G : GeometricTower Q 3)
        (pin : BlockPin G) (j : ℕ) (hj : j ≤ 2),
        let J := (theorem42ChildReembeddings h41 G pin).J
        let T := fun a => (J a).tree
        lowerSpine (theorem42Tower h41 G pin).spines ⟨j+1, by omega⟩ =
          (range ((rootBlock Q T 2 (rootVertex Q)).comp
            (FiniteKinkCore.coreDisk (Q.sign 0 (rootVertex Q)))) ∪
            ⋃ a : PortIndex Q 0,
              range ((rootBlock Q T 2 a.1).comp (connecting G.spines ⟨0, by decide⟩ a))) ∪
            (⋃ a, into Q T a 2 '' lowerSpine (J a).tower.spines ⟨j, Nat.lt_succ_of_le hj⟩))),
    (`B7SourceSpineAgreement, ``theorem42_pastedAgreement, ← `(
      ∀ (h41 : theorem41Strong) {Q : LevelTree} (G : GeometricTower Q 3) (pin : BlockPin G)
        {B : StageBase Q 3} {C : ∀ s : SeamIndex Q 3, SeamCollar B s}
        {lam : PortIndex Q 0 → ℝ} {hpos : ∀ a, 0 < lam a} {hlt : ∀ a, lam a < 1}
        (F : Theorem42AdjustedChildFamily C (theorem42ChildReembeddings h41 G pin) lam hpos hlt)
        (R : C(RootBlock Q, Stage Q 3))
        (hR : IsEmbedding R)
        (hOverlap : ∀ a, range R ∩ range (F.child a).map =
          range (fun x : RootTorus ((theorem42ChildReembeddings h41 G pin).J a).tree =>
            (F.child a).map (rootMark ((theorem42ChildReembeddings h41 G pin).J a).tree 2 x)))
        (hAttach : ∀ a x, R (attachInRoot Q (fun b => ((theorem42ChildReembeddings h41 G pin).J b).tree) a x) =
          (F.child a).map (rootMark ((theorem42ChildReembeddings h41 G pin).J a).tree 2 x))
        (hRoot : ∀ x : RootTorus Q, R (FiniteCorrectedOuterMark.correctedMark (Q.sign 0 (rootVertex Q)) x) =
          rootMark Q 3 x)
        (hRootBoundary : range R ∩ physicalBoundary Q 3 = range (rootMark Q 3))
        (fixed : RootSpineFixed G R) (k : ℕ) (hk : k ≤ 2),
        let T := fun a => ((theorem42ChildReembeddings h41 G pin).J a).tree
        let I := B7GraftPaste.internalTower Q T 2 R (fun a => (F.child a).map)
          hR (fun a => (F.child a).embedding) F.pairwise_disjoint hOverlap hAttach hRoot hRootBoundary
          (fun a => (F.child a).avoids_boundary)
        I.Agreement G.spines (theorem42Tower h41 G pin).spines k (by omega) (by omega)))]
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

  let modules := #[`B7SourceSpineTarget, `B7SourceSpineTransport, `B7SourceSpine,
    `B7SourceSpineTheorem42, `B7SourceSpineAgreement]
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
    (`B7ASpines, ``B7A.lowerSpine_model), (`B7ASpines, ``B7A.connecting_local),
    (`B7ASpines, ``B7A.localConnecting), (`B7GraftStage, ``into_block),
    (`B7GraftTree, ``signature_vertex), (`B7GraftTree, ``port_index_val),
    (`B7GraftTree, ``childCount_port), (`B7GraftTower, ``sourceTower),
    (`B7GraftTower, ``sourceTower_pin), (`B7GraftTower, ``canonical_entrance_childCount),
    (`B7GraftTower, ``theorem42Tower), (`B7TopologicalSubTower, ``theorem42ChildReembeddings),
    (`B7GraftPaste, ``B7GraftPaste.internalTower), (`B7GraftPaste, ``B7GraftPaste.pastedMap_root),
    (`B7GraftPaste, ``B7GraftPaste.pastedMap_child), (`B7AdjustedChild, ``AdjustedChild.spine_eq)]
  for (moduleName, name) in suppliers do
    let some idx := env.getModuleIdx? moduleName | throwError "Missing supplier module {moduleName}"
    unless visited.contains name &&
        (env.getModuleIdxFor? name).map ModuleIdx.toNat == some idx.toNat do
      throwError "Missing genuine supplier {name}"
    logInfo m!"SUPPLIER_PASS {moduleName} {name}"
  logInfo m!"INHERITED_RUNTIME_OVERRIDES {overrides}"
  logInfo m!"CLOSURE_PASS owned={roots.size} constants={visited.size} axioms={axioms.toList}"
