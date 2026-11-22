import B7RootOverlap
import Lean

/-! Literal producer contracts and all-owned dependency audit. -/

set_option autoImplicit false
set_option maxRecDepth 4096
set_option synthInstance.maxSize 4096

open Lean Elab Command
open Set Topology
open scoped ContinuousMap
open Poincare4D Poincare4D.B7Thinning Poincare4D.B7BBranch
open Poincare4D.FiniteBranchingPlumbingTower (LevelTree PortIndex childCount rootVertex)
open Poincare4D.PlacementContractR3 (Stage blockIn GeometricTower rootMark RootTorus physicalBoundary connecting)
open Poincare4D.PlacementContract (BlockSpine ActualCore positiveFace negativeFace)
open Poincare4D.SmoothStageLead SeamCompression Row4Design
open Poincare4D.Thm51Rows34.R2 (BlockPin)
open DifferentialGeometry.Topology
open Poincare4D.MappingCylinderHomotopy (freeEnd)

run_cmd do
  let env := (← getEnv).setExporting false
  let moduleName := `B7CylinderMotion
  let some idx := env.getModuleIdx? moduleName | throwError "Missing module {moduleName}"
  let contracts : Array (Name × TSyntax `term) := #[
    (``angularCylinder, ← `(
      ∀ {A X : Type} [TopologicalSpace A] [TopologicalSpace X] (f : C(A,X)) (u : (A × unitInterval) ≃ₜ (A × unitInterval)),
        (∀ a, u (a,0) = (a,0)) → MappingCylinder f ≃ₜ MappingCylinder f)),
    (``verticalCylinder, ← `(
      ∀ {A X : Type} [TopologicalSpace A] [TopologicalSpace X] (f : C(A,X)) (ρ : C(A,ℝ)) (hp : ∀ a, 0 < ρ a) (h₁ : ∀ a, ρ a ≤ 1), C(MappingCylinder f,MappingCylinder f))),
    (``injective_verticalCylinder, ← `(
      ∀ {A X : Type} [TopologicalSpace A] [TopologicalSpace X] (f : C(A,X)) (ρ : C(A,ℝ)) (hp : ∀ a, 0 < ρ a) (h₁ : ∀ a, ρ a ≤ 1), Function.Injective (verticalCylinder f ρ hp h₁))),
    (``freeEnd_mem_vertical_range, ← `(
      ∀ {A X : Type} [TopologicalSpace A] [TopologicalSpace X] (f : C(A,X)) (ρ : C(A,ℝ)) (hp : ∀ a, 0 < ρ a) (h₁ : ∀ a, ρ a ≤ 1) (a : A),
        (freeEnd f a ∈ range (verticalCylinder f ρ hp h₁) ↔ ρ a = 1)))]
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
    let some info := env.find? name | throwError "Missing declaration {name}"
    let expected ← liftTermElabM do
      let type ← Term.elabType syntaxType
      Term.synthesizeSyntheticMVarsNoPostponing
      instantiateMVars type
    unless info.levelParams.isEmpty && !expected.hasMVar &&
        binderInfos info.type == binderInfos expected &&
        (← liftTermElabM <| Meta.isDefEq info.type expected) do
      throwError "Exact type mismatch for {name}:\nactual: {info.type}\nexpected: {expected}"
    logInfo m!"EXACT_TYPE_PASS {name}"

run_cmd do
  let env := (← getEnv).setExporting false
  let moduleName := `B7RootBoundary
  let some idx := env.getModuleIdx? moduleName | throwError "Missing module {moduleName}"
  let contracts : Array (Name × TSyntax `term) := #[
    (``rootPort_surjective, ← `(
      ∀ (Q : LevelTree), Function.Surjective (rootPort Q))),
    (``rootIn, ← `(
      ∀ (Q : LevelTree), C(RootBlock Q,Stage Q 3))),
    (``rootAttach_stage, ← `(
      ∀ (Q : LevelTree) (k : RootPort Q)
        (p : FiniteKinkPorts.OuterTorus (childCount Q 0 (rootPort Q k))),
        rootIn Q (rootAttach Q k p).val = (rootSeam Q k).childMark p))]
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
    let some info := env.find? name | throwError "Missing declaration {name}"
    let expected ← liftTermElabM do
      let type ← Term.elabType syntaxType
      Term.synthesizeSyntheticMVarsNoPostponing
      instantiateMVars type
    unless info.levelParams.isEmpty && !expected.hasMVar &&
        binderInfos info.type == binderInfos expected &&
        (← liftTermElabM <| Meta.isDefEq info.type expected) do
      throwError "Exact type mismatch for {name}:\nactual: {info.type}\nexpected: {expected}"
    logInfo m!"EXACT_TYPE_PASS {name}"

run_cmd do
  let env := (← getEnv).setExporting false
  let moduleName := `B7RootPatchFamily
  let some idx := env.getModuleIdx? moduleName | throwError "Missing module {moduleName}"
  let contracts : Array (Name × TSyntax `term) := #[
    (``rootTiles, ← `(
      ∀ {Q : LevelTree} {B : StageBase Q 3} (C : ∀ i : B7Parent.RootSeam Q 3, SeamCollar B i.val) (lam : PortIndex Q 0 → ℝ) (hp : ∀ a, 0 < lam a) (hl : ∀ a, lam a < 1), RootTiles Q lam hp hl))]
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
    let some info := env.find? name | throwError "Missing declaration {name}"
    let expected ← liftTermElabM do
      let type ← Term.elabType syntaxType
      Term.synthesizeSyntheticMVarsNoPostponing
      instantiateMVars type
    unless info.levelParams.isEmpty && !expected.hasMVar &&
        binderInfos info.type == binderInfos expected &&
        (← liftTermElabM <| Meta.isDefEq info.type expected) do
      throwError "Exact type mismatch for {name}:\nactual: {info.type}\nexpected: {expected}"
    logInfo m!"EXACT_TYPE_PASS {name}"

run_cmd do
  let env := (← getEnv).setExporting false
  let moduleName := `B7RootMotion
  let some idx := env.getModuleIdx? moduleName | throwError "Missing module {moduleName}"
  let contracts : Array (Name × TSyntax `term) := #[
    (``rootMotion, ← `(
      ∀ {Q : LevelTree} {B : StageBase Q 3} (C : ∀ i : B7Parent.RootSeam Q 3, SeamCollar B i.val) (lam : PortIndex Q 0 → ℝ) (hp : ∀ a, 0 < lam a) (hl : ∀ a, lam a < 1), RootMotion Q lam hp hl))]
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
    let some info := env.find? name | throwError "Missing declaration {name}"
    let expected ← liftTermElabM do
      let type ← Term.elabType syntaxType
      Term.synthesizeSyntheticMVarsNoPostponing
      instantiateMVars type
    unless info.levelParams.isEmpty && !expected.hasMVar &&
        binderInfos info.type == binderInfos expected &&
        (← liftTermElabM <| Meta.isDefEq info.type expected) do
      throwError "Exact type mismatch for {name}:\nactual: {info.type}\nexpected: {expected}"
    logInfo m!"EXACT_TYPE_PASS {name}"

run_cmd do
  let env := (← getEnv).setExporting false
  let moduleName := `B7RootThinning
  let some idx := env.getModuleIdx? moduleName | throwError "Missing module {moduleName}"
  let contracts : Array (Name × TSyntax `term) := #[
    (``rootSpine, ← `(
      ∀ {Q : LevelTree} (G : GeometricTower Q 3), BlockSpine (RootSign Q))),
    (``rootThinning, ← `(
      ∀ {Q : LevelTree} (lam : PortIndex Q 0 → ℝ) (hp : ∀ a, 0 < lam a) (hl : ∀ a, lam a < 1) (G : GeometricTower Q 3) {B : StageBase Q 3} (C : ∀ i : B7Parent.RootSeam Q 3, SeamCollar B i.val), RootThinning lam hp hl G)),
    (``isCompact_retained, ← `(
      ∀ (Q : LevelTree) (lam : PortIndex Q 0 → ℝ) (hp : ∀ a, 0 < lam a) (hl : ∀ a, lam a < 1), IsCompact (retained Q lam hp hl))),
    (``rootScale, ← `(
      ∀ (Q : LevelTree) (K : Set (RootPositive Q)), IsCompact K → RootScale Q K)),
    (``RootThinning.into_embedding, ← `(
      ∀ {Q : LevelTree} (lam : PortIndex Q 0 → ℝ) (hp : ∀ a, 0 < lam a) (hl : ∀ a, lam a < 1) {G : GeometricTower Q 3} (T : RootThinning lam hp hl G), IsEmbedding (T.into lam hp hl)))]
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
    let some info := env.find? name | throwError "Missing declaration {name}"
    let expected ← liftTermElabM do
      let type ← Term.elabType syntaxType
      Term.synthesizeSyntheticMVarsNoPostponing
      instantiateMVars type
    unless info.levelParams.isEmpty && !expected.hasMVar &&
        binderInfos info.type == binderInfos expected &&
        (← liftTermElabM <| Meta.isDefEq info.type expected) do
      throwError "Exact type mismatch for {name}:\nactual: {info.type}\nexpected: {expected}"
    logInfo m!"EXACT_TYPE_PASS {name}"

run_cmd do
  let env := (← getEnv).setExporting false
  let moduleName := `B7RootOverlap
  let some idx := env.getModuleIdx? moduleName | throwError "Missing module {moduleName}"
  let contracts : Array (Name × TSyntax `term) := #[
    (``original_root_branch_overlap, ← `(
      ∀ {Q : LevelTree} (k : RootPort Q),
        range (rootIn Q) ∩ branchSet Q 2 (rootPort Q k) = oldAttach Q k)),
    (``RootThinning.old_overlap, ← `(
      ∀ {Q : LevelTree} (lam : PortIndex Q 0 → ℝ) (hp : ∀ a, 0 < lam a) (hl : ∀ a, lam a < 1) {G : GeometricTower Q 3} (T : RootThinning lam hp hl G) (k : RootPort Q), range (T.into lam hp hl) ∩ oldAttach Q k = newAttach Q lam hp hl k)),
    (``RootThinning.negative_mark, ← `(
      ∀ {Q : LevelTree} (lam : PortIndex Q 0 → ℝ) (hp : ∀ a, 0 < lam a) (hl : ∀ a, lam a < 1) {G : GeometricTower Q 3} (T : RootThinning lam hp hl G) (p : RootTorus Q), T.into lam hp hl (FiniteCorrectedOuterMark.correctedMark (RootSign Q) p) = rootMark Q 3 p)),
    (``RootThinning.boundary_overlap, ← `(
      ∀ {Q : LevelTree} (lam : PortIndex Q 0 → ℝ) (hp : ∀ a, 0 < lam a) (hl : ∀ a, lam a < 1) {G : GeometricTower Q 3} (T : RootThinning lam hp hl G), range (T.into lam hp hl) ∩ physicalBoundary Q 3 = range (rootMark Q 3))),
    (``RootThinning.adjusted_overlap, ← `(
      ∀ {Q : LevelTree} (lam : PortIndex Q 0 → ℝ) (hp : ∀ a, 0 < lam a) (hl : ∀ a, lam a < 1) {G : GeometricTower Q 3} (T : RootThinning lam hp hl G) (pin : BlockPin G) {B : StageBase Q 3} (C : ∀ s : SeamIndex Q 3, SeamCollar B s)
        (D : Theorem42ChildReembeddings (theorem42Branches G pin))
        (F : Theorem42AdjustedChildFamily C D lam hp hl) (k : RootPort Q),
        range (T.into lam hp hl) ∩ range (F.child (rootPort Q k)).map = newAttach Q lam hp hl k)),
    (``RootThinning.adjusted_preimage, ← `(
      ∀ {Q : LevelTree} (lam : PortIndex Q 0 → ℝ) (hp : ∀ a, 0 < lam a) (hl : ∀ a, lam a < 1) {G : GeometricTower Q 3} (T : RootThinning lam hp hl G) (pin : BlockPin G) {B : StageBase Q 3} (C : ∀ s : SeamIndex Q 3, SeamCollar B s)
        (D : Theorem42ChildReembeddings (theorem42Branches G pin))
        (F : Theorem42AdjustedChildFamily C D lam hp hl) (k : RootPort Q),
        (F.child (rootPort Q k)).map ⁻¹' range (T.into lam hp hl) =
          range (rootMark (D.J (rootPort Q k)).tree 2))),
    (``theorem42_root_matches_children, ← `(
      ∀ {Q : LevelTree} (lam : PortIndex Q 0 → ℝ) (hp : ∀ a, 0 < lam a) (hl : ∀ a, lam a < 1) (h41 : theorem41Strong) (G : GeometricTower Q 3) (pin : BlockPin G) {B : StageBase Q 3} (C : ∀ s : SeamIndex Q 3, SeamCollar B s),
        let T := rootThinning lam hp hl G (fun i => C i.val)
        let D := theorem42ChildReembeddings h41 G pin
        let F := theorem42AdjustedChildFamily h41 G pin C lam hp hl
        ∀ a : PortIndex Q 0,
          range (T.into lam hp hl) ∩ range (F.child a).map =
            range (fun p : FiniteKinkPorts.OuterTorus (childCount Q 0 a) =>
              blockIn Q 3 0 (Nat.zero_le 3) a.1
                (CoreFramedTubeBridge.explicitAttachMap (Q.sign 0 a.1)
                  (fun k => childCount Q 0 ⟨a.1,k⟩) a.2
                  (compressMark (lam a) (hp a) (hl a) p))) ∧
          (F.child a).map ⁻¹' range (T.into lam hp hl) = range (rootMark (D.J a).tree 2)))]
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
    let some info := env.find? name | throwError "Missing declaration {name}"
    let expected ← liftTermElabM do
      let type ← Term.elabType syntaxType
      Term.synthesizeSyntheticMVarsNoPostponing
      instantiateMVars type
    unless info.levelParams.isEmpty && !expected.hasMVar &&
        binderInfos info.type == binderInfos expected &&
        (← liftTermElabM <| Meta.isDefEq info.type expected) do
      throwError "Exact type mismatch for {name}:\nactual: {info.type}\nexpected: {expected}"
    logInfo m!"EXACT_TYPE_PASS {name}"

run_cmd do
  let literals : Array (Name × TSyntax `term) := #[
    (``rootIn, ← `(fun Q : LevelTree => blockIn Q 3 0 (Nat.zero_le 3) (rootVertex Q))),
    (``rootSpine, ← `(fun {Q : LevelTree} (G : GeometricTower Q 3) =>
      G.spines.block 0 (rootVertex Q))),
    (``retained, ← `(fun (Q : LevelTree) (lam : PortIndex Q 0 → ℝ)
        (hp : ∀ a, 0 < lam a) (hl : ∀ a, lam a < 1) =>
      (⋃ k : RootPort Q, range (fun p => rootAttach Q k (compressMark (lam (rootPort Q k)) (hp _) (hl _) p))) ∪
        {a : RootPositive Q | a.val ∈ negativeFace (RootSign Q)}))]
  for (name, rhs) in literals do
    liftTermElabM do
      let actual := mkConst name
      let expected ← Term.elabTerm rhs (some (← Meta.inferType actual))
      Term.synthesizeSyntheticMVarsNoPostponing
      let expected ← instantiateMVars expected
      unless !expected.hasMVar && (← Meta.isDefEq actual expected) do
        throwError "Literal definition mismatch {name}"
    logInfo m!"LITERAL_DEFINITION_PASS {name}"

run_cmd do
  unless Lean.versionString == "4.35.0" do
    throwError "Unexpected Lean version {Lean.versionString}"
  let env := (← getEnv).setExporting false
  let mut roots : Array Name := #[]
  for moduleName in #[`B7CylinderMotion, `B7RootBoundary, `B7RootPatchFamily, `B7RootMotion, `B7RootThinning, `B7RootOverlap] do
    let some idx := env.getModuleIdx? moduleName | throwError "Missing module {moduleName}"
    let some data := env.header.moduleData[idx.toNat]? |
      throwError "Missing module data {moduleName}"
    for name in data.constNames do
      unless (env.getModuleIdxFor? name).map ModuleIdx.toNat == some idx.toNat do
        throwError "Unexpected owned origin {name}"
      roots := roots.push name
    logInfo m!"OWNED_MODULE {moduleName} {data.constNames.size}"
  let allowed := #[`propext, `Classical.choice, `Quot.sound]
  for name in roots do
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
