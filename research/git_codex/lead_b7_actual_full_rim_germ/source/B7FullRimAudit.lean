import B7FullRimPlacement
import Lean

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxRecDepth 4096
set_option backward.isDefEq.respectTransparency false

open Lean Elab Command
open Set Filter Topology Function
open scoped ContinuousMap Manifold ContDiff
open Poincare4D Poincare4D.B7FullRim Poincare4D.B7RimGerm
open Poincare4D.B7Theorem42Actual
open Poincare4D.SmoothStageLead Poincare4D.SSRimCharts
open Poincare4D.FiniteBranchingPlumbingTower (LevelTree PortIndex)
open Poincare4D.PlacementContractR3 (Stage physicalBoundary GeometricTower SmoothStage)
open Poincare4D.GlobalSelfPlumbing (Ambient)
open Poincare4D.Row4Design (theorem41Strong)
open Poincare4D.Thm51Rows34.R2 (BlockPin)
open Poincare4D.SSLeafCrossing (crossingPatch)

run_cmd do
  unless Lean.versionString == "4.35.0" do
    throwError "Unexpected Lean version {Lean.versionString}"
  let env := (← getEnv).setExporting false
  let contracts : Array (Name × Name × TSyntax `term) := #[
    (`B7FullRimCoordinates, ``collar_shift, ← `(
      ∀ {T : LevelTree} {k : ℕ} {D : StageBase T k} {t : SeamIndex T k}
        (C : SeamCollar D t) {q : Ambient},
        q ∈ seamModel t.delta C.ε → ∀ j : ℤ, C.Γ (shift j q) = C.Γ q)),
    (`B7FullRimCoordinates, ``forward_eq_out, ← `(
      ∀ {S : LevelTree} {n : ℕ} {B' : StageBase S n} {s' : SeamIndex S n}
        (C' : SeamCollar B' s') (τ θ r c : ℝ) {q : Ambient}, q ∈ rimSrc C' τ θ →
        forward r c (rimChart C' τ θ (C'.Γ q)).val = out s'.delta r c q)),
    (`B7FullRimCoordinates, ``fullDomain_eq_image, ← `(
      ∀ {S Q : LevelTree} {n m : ℕ} {B' : StageBase S n} {B : StageBase Q m}
        {s' : SeamIndex S n} {s : SeamIndex Q m}
        (C' : SeamCollar B' s') (C : SeamCollar B s) (r c : ℝ),
        fullDomain C' C r c = C'.Γ '' admissible C' C r c)),
    (`B7FullRimPaste, ``window_overlap, ← `(
      ∀ {S Q : LevelTree} {n m : ℕ} {B' : StageBase S n} {B : StageBase Q m}
        {s' : SeamIndex S n} {s : SeamIndex Q m}
        (C' : SeamCollar B' s') (C : SeamCollar B s) (r c τ θ υ φ : ℝ) {x : Stage S n}
        (hx : x ∈ sourceDomain C' C τ θ r c) (hy : x ∈ sourceDomain C' C υ φ r c),
        localMap C' C τ θ r c ⟨x,hx⟩ = localMap C' C υ φ r c ⟨x,hy⟩)),
    (`B7FullRimEmbedding, ``fullMap_mem_hostWindow_iff, ← `(
      ∀ {S Q : LevelTree} {n m : ℕ} {B' : StageBase S n} {B : StageBase Q m}
        {s' : SeamIndex S n} {s : SeamIndex Q m}
        (C' : SeamCollar B' s') (C : SeamCollar B s) (τ θ r c : ℝ)
        (hc : c ≠ 0) (x : fullDomain C' C r c),
        fullMap C' C r c hc x ∈ hostWindow C τ θ ↔ x.val ∈ sourceDomain C' C τ θ r c)),
    (`B7FullRimEmbedding, ``fullMap_embedding, ← `(
      ∀ {S Q : LevelTree} {n m : ℕ} {B' : StageBase S n} {B : StageBase Q m}
        {s' : SeamIndex S n} {s : SeamIndex Q m}
        (C' : SeamCollar B' s') (C : SeamCollar B s) (r c : ℝ) (hc : c ≠ 0),
        IsEmbedding (fullMap C' C r c hc))),
    (`B7FullRimProperties, ``fullFormula_mfderiv_injective, ← `(
      ∀ {S Q : LevelTree} {n m : ℕ} {B' : StageBase S n} {B : StageBase Q m}
        {s' : SeamIndex S n} {s : SeamIndex Q m}
        (C' : SeamCollar B' s') (C : SeamCollar B s) (r c : ℝ),
        c ≠ 0 → ∀ (A' : SmoothStage S n) (A : SmoothStage Q m),
        (∀ τ θ, rimChart C' τ θ ∈ A'.charts.atlas) →
        (∀ τ, (crossingPatch C τ).half ∈ A.charts.atlas) →
        ∀ x : fullDomain C' C r c,
        letI := A'.charts
        letI := A.charts
        Injective (mfderiv (𝓡∂ 4) (𝓡∂ 4) (fullFormula C' C r c) x.val))),
    (`B7FullRimProperties, ``actualPortTarget_holds, ← `(
      ∀ (Q : LevelTree) (T : PortIndex Q 0 → LevelTree) (m n : ℕ) (a : PortIndex Q 0)
        {B' : StageBase (B7GraftSource.tree Q T) (n+1)} {B : StageBase Q (m+1)}
        (C' : SeamCollar B' (graftPortSeam Q T n a)) (C : SeamCollar B (originalPortSeam Q m a)),
        let r := (originalPortSeam Q m a).delta / 2
        let U := fullDomain C' C r 1
        IsOpen U ∧
        (∀ τ θ, C'.Γ (B7RimGerm.rimPoint (graftPortSeam Q T n a).delta τ θ) ∈ U) ∧
        ∃ f : C(U, Stage Q (m+1)),
          IsEmbedding f ∧
          (∀ τ θ (x : sourceDomain C' C τ θ r 1) (h : x.val ∈ U),
            f ⟨x.val,h⟩ = localMap C' C τ θ r 1 x) ∧
          (∀ x, f x ∉ physicalBoundary Q (m+1)))),
    (`B7FullRimPlacement, ``placedFullMap_eq_placement_on_rim, ← `(
      ∀ (h41 : theorem41Strong) {Q : LevelTree} (G : GeometricTower Q 3) (pin : BlockPin G)
        (a : PortIndex Q 0) {B' : StageBase (B7GraftSource.theorem42Tree h41 G pin) 3}
        (C' : SeamCollar B' (graftPortSeam Q (ChildTree h41 G pin) 2 a)) (τ θ : ℝ),
        let z := C'.Γ (B7RimGerm.rimPoint (graftPortSeam Q (ChildTree h41 G pin) 2 a).delta τ θ)
        placedFullMap h41 G pin a C' ⟨z, fullDomain_contains_rim C' (placementHostCollar Q a)
          (placedRadius a) 1 (placedRadius_pos a) (placedRadius_lt a) τ θ⟩ =
          (actualPlacement h41 G pin).I.into z))]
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

  let modules := #[`B7FullRimTarget, `B7FullRimCoordinates, `B7FullRimPaste,
    `B7FullRimEmbedding, `B7FullRimProperties, `B7FullRimPlacement]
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
    (`SmoothStageTargets, ``SeamCollar.periodic), (`SmoothStageTargets, ``SeamCollar.inj),
    (`SSRimCharts, ``rimChart_apply_val), (`SSRimCharts, ``polar_reconstruct),
    (`SSLeafPow, ``SSLeafPow.pow32_pow23), (`B7RimEmbedding, ``localMap_embedding),
    (`B7RimActual, ``localMap_boundary_equation), (`B7RimBoundary, ``localFormula_contMDiffOn),
    (`B7RimManifoldDerivative, ``localFormula_mfderiv_injective),
    (`B7RimSupport, ``exists_relative_support), (`B7RimGraftMark, ``graftPortSeam_childMark),
    (`B7Theorem42ActualPieces, ``certifiedCollars), (`B7Theorem42ActualPlacement, ``actualPlacement)]
  for (moduleName, name) in suppliers do
    let some idx := env.getModuleIdx? moduleName | throwError "Missing supplier module {moduleName}"
    unless visited.contains name &&
        (env.getModuleIdxFor? name).map ModuleIdx.toNat == some idx.toNat do
      throwError "Missing genuine supplier {name}"
    logInfo m!"SUPPLIER_PASS {moduleName} {name}"
  logInfo m!"INHERITED_RUNTIME_OVERRIDES {overrides}"
  logInfo m!"CLOSURE_PASS owned={roots.size} constants={visited.size} axioms={axioms.toList}"
