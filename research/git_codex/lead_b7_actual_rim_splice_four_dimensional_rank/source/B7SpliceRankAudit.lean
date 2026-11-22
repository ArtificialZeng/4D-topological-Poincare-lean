import B7SpliceRankAtlas
import B7SpliceRankBlock
import Lean

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxRecDepth 4096
set_option backward.isDefEq.respectTransparency false

open Lean Elab Command
open Set Filter Topology Function
open scoped Manifold ContDiff
open Poincare4D Poincare4D.B7SpliceRank Poincare4D.SmoothStageLead
open Poincare4D.FiniteBranchingPlumbingTower (LevelTree PortIndex)
open Poincare4D.PlacementContractR3 (Stage SmoothStage GeometricTower physicalBoundary)
open Poincare4D.GlobalSelfPlumbing (Ambient)
open Poincare4D.InteriorHalfSpace (E4)
open Poincare4D.Row4Design (theorem41Strong)
open Poincare4D.Thm51Rows34.R2 (BlockPin)
open Poincare4D.SSRimCharts (rimChart)
open Poincare4D.SSLeafCrossing (crossingPatch)
open Poincare4D.B7SectorSplice (Scale Fits domain formula normal normalXY jac R K)
open Poincare4D.B7FullRim (placementSourceCollar placementHostCollar placedRadius)

run_cmd do
  unless Lean.versionString == "4.35.0" do
    throwError "Unexpected Lean version {Lean.versionString}"
  let env := (← getEnv).setExporting false
  let contracts : Array (Name × Name × TSyntax `term) := #[
    (`B7SpliceRankModel, ``exists_smooth_inverse, ← `(
      ∀ (P : Scale) {u : ℂ}, u ∈ SSLeafPow.sector → u ≠ 0 →
        ∃ inv : ℂ → ℂ, ContDiffAt ℝ ∞ inv (normal P u) ∧
          (fun v => inv (normal P v)) =ᶠ[𝓝 u] id)),
    (`B7SpliceRankBlock, ``polarBlock_derivative, ← `(
      ∀ (P : Scale) {u : ℂ}, u ∈ SSLeafPow.sector → u ≠ 0 → ∀ phase angular : ℝ,
        let v := Complex.equivRealProdCLM u
        let D := fderiv ℝ (normalXY P) v
        HasFDerivAt (polarBlock P)
          ((D.comp (ContinuousLinearMap.fst ℝ (ℝ × ℝ) (ℝ × ℝ))).prod
            (ContinuousLinearMap.snd ℝ (ℝ × ℝ) (ℝ × ℝ))) (v,(phase,angular)) ∧
          jac D = R P ‖u‖ * deriv (R P) ‖u‖ * K P ‖u‖ / ‖u‖)),
    (`B7SpliceRankRead, ``host_read, ← `(
      ∀ {S Q : LevelTree} {n m : ℕ} {B' : StageBase S n} {B : StageBase Q m}
        {s' : SeamIndex S n} {s : SeamIndex Q m} {P : Scale} {r η : ℝ}
        (C' : SeamCollar B' s') (C : SeamCollar B s), Fits P C' C r η →
        ∀ (τ θ : ℝ) {x : Stage S n}, x ∈ patch C' η τ θ →
          formula C' C P r η x ∈ (crossingPatch C τ).half.source ∧
            ((crossingPatch C τ).half (formula C' C P r η x)).val =
              hostOut P r (rimChart C' τ θ x).val)),
    (`B7SpliceRankRead, ``inner_read, ← `(
      ∀ {S Q : LevelTree} {n m : ℕ} {B' : StageBase S n} {B : StageBase Q m}
        {s' : SeamIndex S n} {s : SeamIndex Q m} {P : Scale} {r η : ℝ}
        (C' : SeamCollar B' s') (C : SeamCollar B s), Fits P C' C r η →
        ∀ (τ θ : ℝ) {x : Stage S n}, x ∈ inner C' P η τ θ →
          x ∈ B7RimGerm.sourceDomain C' C τ θ r P.c ∧
            formula C' C P r η x = B7RimGerm.localFormula C' C τ θ r P.c x)),
    (`B7SpliceRankManifold, ``outer_smooth_left_inverse, ← `(
      ∀ {S Q : LevelTree} {n m : ℕ} {B' : StageBase S n} {B : StageBase Q m}
        {s' : SeamIndex S n} {s : SeamIndex Q m} {P : Scale} {r η : ℝ}
        (C' : SeamCollar B' s') (C : SeamCollar B s), Fits P C' C r η →
        ∀ (τ θ : ℝ) (A' : SmoothStage S n) (A : SmoothStage Q m),
        (crossingPatch C τ).half ∈ A.charts.atlas →
        ∀ {x : Stage S n}, x ∈ outer C' η τ θ →
          letI := A'.charts
          letI := A.charts
          ∃ L : Stage Q m → E4,
            ContMDiffAt (𝓡∂ 4) (𝓘(ℝ,E4)) ∞ L (formula C' C P r η x) ∧
            (rimChart C' τ θ).extend (𝓡∂ 4) =ᶠ[𝓝 x] L ∘ formula C' C P r η)),
    (`B7SpliceRankAtlas, ``physicalBoundary_read, ← `(
      ∀ {S Q : LevelTree} {n m : ℕ} {B' : StageBase S n} {B : StageBase Q m}
        {s' : SeamIndex S n} {s : SeamIndex Q m} {P : Scale} {r η : ℝ}
        (C' : SeamCollar B' s') (C : SeamCollar B s), Fits P C' C r η →
        ∀ (τ θ : ℝ) {x : Stage S n}, x ∈ patch C' η τ θ →
          (x ∈ physicalBoundary S n ↔ (rimChart C' τ θ x).val 0 = 0) ∧
            formula C' C P r η x ∉ physicalBoundary Q m)),
    (`B7SpliceRankManifold, ``rankTarget_holds, ← `(
      ∀ {S Q : LevelTree} {n m : ℕ} {B' : StageBase S n} {B : StageBase Q m}
        {s' : SeamIndex S n} {s : SeamIndex Q m} {P : Scale} {r η : ℝ}
        (C' : SeamCollar B' s') (C : SeamCollar B s), Fits P C' C r η →
        ∀ (A' : SmoothStage S n) (A : SmoothStage Q m),
          (∀ τ θ, rimChart C' τ θ ∈ A'.charts.atlas) →
          (∀ τ, (crossingPatch C τ).half ∈ A.charts.atlas) →
          letI := A'.charts
          letI := A.charts
          ContMDiffOn (𝓡∂ 4) (𝓡∂ 4) ∞ (formula C' C P r η) (domain C' η) ∧
            ∀ x ∈ domain C' η, Injective (mfderiv (𝓡∂ 4) (𝓡∂ 4) (formula C' C P r η) x))),
    (`B7SpliceRankManifold, ``originalRankTarget_holds, ← `(
      ∀ (h41 : theorem41Strong) {Q : LevelTree} (G : GeometricTower Q 3) (pin : BlockPin G)
        (p : PortIndex Q 0) {P : Scale} {η : ℝ},
        let C' := placementSourceCollar h41 G pin p
        let C := placementHostCollar Q p
        Fits P C' C (placedRadius p) η →
        ∀ (A' : SmoothStage (B7GraftSource.theorem42Tree h41 G pin) 3) (A : SmoothStage Q 3),
          (∀ τ θ, rimChart C' τ θ ∈ A'.charts.atlas) →
          (∀ τ, (crossingPatch C τ).half ∈ A.charts.atlas) →
          letI := A'.charts
          letI := A.charts
          ContMDiffOn (𝓡∂ 4) (𝓡∂ 4) ∞ (formula C' C P (placedRadius p) η) (domain C' η) ∧
            ∀ x ∈ domain C' η,
              Injective (mfderiv (𝓡∂ 4) (𝓡∂ 4) (formula C' C P (placedRadius p) η) x))),
    (`B7SpliceRankAtlas, ``canonicalOriginal_eq_on_rim, ← `(
      ∀ {Q : LevelTree} {P : Scale} {η : ℝ} (h41 : theorem41Strong) (G : GeometricTower Q 3)
        (pin : BlockPin G) (p : PortIndex Q 0),
        Fits P (ActualExplicitSeam.collar (B7RimGerm.graftPortSeam Q
          (B7Theorem42Actual.ChildTree h41 G pin) 2 p))
          (ActualExplicitSeam.collar (B7RimGerm.originalPortSeam Q 2 p)) (placedRadius p) η →
        ∀ τ θ : ℝ,
          let C' := ActualExplicitSeam.collar (B7RimGerm.graftPortSeam Q
            (B7Theorem42Actual.ChildTree h41 G pin) 2 p)
          let C := ActualExplicitSeam.collar (B7RimGerm.originalPortSeam Q 2 p)
          let x := C'.Γ (B7RimGerm.rimPoint (B7RimGerm.graftPortSeam Q
            (B7Theorem42Actual.ChildTree h41 G pin) 2 p).delta τ θ)
          formula C' C P (placedRadius p) η x = (B7Theorem42Actual.actualPlacement h41 G pin).I.into x))]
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

  let modules := #[`B7SpliceRankTarget, `B7SpliceRankModel, `B7SpliceRankRead,
    `B7SpliceRankBlock, `B7SpliceRankManifold, `B7SpliceRankAtlas]
  let allowed := #[`propext, `Classical.choice, `Quot.sound]
  let mut roots : Array Name := #[]
  for moduleName in modules do
    let some idx := env.getModuleIdx? moduleName | throwError "Missing import {moduleName}"
    let some data := env.header.moduleData[idx.toNat]? | throwError "Missing module data {moduleName}"
    let mut owned : Nat := 0
    for name in data.constNames do
      let some origin := env.getModuleIdxFor? name | throwError "Missing owned origin {name}"
      let some info := env.find? name | throwError "Missing owned constant {name}"
      if origin.toNat != idx.toNat then
        -- Lean may serialize a lazily generated equation again in a consumer.
        -- Accept the extra export only if its original owner is in this audit
        -- and its raw type, body and safety flags equal the audited declaration.
        let some raw := data.constants.find? (fun decl => decl.name == name)
          | throwError "Missing raw duplicate {name}"
        unless modules.any (fun mod => (env.getModuleIdx? mod).map ModuleIdx.toNat == some origin.toNat) &&
            raw.isTheorem && info.isTheorem && raw.type == info.type &&
            raw.levelParams == info.levelParams && raw.value? true == info.value? true &&
            !raw.isUnsafe && !raw.isPartial do
          throwError "Unexpected owned origin or different duplicate for {name}"
        logInfo m!"IDENTICAL_GENERATED_EXPORT {moduleName} {name}"
      else
        if info.isAxiom || info.isUnsafe || info.isPartial ||
            (Lean.Compiler.getImplementedBy? env name).isSome then
          throwError "Unaccepted owned declaration {name}"
        let axioms ← collectAxioms name
        unless axioms.all allowed.contains do
          throwError "Nonstandard transitive axioms for {name}: {axioms}"
        logInfo m!"OWNED_PASS {name} private={isPrivateName name} axioms={axioms}"
        roots := roots.push name
        owned := owned + 1
    logInfo m!"MODULE_PASS {moduleName} owned={owned}"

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
    (`B7SectorRank, ``B7SectorSplice.normal_cartesian_det),
    (`B7SectorRank, ``B7SectorSplice.normal_full_rank),
    (`B7SectorPaste, ``B7SectorSplice.formula_rep),
    (`B7SectorNormal, ``B7SectorSplice.normal_near),
    (`B7FullRimCoordinates, ``B7FullRim.eq_shift_of_collar),
    (`B7FullRimPlacement, ``B7FullRim.placementSourceCollar),
    (`B7FullRimPlacement, ``B7FullRim.placedFullMap_eq_placement_on_rim),
    (`B7RimBoundary, ``B7RimGerm.localFormula_contMDiffOn),
    (`B7RimManifoldDerivative, ``B7RimGerm.localFormula_mfderiv_injective),
    (`SSRimCharts, ``SSRimCharts.rimChart_apply_val),
    (`SSRimRounding, ``SSRimRounding.rim_height),
    (`ChartFamily, ``AmbientPatch.half_apply),
    (`ActualExplicitSeamAtlas, ``ActualExplicitSeam.rim_mem_atlas),
    (`ActualExplicitSeamAtlas, ``ActualExplicitSeam.crossing_mem_atlas),
    (`Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff, ``ContDiffAt.to_localInverse)]
  for (moduleName, name) in suppliers do
    let some idx := env.getModuleIdx? moduleName | throwError "Missing supplier module {moduleName}"
    unless visited.contains name &&
        (env.getModuleIdxFor? name).map ModuleIdx.toNat == some idx.toNat do
      throwError "Missing genuine supplier {name}"
    logInfo m!"SUPPLIER_PASS {moduleName} {name}"
  logInfo m!"INHERITED_RUNTIME_OVERRIDES {overrides}"
  logInfo m!"CLOSURE_PASS owned={roots.size} constants={visited.size} axioms={axioms.toList}"
