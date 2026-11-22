import B7SectorOriginal
import Lean

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxRecDepth 4096
set_option backward.isDefEq.respectTransparency false

open Lean Elab Command
open Set Filter Topology Function
open scoped ContinuousMap ContDiff
open Poincare4D Poincare4D.B7SectorSplice Poincare4D.SmoothStageLead
open Poincare4D.B7Theorem42Actual
open Poincare4D.FiniteBranchingPlumbingTower (LevelTree PortIndex)
open Poincare4D.PlacementContractR3 (Stage GeometricTower physicalBoundary rootMark)
open Poincare4D.GlobalSelfPlumbing (Ambient)
open Poincare4D.Row4Design (theorem41Strong)
open Poincare4D.Thm51Rows34.R2 (BlockPin)
open Poincare4D.B7RimGerm (graftPortSeam originalPortSeam radialDepth normalZeroSection)
open Poincare4D.B7FullRim (placementSourceCollar placementHostCollar placedRadius)
open Poincare4D.SSRimCharts (forwardNormal polar)

run_cmd do
  unless Lean.versionString == "4.35.0" do
    throwError "Unexpected Lean version {Lean.versionString}"
  let env := (← getEnv).setExporting false
  let contracts : Array (Name × Name × TSyntax `term) := #[
    (`B7SectorRadial, ``hasDerivAt_R, ← `(
      ∀ (P : Scale) {s : ℝ}, 0 < s → HasDerivAt (R P)
        ((1 - cutoff P s) * (P.c * ((2/3 : ℝ) * s ^ ((2/3 : ℝ)-1))) +
          cutoff P s * P.lam + deriv (cutoff P) s * (P.lam * s - P.c * s ^ (2/3 : ℝ))) s)),
    (`B7SectorNormal, ``normal_near, ← `(
      ∀ (P : Scale) {u : ℂ}, u ∈ SSLeafPow.sector → ‖u‖ ≤ P.a →
        normal P u = B7RimGerm.Y P.c (SSLeafPow.pow23 u))),
    (`B7SectorNormal, ``normal_far, ← `(
      ∀ (P : Scale) (δ : ℝ) (q : Ambient), P.b ≤ ‖forwardNormal δ q‖ →
        normal P (forwardNormal δ q) = (P.lam : ℂ) * radialDepth δ q)),
    (`B7SectorRank, ``normal_cartesian_det, ← `(
      ∀ (P : Scale) {u : ℂ}, u ∈ SSLeafPow.sector → u ≠ 0 →
        jac (fderiv ℝ (normalXY P) (Complex.equivRealProdCLM u)) =
          R P ‖u‖ * deriv (R P) ‖u‖ * K P ‖u‖ / ‖u‖)),
    (`B7SectorCollar, ``B7SectorSplice.overlap, ← `(
      ∀ {S Q : LevelTree} {n m : ℕ} {B' : StageBase S n} {B : StageBase Q m}
        {s' : SeamIndex S n} {s : SeamIndex Q m} {P : Scale} {r η : ℝ}
        (C' : SeamCollar B' s') (C : SeamCollar B s), Fits P C' C r η →
        ∀ {q p : Ambient}, q ∈ tube C' η → p ∈ tube C' η → C'.Γ q = C'.Γ p →
          C.Γ (lift P s'.delta r q) = C.Γ (lift P s'.delta r p))),
    (`B7SectorPaste, ``rounded_agreement, ← `(
      ∀ {S Q : LevelTree} {n m : ℕ} {B' : StageBase S n} {B : StageBase Q m}
        {s' : SeamIndex S n} {s : SeamIndex Q m} {P : Scale} {r η : ℝ}
        (C' : SeamCollar B' s') (C : SeamCollar B s), Fits P C' C r η →
        ∀ {q : Ambient}, q ∈ tube C' η → ‖forwardNormal s'.delta q‖ ≤ P.a →
          ∃ h : C'.Γ q ∈ B7FullRim.fullDomain C' C r P.c,
            formula C' C P r η (C'.Γ q) =
              B7FullRim.fullMap C' C r P.c P.c_pos.ne' ⟨C'.Γ q,h⟩)),
    (`B7SectorEmbedding, ``spliceMap_embedding, ← `(
      ∀ {S Q : LevelTree} {n m : ℕ} {B' : StageBase S n} {B : StageBase Q m}
        {s' : SeamIndex S n} {s : SeamIndex Q m} {P : Scale} {r η : ℝ}
        (C' : SeamCollar B' s') (C : SeamCollar B s) (F : Fits P C' C r η),
          IsEmbedding (spliceMap C' C F))),
    (`B7SectorMarks, ``lift_on_seam, ← `(
      ∀ {P : Scale} {δ r : ℝ} {q : Ambient}, q.1.im = 0 → ‖q.2‖ ≤ δ →
        lift P δ r q = ((q.1.re : ℂ), ((r - R P (δ - ‖q.2‖)) / ‖q.2‖) • q.2))),
    (`B7SectorActual, ``placedSplice_eq_placement_on_rim, ← `(
      ∀ (h41 : theorem41Strong) {Q : LevelTree} (G : GeometricTower Q 3) (pin : BlockPin G)
        (p : PortIndex Q 0) {B' : StageBase (B7GraftSource.theorem42Tree h41 G pin) 3}
        (C' : SeamCollar B' (graftPortSeam Q (ChildTree h41 G pin) 2 p)) {P : Scale} {η : ℝ}
        (F : Fits P C' (placementHostCollar Q p) (placedRadius p) η) (τ θ : ℝ),
        let q := B7RimGerm.rimPoint (graftPortSeam Q (ChildTree h41 G pin) 2 p).delta τ θ
        placedSplice h41 G pin p C' F ⟨C'.Γ q, ⟨q,
          rim_in_tube C' (P.a_pos.trans (P.a_lt_b.trans F.b_lt)) τ θ,rfl⟩⟩ =
          (actualPlacement h41 G pin).I.into (C'.Γ q))),
    (`B7SectorOriginal, ``originalSpliceTarget_holds, ← `(
      ∀ (h41 : theorem41Strong) {Q : LevelTree} (G : GeometricTower Q 3) (pin : BlockPin G)
        (p : PortIndex Q 0),
        let C' := placementSourceCollar h41 G pin p
        let C := placementHostCollar Q p
        let r := (originalPortSeam Q 2 p).delta / 2
        ∃ (P : Scale) (η : ℝ), P.lam = half Q p ∧ Fits P C' C r η ∧ IsOpen (domain C' η) ∧
          ∃ f : C(domain C' η, Stage Q 3), IsEmbedding f ∧
            (∀ (q : Ambient) (hq : q ∈ tube C' η),
              f ⟨C'.Γ q,⟨q,hq,rfl⟩⟩ =
                C.Γ (lift P (graftPortSeam Q (ChildTree h41 G pin) 2 p).delta r q)) ∧
            (∀ x, f x ∉ physicalBoundary Q 3) ∧
            IsOpen (relativeDomain C' C P r η) ∧
            (∀ x ∈ relativeDomain C' C P r η,
              x ∉ range (rootMark (B7GraftSource.theorem42Tree h41 G pin) 3) ∧
              x ∉ normalZeroSection C' ∧ formula C' C P r η x ∉ range (rootMark Q 3) ∧
              formula C' C P r η x ∉ normalZeroSection C) ∧
            (∀ τ θ,
              let x := C'.Γ (B7RimGerm.rimPoint (graftPortSeam Q (ChildTree h41 G pin) 2 p).delta τ θ)
              ∃ hx : x ∈ relativeDomain C' C P r η,
                f ⟨x,hx.1.1⟩ = (actualPlacement h41 G pin).I.into x)))]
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

  let modules := #[`B7SectorRadial, `B7SectorNormal, `B7SectorRank, `B7SectorCollar,
    `B7SectorPaste, `B7SectorMarks, `B7SectorEmbedding, `B7SectorActual, `B7SectorOriginal]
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
    (`Mathlib.Analysis.SpecialFunctions.SmoothTransition, ``Real.smoothTransition.monotone),
    (`B7RimSectors, ``B7RimGerm.targetNormal_polar),
    (`B7RimSectors, ``B7RimGerm.originalNormal_polar),
    (`SSRimCompat, ``SSRimCompat.contDiffAt_argNear),
    (`SmoothStageTargets, ``SeamCollar.emb),
    (`SmoothStageTargets, ``SeamCollar.seam),
    (`SmoothStageTargets, ``SeamCollar.boundary),
    (`B7FullRimCoordinates, ``B7FullRim.collar_shift),
    (`B7FullRimCoordinates, ``B7FullRim.eq_shift_of_collar),
    (`B7FullRimPaste, ``B7FullRim.fullMap_rep),
    (`B7FullRimPlacement, ``B7FullRim.placedFullMap_eq_placement_on_rim),
    (`B7Theorem42ActualPlacement, ``actualPlacement)]
  for (moduleName, name) in suppliers do
    let some idx := env.getModuleIdx? moduleName | throwError "Missing supplier module {moduleName}"
    unless visited.contains name &&
        (env.getModuleIdxFor? name).map ModuleIdx.toNat == some idx.toNat do
      throwError "Missing genuine supplier {name}"
    logInfo m!"SUPPLIER_PASS {moduleName} {name}"
  logInfo m!"INHERITED_RUNTIME_OVERRIDES {overrides}"
  logInfo m!"CLOSURE_PASS owned={roots.size} constants={visited.size} axioms={axioms.toList}"
