import B7RimManifoldDerivative
import B7RimGraftMark
import B7RimRay
import Lean

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxRecDepth 4096
set_option backward.isDefEq.respectTransparency false

open Lean Elab Command
open Set Filter Topology Function
open scoped Manifold ContDiff
open Poincare4D Poincare4D.B7RimGerm
open Poincare4D.SmoothStageLead Poincare4D.SSRimCharts
open Poincare4D.FiniteBranchingPlumbingTower (LevelTree PortIndex)
open Poincare4D.PlacementContractR3 (Stage SmoothStage RootTorus rootMark physicalBoundary)
open Poincare4D.GlobalSelfPlumbing (Ambient normalRadius)
open Poincare4D.InteriorHalfSpace (E4)
open Poincare4D.SSLeafCrossing (crossingSrc crossingPatch)
open Poincare4D.Thm51Rows34 (castTorus)

run_cmd do
  unless Lean.versionString == "4.35.0" do
    throwError "Unexpected Lean version {Lean.versionString}"
  let env := (← getEnv).setExporting false
  let contracts : Array (Name × Name × TSyntax `term) := #[
    (`B7RimNormalForm, ``hostCoordinates_fderiv_injective, ← `(
      ∀ {r c θ : ℝ}, c ≠ 0 → ∀ {w : E4}, w ∈ polarSource r c θ →
        Injective (fderiv ℝ (hostCoordinates r c) w))),
    (`B7RimEmbedding, ``localMap_embedding, ← `(
      ∀ {S Q : LevelTree} {n m : ℕ} {B' : StageBase S n} {B : StageBase Q m}
        {s' : SeamIndex S n} {s : SeamIndex Q m}
        (C' : SeamCollar B' s') (C : SeamCollar B s) (τ θ r c : ℝ),
        c ≠ 0 → IsEmbedding (localMap C' C τ θ r c))),
    (`B7RimBoundary, ``targetModel_image_and_boundary, ← `(
      ∀ {S Q : LevelTree} {n m : ℕ} {B' : StageBase S n} {B : StageBase Q m}
        {s' : SeamIndex S n} {s : SeamIndex Q m}
        (C' : SeamCollar B' s') (C : SeamCollar B s) (τ θ r c : ℝ),
        c ≠ 0 →
        ∃ V : Set Ambient, IsOpen V ∧ V ⊆ crossingSrc C τ ∧
          range (targetModel C' C τ θ r c) = {q ∈ V | 0 ≤ defining r c q} ∧
          targetModel C' C τ θ r c '' {x | (x : Stage S n) ∈ physicalBoundary S n} =
            {q ∈ V | defining r c q = 0} ∧
          ∀ q ∈ V, fderiv ℝ (defining r c) q ≠ 0)),
    (`B7RimBoundary, ``localFormula_contMDiffOn, ← `(
      ∀ {S Q : LevelTree} {n m : ℕ} {B' : StageBase S n} {B : StageBase Q m}
        {s' : SeamIndex S n} {s : SeamIndex Q m}
        (C' : SeamCollar B' s') (C : SeamCollar B s) (τ θ r c : ℝ)
        (A' : SmoothStage S n) (A : SmoothStage Q m),
        rimChart C' τ θ ∈ A'.charts.atlas → (crossingPatch C τ).half ∈ A.charts.atlas →
          letI := A'.charts
          letI := A.charts
          ContMDiffOn (𝓡∂ 4) (𝓡∂ 4) ∞ (localFormula C' C τ θ r c) (sourceDomain C' C τ θ r c))),
    (`B7RimManifoldDerivative, ``localFormula_mfderiv_injective, ← `(
      ∀ {S Q : LevelTree} {n m : ℕ} {B' : StageBase S n} {B : StageBase Q m}
        {s' : SeamIndex S n} {s : SeamIndex Q m}
        (C' : SeamCollar B' s') (C : SeamCollar B s) (τ θ r c : ℝ),
        c ≠ 0 → ∀ (A' : SmoothStage S n) (A : SmoothStage Q m),
        rimChart C' τ θ ∈ A'.charts.atlas → (crossingPatch C τ).half ∈ A.charts.atlas →
          ∀ x : sourceDomain C' C τ θ r c,
          letI := A'.charts
          letI := A.charts
          Injective (mfderiv (𝓡∂ 4) (𝓡∂ 4) (localFormula C' C τ θ r c) x.val))),
    (`B7RimMarking, ``targetModel_on_seam, ← `(
      ∀ {S Q : LevelTree} {n m : ℕ} {B' : StageBase S n} {B : StageBase Q m}
        {s' : SeamIndex S n} {s : SeamIndex Q m}
        (C' : SeamCollar B' s') (C : SeamCollar B s) (τ θ r c : ℝ)
        {q : Ambient}, q ∈ rimSrc C' τ θ →
        ∀ (h : C'.Γ q ∈ sourceDomain C' C τ θ r c),
        q.1.im = 0 → ‖q.2‖ ≤ s'.delta →
          targetModel C' C τ θ r c ⟨C'.Γ q,h⟩ =
            ((q.1.re : ℂ), polar (r - c * (s'.delta - ‖q.2‖) ^ (2/3 : ℝ)) (argNear θ q.2)))),
    (`B7RimSupport, ``exists_relative_support, ← `(
      ∀ {S Q : LevelTree} {n m : ℕ} {B' : StageBase S n} {B : StageBase Q m}
        {s' : SeamIndex S n} {s : SeamIndex Q m}
        (C' : SeamCollar B' s') (C : SeamCollar B s),
        s'.d = 0 → s.d = 0 → ∀ (τ θ r c : ℝ), 0 < r → r < s.delta → c ≠ 0 →
          ∃ U : Set (Stage S n), IsOpen U ∧ C'.Γ (rimPoint s'.delta τ θ) ∈ U ∧
            ∃ hU : U ⊆ sourceDomain C' C τ θ r c, ∀ x (hx : x ∈ U),
              x ∉ range (rootMark S n) ∧ x ∉ normalZeroSection C' ∧
              localMap C' C τ θ r c ⟨x,hU hx⟩ ∉ range (rootMark Q m) ∧
              localMap C' C τ θ r c ⟨x,hU hx⟩ ∉ normalZeroSection C)),
    (`B7RimGraftMark, ``graftPortSeam_childMark, ← `(
      ∀ (Q : LevelTree) (T : PortIndex Q 0 → LevelTree) (n : ℕ)
        (a : PortIndex Q 0) (x : RootTorus (T a)),
        (graftPortSeam Q T n a).childMark (castTorus (graftPortSeam_count Q T n a).symm x) =
          B7GraftSource.into Q T a n (rootMark (T a) n x))),
    (`B7RimRay, ``affineTrace_derivative_obstruction, ← `(
      ∀ {F : E4 → Ambient} {L : E4 →L[ℝ] Ambient} (r k τ θ : ℝ),
        HasFDerivWithinAt F L (range (𝓡∂ 4)) (rimCoordinates τ θ) →
        F ∘ seamRay τ θ =ᶠ[𝓝[Ici (0 : ℝ)] (0 : ℝ)] affineTrace r k τ θ →
        ¬ Injective L))]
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

  let modules := #[`B7RimNormalForm, `B7RimActual, `B7RimEmbedding, `B7RimSectors,
    `B7RimMarking, `B7RimBoundary, `B7RimManifoldDerivative, `B7RimSupport, `B7RimRay, `B7RimGraftMark]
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
    (`SSRimCharts, ``rimChart_apply_val), (`SSRimCharts, ``polar_argNear),
    (`SSRimCompat, ``SSRimCompat.contDiffAt_argNear), (`SSLeafPow, ``SSLeafPow.arg_pow23),
    (`SSRimRounding, ``SSRimRounding.rim_height), (`SSLeafCrossing, ``crossingPatch),
    (`ChartFamily, ``AmbientPatch.half_apply), (`SSLeafCarrier, ``SSLeafCarrier.childMark_eq_parentMark),
    (`B7GraftTree, ``B7GraftSource.children_root), (`B7GraftStage, ``B7GraftSource.into_block)]
  for (moduleName, name) in suppliers do
    let some idx := env.getModuleIdx? moduleName | throwError "Missing supplier module {moduleName}"
    unless visited.contains name &&
        (env.getModuleIdxFor? name).map ModuleIdx.toNat == some idx.toNat do
      throwError "Missing genuine supplier {name}"
    logInfo m!"SUPPLIER_PASS {moduleName} {name}"
  logInfo m!"INHERITED_RUNTIME_OVERRIDES {overrides}"
  logInfo m!"CLOSURE_PASS owned={roots.size} constants={visited.size} axioms={axioms.toList}"
