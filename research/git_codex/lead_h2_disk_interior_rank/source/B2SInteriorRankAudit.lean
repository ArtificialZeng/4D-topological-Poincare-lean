import B2SInteriorRank
import Lean

set_option autoImplicit false

open Lean Elab Command
open Set Metric Function Filter Topology
open scoped ContDiff Manifold
open Poincare4D.B2S

example : EuclideanNormalFillingInput =
    (∀ D : DiskInput (ℂ × ℂ), Nonempty (EuclideanNormalDisk D)) := rfl

/-- Literal source-side handoff for the next relative self-transversality step. -/
example (D : DiskInput E4) (F : ℂ → E4)
    (hF : ContMDiff 𝓘(ℝ,ℂ) 𝓘(ℝ,E4) ∞ F)
    (hboundary : ∀ z : Poincare4D.B2S.Circle, F z.val = D.F z.val)
    (himage : F '' closedBall (0 : ℂ) 1 ⊆ D.V \ D.A)
    (N : Set ℂ) (hN : IsOpen N) (hSN : sphere (0 : ℂ) 1 ⊆ N)
    (hrank : ∀ z ∈ N, Injective (mfderiv 𝓘(ℝ,ℂ) 𝓘(ℝ,E4) F z)) :
    let S := closedBall (0 : ℂ) 1
    ∃ (g : ℂ → E4) (W : Set ℂ) (r : ℝ) (U : Set ℂ),
      ContMDiff 𝓘(ℝ,ℂ) 𝓘(ℝ,E4) ∞ g ∧ IsCompact S ∧
      (∀ z ∈ S, Injective (fderiv ℝ g z)) ∧ MapsTo g S (D.V \ D.A) ∧
      IsOpen U ∧ U = ball (0 : ℂ) r ∧ 0 < r ∧ r < 1 ∧
      (∀ z, z ∈ S \ U ↔ r ≤ ‖z‖ ∧ ‖z‖ ≤ 1) ∧
      IsCompact (S \ U) ∧ InjOn g (S \ U) ∧
      IsOpen W ∧ sphere (0 : ℂ) 1 ⊆ W ∧ S \ U ⊆ W ∧
      (∀ z ∈ W, g =ᶠ[𝓝 z] F) := by
  obtain ⟨g, W, r, hg, himg, hRank, hW, hSW, hEq, _hB, hr0, hr1, hC, hCW, hi⟩ :=
    exists_euclidean_rank_disk_with_protected_annulus D F hF hboundary himage N hN hSN hrank
  refine ⟨g, W, r, ball 0 r, hg, isCompact_closedBall _ _, ?_, ?_, isOpen_ball, rfl,
    hr0, hr1, ?_, hC, hi, hW, hSW, hCW, hEq⟩
  · intro z hz
    have h := hRank z hz
    rw [mfderiv_eq_fderiv] at h
    exact h
  · intro z hz
    exact himg (mem_image_of_mem g hz)
  · intro z
    simp only [Set.mem_sdiff, mem_closedBall, mem_ball, dist_zero_right, not_lt, and_comm]

run_cmd do
  unless Lean.versionString == "4.35.0" do
    throwError "Unexpected Lean version {Lean.versionString}"
  let env := (← getEnv).setExporting false
  let moduleName := `B2SInteriorRank
  let some idx := env.getModuleIdx? moduleName | throwError "Missing module {moduleName}"
  let some data := env.header.moduleData[idx.toNat]? | throwError "Missing module data {moduleName}"
  let contracts : Array (Name × TSyntax `term) := #[
    (`Poincare4D.B2S.exists_euclidean_rank_disk_with_protected_annulus, ← `(
      ∀ (D : DiskInput (ℂ × ℂ)) (F : ℂ → ℂ × ℂ),
        ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ × ℂ) ∞ F →
        (∀ z : Metric.sphere (0 : ℂ) 1, F z.val = D.F z.val) →
        F '' Metric.closedBall (0 : ℂ) 1 ⊆ D.V \ D.A →
        ∀ N : Set ℂ, IsOpen N → Metric.sphere (0 : ℂ) 1 ⊆ N →
        (∀ z ∈ N, Injective (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ × ℂ) F z)) →
        ∃ (g : ℂ → ℂ × ℂ) (W : Set ℂ) (r : ℝ),
          ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ × ℂ) ∞ g ∧
          g '' Metric.closedBall (0 : ℂ) 1 ⊆ D.V \ D.A ∧
          (∀ z ∈ Metric.closedBall (0 : ℂ) 1,
            Injective (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ × ℂ) g z)) ∧
          IsOpen W ∧ Metric.sphere (0 : ℂ) 1 ⊆ W ∧
          (∀ z ∈ W, g =ᶠ[𝓝 z] F) ∧
          (∀ z : Metric.sphere (0 : ℂ) 1, g z.val = D.F z.val) ∧
          0 < r ∧ r < 1 ∧
          IsCompact (Metric.closedBall (0 : ℂ) 1 \ Metric.ball 0 r) ∧
          Metric.closedBall (0 : ℂ) 1 \ Metric.ball 0 r ⊆ W ∧
          InjOn g (Metric.closedBall (0 : ℂ) 1 \ Metric.ball 0 r)))]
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
      throwError "Exact type mismatch {name}: {info.type} vs {expected}"
    logInfo m!"EXACT_TYPE_PASS {name}"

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

  let suppliers : Array (Name × Array Name × Bool) := #[
    (`B2SLocalStatements, #[`Poincare4D.B2S.DiskInput,
      `Poincare4D.B2S.DiskInput.boundary_embedding,
      `Poincare4D.B2S.DiskInput.closed, `Poincare4D.B2S.DiskInput.open_V], true),
    (`B2SLocalStatements, #[`Poincare4D.B2S.B2S5Disk], false),
    (`B2SDiskReparam, #[`Poincare4D.B2S.EuclideanNormalDisk,
      `Poincare4D.B2S.EuclideanNormalFillingInput], false),
    (`CompactImmersionStability,
      #[`Poincare4D.ManifoldRelativeImmersion.euclidean_repair_preserving_compact], true),
    (`Mathlib.Analysis.Normed.Module.ContinuousInverse,
      #[`ContinuousLinearMap.HasLeftInverse.of_injective_of_finiteDimensional], true),
    (`Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff,
      #[`ContDiffAt.toOpenPartialHomeomorph, `ContDiffAt.mem_toOpenPartialHomeomorph_source], true),
    (`Mathlib.Topology.Compactness.Compact, #[`generalized_tube_lemma], true),
    (`Mathlib.Topology.MetricSpace.Thickening, #[`IsCompact.exists_thickening_subset_open], true),
    (`Mathlib.Geometry.Manifold.MFDeriv.NormedSpace, #[`mfderiv_eq_fderiv], true)]
  for (supplier, names, used) in suppliers do
    let some supplierIdx := env.getModuleIdx? supplier | throwError "Missing import {supplier}"
    for name in names do
      unless (env.getModuleIdxFor? name).map ModuleIdx.toNat == some supplierIdx.toNat do
        throwError "Unexpected supplier origin {name}"
      unless visited.contains name == used do
        throwError "Unexpected proof-closure use {name}"
    logInfo m!"SUPPLIER_PASS {supplier} proofDependency={used} {names}"

  logInfo m!"INHERITED_RUNTIME_OVERRIDES {runtimeOverrides}"
  logInfo m!"CLOSURE_PASS owned={roots.size} constants={visited.size} axioms={axioms.toList}"
