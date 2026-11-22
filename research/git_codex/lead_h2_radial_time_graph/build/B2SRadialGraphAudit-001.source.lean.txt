import B2SRadialVelocity
import Lean

set_option autoImplicit false

open Lean Elab Command
open Set Metric Function Topology Manifold Bundle
open scoped ContDiff Manifold
open Poincare4D.B2S

attribute [local instance] finrank_real_complex_fact'

example {L : Type} [TopologicalSpace L] [ChartedSpace E4 L]
    {D : DiskInput L} (R : RadialDisk D) (r t : ℝ) (z : Poincare4D.B2S.Circle) :
    radialMovie R r (t, z) = R.G ((r + (1-r) * Real.smoothTransition t) • z.val) ∧
    radialMovieGraph R r (t, z) = (t, radialMovie R r (t, z)) ∧
    (radialGraphVelocity R r (t, z)).1 = radialMovieGraph R r (t, z) := ⟨rfl, rfl, rfl⟩

example {L : Type} [TopologicalSpace L] [ChartedSpace E4 L]
    {D : DiskInput L} (R : RadialDisk D) (r t : ℝ) (z : Poincare4D.B2S.Circle) :
    (radialGraphVelocity R r (t, z)).2.2 =
      mfderiv 𝓘(ℝ,ℝ) 𝓘(ℝ,E4) (fun s : ℝ => radialMovie R r (s, z)) t 1 :=
  radialMovieVelocity_eq_time_derivative R r (t, z)

/-- The frozen circle and terminal formulas on the actual chart and movie. -/
example (L : Type) [TopologicalSpace L] [ChartedSpace E4 L]
    [IsManifold 𝓘(ℝ,E4) ∞ L] [T2Space L] [SecondCountableTopology L]
    (D : DiskInput L) (R : RadialDisk D) :
    ∃ (r : ℝ) (e : OpenPartialHomeomorph E4 L),
      0 < r ∧ r < 1 ∧
      ContMDiffOn 𝓘(ℝ,E4) 𝓘(ℝ,E4) ∞ e e.source ∧
      ContMDiffOn 𝓘(ℝ,E4) 𝓘(ℝ,E4) ∞ e.symm e.target ∧
      e.target ⊆ D.V \ D.A ∧
      (∀ z : Poincare4D.B2S.Circle, (r • z.val, (0 : ℂ)) ∈ e.source) ∧
      (∀ z : Poincare4D.B2S.Circle, radialMovie R r (0, z) = e (r • z.val, 0)) ∧
      (∀ z : Poincare4D.B2S.Circle, radialMovie R r (1, z) = D.F z.val) ∧
      range (radialMovieGraph R r) ⊆ (univ : Set ℝ) ×ˢ (D.V \ D.A) ∧
      (∀ T : Set ℝ, IsCompact T →
        IsCompact (radialMovieGraph R r '' (T ×ˢ (univ : Set Poincare4D.B2S.Circle)))) ∧
      (∀ H : ℝ → L ≃ₘ⟮𝓘(ℝ,E4),𝓘(ℝ,E4)⟯ L,
        (∀ z : Poincare4D.B2S.Circle, H 1 (radialMovie R r (0, z)) = radialMovie R r (1, z)) →
        ∀ z : Poincare4D.B2S.Circle, H 1 (e (r • z.val, 0)) = D.F z.val) := by
  obtain ⟨r, e, hr0, hr1, he, hei, hes, hclosed, _, _, _, _, _, hs, hg, h0, h1⟩ :=
    exists_small_physical_radial_time_graph L D R
  have hcircle (z : Poincare4D.B2S.Circle) : (r • z.val, (0 : ℂ)) ∈ e.source := by
    have hz : r • z.val ∈ closedBall (0 : ℂ) r := by
      rw [mem_closedBall, dist_zero_right, norm_smul, Real.norm_of_nonneg hr0.le,
        mem_sphere_zero_iff_norm.mp z.property, mul_one]
    exact (hclosed _ hz).1
  refine ⟨r, e, hr0, hr1, he, hei, hes, hcircle, h0 0 le_rfl, h1 1 le_rfl,
    hg.trans (Set.prod_mono subset_rfl hs), fun _ hT => radialMovieGraph_compact_time R r hT, ?_⟩
  intro H hH z
  rw [← h0 0 le_rfl z, hH z, h1 1 le_rfl z]

run_cmd do
  unless Lean.versionString == "4.35.0" do
    throwError "Unexpected Lean version {Lean.versionString}"
  let env := (← getEnv).setExporting false
  let modules := #[`B2SRadialTimeGraph, `B2SRadialVelocity]
  let contracts : Array (Name × TSyntax `term) := #[
    (`Poincare4D.B2S.exists_small_physical_radial_time_graph, ← `(
      ∀ (L : Type) [TopologicalSpace L] [ChartedSpace (ℂ × ℂ) L]
        [IsManifold 𝓘(ℝ, ℂ × ℂ) ∞ L] [T2Space L] [SecondCountableTopology L]
        (D : DiskInput L) (R : RadialDisk D),
        ∃ (r : ℝ) (e : OpenPartialHomeomorph (ℂ × ℂ) L),
          0 < r ∧ r < 1 ∧
          ContMDiffOn 𝓘(ℝ, ℂ × ℂ) 𝓘(ℝ, ℂ × ℂ) ∞ e e.source ∧
          ContMDiffOn 𝓘(ℝ, ℂ × ℂ) 𝓘(ℝ, ℂ × ℂ) ∞ e.symm e.target ∧
          e.target ⊆ D.V \ D.A ∧
          (∀ z ∈ Metric.closedBall (0 : ℂ) r, (z, (0 : ℂ)) ∈ e.source ∧ e (z, 0) = R.G z) ∧
          ContMDiff ((𝓘(ℝ,ℝ)).prod (𝓡 1)) 𝓘(ℝ,ℂ × ℂ) ∞ (radialMovie R r) ∧
          (∀ t, IsSmoothEmbedding (𝓡 1) 𝓘(ℝ,ℂ × ℂ) ∞
            (fun z : Poincare4D.B2S.Circle => radialMovie R r (t, z))) ∧
          IsProperMap (radialMovieGraph R r) ∧
          IsSmoothEmbedding ((𝓘(ℝ,ℝ)).prod (𝓡 1))
            ((𝓘(ℝ,ℝ)).prod 𝓘(ℝ,ℂ × ℂ)) ∞ (radialMovieGraph R r) ∧
          IsCompact (R.G '' (Metric.closedBall (0 : ℂ) 1 \ Metric.ball 0 r)) ∧
          R.G '' (Metric.closedBall (0 : ℂ) 1 \ Metric.ball 0 r) ⊆ D.V \ D.A ∧
          range (radialMovieGraph R r) ⊆
            (univ : Set ℝ) ×ˢ (R.G '' (Metric.closedBall (0 : ℂ) 1 \ Metric.ball 0 r)) ∧
          (∀ t ≤ 0, ∀ z : Poincare4D.B2S.Circle, radialMovie R r (t, z) = e (r • z.val, 0)) ∧
          (∀ t ≥ 1, ∀ z : Poincare4D.B2S.Circle, radialMovie R r (t, z) = D.F z.val))),
    (`Poincare4D.B2S.radialGraphVelocity_smooth, ← `(
      ∀ {L : Type} [TopologicalSpace L] [ChartedSpace (ℂ × ℂ) L] {D : DiskInput L}
        [IsManifold 𝓘(ℝ,ℂ × ℂ) ∞ L] (R : RadialDisk D) (r : ℝ),
        ContMDiff ((𝓘(ℝ,ℝ)).prod (𝓡 1)) ((𝓘(ℝ,ℝ)).prod 𝓘(ℝ,ℂ × ℂ)).tangent
          ∞ (radialGraphVelocity R r))),
    (`Poincare4D.B2S.radialGraphVelocity_zero_of_plateau, ← `(
      ∀ {L : Type} [TopologicalSpace L] [ChartedSpace (ℂ × ℂ) L] {D : DiskInput L}
        (R : RadialDisk D) (r : ℝ) (p : ℝ × Poincare4D.B2S.Circle),
        p.1 ≤ 0 ∨ 1 ≤ p.1 →
        radialGraphVelocity R r p = (⟨radialMovieGraph R r p, 0⟩ :
          TangentBundle ((𝓘(ℝ,ℝ)).prod 𝓘(ℝ,ℂ × ℂ)) (ℝ × L))))]
  let binderInfos := fun (type : Expr) => Id.run do
    let mut type := type
    let mut infos : Array BinderInfo := #[]
    while let .forallE _ _ body info := type.consumeMData do
      infos := infos.push info
      type := body
    return infos
  for (name, syntaxType) in contracts do
    unless (env.getModuleIdxFor? name).isSome &&
        modules.contains (env.header.moduleNames[(env.getModuleIdxFor? name).get!.toNat]!) do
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

  let mut roots := #[]
  for mod in modules do
    let some idx := env.getModuleIdx? mod | throwError "Missing module {mod}"
    let some data := env.header.moduleData[idx.toNat]? | throwError "Missing module data {mod}"
    roots := roots ++ data.constNames
  let allowed := #[`propext, `Classical.choice, `Quot.sound]
  for name in roots do
    unless (env.getModuleIdxFor? name).isSome &&
        modules.contains (env.header.moduleNames[(env.getModuleIdxFor? name).get!.toNat]!) do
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
    (`B2SLocalStatements, #[`Poincare4D.B2S.RadialDisk,
      `Poincare4D.B2S.RadialDisk.rings, `Poincare4D.B2S.RadialDisk.immersion,
      `Poincare4D.B2S.RadialDisk.image_in, `Poincare4D.B2S.RadialDisk.boundary], true),
    (`B2SLocalStatements, #[`Poincare4D.B2S.AmbientCircle, `Poincare4D.B2S.B2S5Extend], false),
    (`B2SSmallSliceChart, #[`Poincare4D.B2S.exists_small_physical_planar_chart], true),
    (`Mathlib.Analysis.SpecialFunctions.SmoothTransition,
      #[`Real.smoothTransition.contDiff, `Real.smoothTransition.zero_of_nonpos,
        `Real.smoothTransition.one_of_one_le], true),
    (`Mathlib.Geometry.Manifold.Instances.Sphere,
      #[`contMDiff_coe_sphere, `injective_mvfderiv_subtypeVal_sphere], true),
    (`DifferentialGeometry.Topology.Manifold.ImmersionCriterion,
      #[`DifferentialGeometry.Topology.Manifold.isImmersion_of_injective_mfderiv], true),
    (`Mathlib.Topology.Maps.Proper.Basic,
      #[`isProperMap_of_comp_of_t2, `isProperMap_fst_of_compactSpace], true),
    (`Mathlib.Geometry.Manifold.MFDeriv.SpecificFunctions, #[`mfderiv_prod_eq_add_apply], true),
    (`Mathlib.Geometry.Manifold.ContMDiffMFDeriv,
      #[`ContMDiff.contMDiff_tangentMap, `contMDiff_equivTangentBundleProd_symm], true)]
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
