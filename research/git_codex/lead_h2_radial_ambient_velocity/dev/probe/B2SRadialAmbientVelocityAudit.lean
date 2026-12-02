import B2SRadialAmbientVelocity
import Lean

set_option autoImplicit false

open Lean Elab Command
open Set Metric Function Topology Manifold Bundle
open scoped ContDiff Manifold
open Poincare4D.B2S

attribute [local instance] finrank_real_complex_fact'

/-- The literal input to a future time-dependent flow. The projection of
the compact spacetime bound gives a single compact spatial bound. -/
example (L : Type) [TopologicalSpace L] [ChartedSpace E4 L]
    [IsManifold 𝓘(ℝ,E4) ∞ L] [T2Space L] [SecondCountableTopology L]
    (D : DiskInput L) (R : RadialDisk D) :
    ∃ (r : ℝ) (e : OpenPartialHomeomorph E4 L)
      (V : ℝ → (x : L) → TangentSpace 𝓘(ℝ,E4) x) (C : Set L),
      0 < r ∧ r < 1 ∧
      ContMDiffOn 𝓘(ℝ,E4) 𝓘(ℝ,E4) ∞ e e.source ∧
      ContMDiffOn 𝓘(ℝ,E4) 𝓘(ℝ,E4) ∞ e.symm e.target ∧
      (∀ z : Poincare4D.B2S.Circle, (r • z.val, (0 : ℂ)) ∈ e.source) ∧
      ContMDiff ((𝓘(ℝ,ℝ)).prod 𝓘(ℝ,E4)) (𝓘(ℝ,E4)).tangent ∞
        (fun q : ℝ × L => (⟨q.2, V q.1 q.2⟩ : TangentBundle 𝓘(ℝ,E4) L)) ∧
      IsCompact C ∧ C ⊆ D.V \ D.A ∧ (∀ t x, x ∉ C → V t x = 0) ∧
      (∀ (t : ℝ) (z : Poincare4D.B2S.Circle),
        V t (radialMovie R r (t, z)) =
          mfderiv 𝓘(ℝ,ℝ) 𝓘(ℝ,E4) (fun s : ℝ => radialMovie R r (s, z)) t 1) ∧
      (∀ H : ℝ → L ≃ₘ⟮𝓘(ℝ,E4),𝓘(ℝ,E4)⟯ L,
        (∀ z : Poincare4D.B2S.Circle, H 1 (radialMovie R r (0, z)) = radialMovie R r (1, z)) →
        ∀ z : Poincare4D.B2S.Circle, H 1 (e (r • z.val, 0)) = D.F z.val) := by
  obtain ⟨r, e, V, K, hr0, hr1, he, hei, _, hd, h0, h1, hV, hK, hs, hzero, hread⟩ :=
    exists_small_physical_radial_ambient_velocity D R
  have hc (z : Poincare4D.B2S.Circle) : (r • z.val, (0 : ℂ)) ∈ e.source := by
    have hz : r • z.val ∈ closedBall (0 : ℂ) r := by
      rw [mem_closedBall, dist_zero_right, norm_smul, Real.norm_of_nonneg hr0.le,
        mem_sphere_zero_iff_norm.mp z.property, mul_one]
    exact (hd _ hz).1
  let C := Prod.snd '' K
  have hC : IsCompact C := hK.image continuous_snd
  have hCs : C ⊆ D.V \ D.A := by
    rintro _ ⟨q, hq, rfl⟩
    exact (hs hq).2
  refine ⟨r, e, fun t x => V (t,x), C, hr0, hr1, he, hei, hc, hV, hC, hCs, ?_, ?_, ?_⟩
  · intro t x hx
    exact hzero (t,x) (fun hq => hx (mem_image_of_mem Prod.snd hq))
  · intro t z
    exact (hread t z).trans (radialMovieVelocity_eq_time_derivative R r (t,z))
  · intro H hH z
    rw [← h0 0 le_rfl z, hH z, h1 1 le_rfl z]

run_cmd do
  unless Lean.versionString == "4.35.0" do
    throwError "Unexpected Lean version {Lean.versionString}"
  let env := (← getEnv).setExporting false
  let modules := #[`B2SGraphTangentExtension, `B2SRadialAmbientVelocity]
  let contracts : Array (Name × TSyntax `term) := #[
    (`Poincare4D.B2S.exists_radial_ambient_velocity, ← `(
      ∀ {L : Type} [TopologicalSpace L] [ChartedSpace (ℂ × ℂ) L]
        [IsManifold 𝓘(ℝ,ℂ × ℂ) ∞ L] [T2Space L] [SecondCountableTopology L]
        {D : DiskInput L} (R : RadialDisk D) {r : ℝ}, 0 < r → r ≤ 1 →
        ∃ (V : (q : ℝ × L) → TangentSpace 𝓘(ℝ,ℂ × ℂ) q.2) (K : Set (ℝ × L)),
          ContMDiff ((𝓘(ℝ,ℝ)).prod 𝓘(ℝ,ℂ × ℂ)) (𝓘(ℝ,ℂ × ℂ)).tangent ∞
            (fun q => (⟨q.2, V q⟩ : TangentBundle 𝓘(ℝ,ℂ × ℂ) L)) ∧
          IsCompact K ∧ K ⊆ (univ : Set ℝ) ×ˢ (D.V \ D.A) ∧
          (∀ q ∉ K, V q = 0) ∧
          ∀ (t : ℝ) (z : Poincare4D.B2S.Circle),
            V (t, radialMovie R r (t,z)) = radialMovieVelocity R r (t,z))),
    (`Poincare4D.B2S.exists_small_physical_radial_ambient_velocity, ← `(
      ∀ {L : Type} [TopologicalSpace L] [ChartedSpace (ℂ × ℂ) L]
        [IsManifold 𝓘(ℝ,ℂ × ℂ) ∞ L] [T2Space L] [SecondCountableTopology L]
        (D : DiskInput L) (R : RadialDisk D),
        ∃ (r : ℝ) (e : OpenPartialHomeomorph (ℂ × ℂ) L)
          (V : (q : ℝ × L) → TangentSpace 𝓘(ℝ,ℂ × ℂ) q.2) (K : Set (ℝ × L)),
          0 < r ∧ r < 1 ∧
          ContMDiffOn 𝓘(ℝ,ℂ × ℂ) 𝓘(ℝ,ℂ × ℂ) ∞ e e.source ∧
          ContMDiffOn 𝓘(ℝ,ℂ × ℂ) 𝓘(ℝ,ℂ × ℂ) ∞ e.symm e.target ∧
          e.target ⊆ D.V \ D.A ∧
          (∀ z ∈ Metric.closedBall (0 : ℂ) r, (z, (0 : ℂ)) ∈ e.source ∧ e (z, 0) = R.G z) ∧
          (∀ t ≤ 0, ∀ z : Poincare4D.B2S.Circle, radialMovie R r (t, z) = e (r • z.val, 0)) ∧
          (∀ t ≥ 1, ∀ z : Poincare4D.B2S.Circle, radialMovie R r (t, z) = D.F z.val) ∧
          ContMDiff ((𝓘(ℝ,ℝ)).prod 𝓘(ℝ,ℂ × ℂ)) (𝓘(ℝ,ℂ × ℂ)).tangent ∞
            (fun q => (⟨q.2, V q⟩ : TangentBundle 𝓘(ℝ,ℂ × ℂ) L)) ∧
          IsCompact K ∧ K ⊆ (univ : Set ℝ) ×ˢ (D.V \ D.A) ∧
          (∀ q ∉ K, V q = 0) ∧
          ∀ (t : ℝ) (z : Poincare4D.B2S.Circle),
            V (t, radialMovie R r (t,z)) = radialMovieVelocity R r (t,z)))]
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
    (`B2SLocalStatements, #[`Poincare4D.B2S.DiskInput, `Poincare4D.B2S.RadialDisk], true),
    (`B2SLocalStatements, #[`Poincare4D.B2S.AmbientCircle, `Poincare4D.B2S.B2S5Extend], false),
    (`B2SRadialTimeGraph, #[`Poincare4D.B2S.exists_small_physical_radial_time_graph,
      `Poincare4D.B2S.radialMovieGraph_proper_smoothEmbedding,
      `Poincare4D.B2S.radialMovieGraph_image_control, `Poincare4D.B2S.radialMovieGraph], true),
    (`B2SRadialVelocity, #[`Poincare4D.B2S.radialGraphVelocity,
      `Poincare4D.B2S.radialGraphVelocity_smooth, `Poincare4D.B2S.radialMovieVelocity_zero_of_plateau], true),
    (`DifferentialGeometry.Topology.Embedding.Retraction,
      #[`Manifold.IsSmoothEmbedding.exists_contMDiff_local_retraction], true),
    (`DifferentialGeometry.Topology.Manifold.OpenSubtypeDiffeomorph,
      #[`DifferentialGeometry.Manifold.openSubtypePartialDiffeomorph], true),
    (`Mathlib.Geometry.Manifold.PartitionOfUnity,
      #[`exists_contMDiffSection_forall_mem_convex_of_local, `exists_contMDiffMap_zero_one_of_isClosed], true),
    (`Mathlib.Geometry.Manifold.VectorBundle.Basic, #[`Bundle.Trivialization.contMDiffOn_iff], true),
    (`Mathlib.Topology.Separation.Regular, #[`exists_compact_closed_between], true),
    (`Mathlib.Geometry.Manifold.MFDeriv.SpecificFunctions, #[`tangentMap_prodSnd], true)]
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
