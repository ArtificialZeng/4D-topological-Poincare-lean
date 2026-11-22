import B2SSmallSliceChart
import Lean

set_option autoImplicit false

open Lean Elab Command
open Set Metric Topology
open scoped ContDiff Manifold
open Poincare4D.B2S

example : B2S5Extend =
    (∀ (L : Type) [TopologicalSpace L] [ChartedSpace (ℂ × ℂ) L]
      [IsManifold 𝓘(ℝ, ℂ × ℂ) ∞ L] [T2Space L] [SecondCountableTopology L]
      (D : DiskInput L), RadialDisk D → Nonempty (AmbientCircle D)) := rfl

example {L : Type} [TopologicalSpace L] [ChartedSpace E4 L]
    {D : DiskInput L} (C : AmbientCircle D) :
    (∀ z : Poincare4D.B2S.Circle, (C.radius • z.val, (0 : ℂ)) ∈ C.chart.source) ∧
    (∀ z : Poincare4D.B2S.Circle,
      C.H 1 (C.chart (C.radius • z.val, 0)) = D.F z.val) :=
  ⟨C.circle_in, C.terminal⟩

/-- The original circle and terminal formulas use the constructed chart. -/
example (L : Type) [TopologicalSpace L] [ChartedSpace E4 L]
    [IsManifold 𝓘(ℝ,E4) ∞ L] [T2Space L] [SecondCountableTopology L]
    (D : DiskInput L) (R : RadialDisk D) :
    ∃ (r : ℝ) (e : OpenPartialHomeomorph E4 L),
      0 < r ∧ r < 1 ∧
      ContMDiffOn 𝓘(ℝ,E4) 𝓘(ℝ,E4) ∞ e e.source ∧
      ContMDiffOn 𝓘(ℝ,E4) 𝓘(ℝ,E4) ∞ e.symm e.target ∧
      e.target ⊆ D.V \ D.A ∧
      (∀ z : ℂ, ‖z‖ ≤ r → (z, (0 : ℂ)) ∈ e.source ∧ e (z, 0) = R.G z) ∧
      (∀ (s : ℝ), |s| ≤ r → ∀ z : Poincare4D.B2S.Circle,
        (s • z.val, (0 : ℂ)) ∈ e.source ∧ e (s • z.val, 0) = R.G (s • z.val)) ∧
      (∀ z : Poincare4D.B2S.Circle, (r • z.val, (0 : ℂ)) ∈ e.source) ∧
      (∀ H : ℝ → L ≃ₘ⟮𝓘(ℝ,E4),𝓘(ℝ,E4)⟯ L,
        (∀ z : Poincare4D.B2S.Circle, H 1 (R.G (r • z.val)) = R.G z.val) →
        ∀ z : Poincare4D.B2S.Circle, H 1 (e (r • z.val, 0)) = D.F z.val) := by
  obtain ⟨r, e, hr0, hr1, hf, hi, hsafe, hdisk⟩ :=
    exists_small_physical_planar_chart L D R
  have hnorm (z : ℂ) (hz : ‖z‖ ≤ r) :
      (z, (0 : ℂ)) ∈ e.source ∧ e (z, 0) = R.G z :=
    hdisk z (by simpa only [mem_closedBall, dist_zero_right] using hz)
  have hread (s : ℝ) (hs : |s| ≤ r) (z : Poincare4D.B2S.Circle) :
      (s • z.val, (0 : ℂ)) ∈ e.source ∧ e (s • z.val, 0) = R.G (s • z.val) := by
    apply hnorm
    rw [norm_smul, Real.norm_eq_abs, mem_sphere_zero_iff_norm.mp z.property, mul_one]
    exact hs
  have hrabs : |r| ≤ r := by rw [abs_of_pos hr0]
  refine ⟨r, e, hr0, hr1, hf, hi, hsafe, hnorm, hread, fun z => (hread r hrabs z).1, ?_⟩
  intro H hH z
  rw [(hread r hrabs z).2, hH z]
  exact R.boundary z

run_cmd do
  unless Lean.versionString == "4.35.0" do
    throwError "Unexpected Lean version {Lean.versionString}"
  let env := (← getEnv).setExporting false
  let moduleName := `B2SSmallSliceChart
  let some idx := env.getModuleIdx? moduleName | throwError "Missing module {moduleName}"
  let some data := env.header.moduleData[idx.toNat]? | throwError "Missing module data {moduleName}"
  let contracts : Array (Name × TSyntax `term) := #[
    (`Poincare4D.B2S.exists_small_physical_planar_chart, ← `(
      ∀ (L : Type) [TopologicalSpace L] [ChartedSpace (ℂ × ℂ) L]
        [IsManifold 𝓘(ℝ, ℂ × ℂ) ∞ L] [T2Space L] [SecondCountableTopology L]
        (D : DiskInput L) (R : RadialDisk D),
        ∃ (r : ℝ) (e : OpenPartialHomeomorph (ℂ × ℂ) L),
          0 < r ∧ r < 1 ∧
          ContMDiffOn 𝓘(ℝ, ℂ × ℂ) 𝓘(ℝ, ℂ × ℂ) ∞ e e.source ∧
          ContMDiffOn 𝓘(ℝ, ℂ × ℂ) 𝓘(ℝ, ℂ × ℂ) ∞ e.symm e.target ∧
          e.target ⊆ D.V \ D.A ∧
          ∀ z ∈ Metric.closedBall (0 : ℂ) r,
            (z, (0 : ℂ)) ∈ e.source ∧ e (z, 0) = R.G z))]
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
    (`B2SLocalStatements, #[`Poincare4D.B2S.DiskInput, `Poincare4D.B2S.RadialDisk,
      `Poincare4D.B2S.RadialDisk.immersion, `Poincare4D.B2S.RadialDisk.smooth,
      `Poincare4D.B2S.RadialDisk.image_in], true),
    (`B2SLocalStatements, #[`Poincare4D.B2S.AmbientCircle, `Poincare4D.B2S.AmbientCircle.circle_in,
      `Poincare4D.B2S.AmbientCircle.terminal, `Poincare4D.B2S.B2S5Extend], false),
    (`ComplementaryPlaneConsumer,
      #[`Poincare4D.ActualComplementaryPlane.exists_ambient_complementary_plane], true),
    (`DifferentialGeometry.Topology.Manifold.InverseFunction,
      #[`DifferentialGeometry.Topology.isLocalDiffeomorphAt_of_contMDiffOn_of_isInvertible_mfderiv], true),
    (`Mathlib.Geometry.Manifold.ContMDiff.Atlas, #[`contMDiffOn_chart, `contMDiffOn_chart_symm], true),
    (`Mathlib.Geometry.Manifold.MFDeriv.Atlas, #[`isInvertible_mfderiv_extChartAt], true),
    (`Mathlib.Geometry.Manifold.MFDeriv.NormedSpace, #[`mfderiv_eq_fderiv], true),
    (`Mathlib.Geometry.Manifold.LocalDiffeomorph, #[`PartialDiffeomorph.trans], true),
    (`Mathlib.Topology.OpenPartialHomeomorph.IsImage, #[`OpenPartialHomeomorph.restrOpen], true)]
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
