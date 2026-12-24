import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Outer.BKKPR20_Step1_W2ExtremalJoiningArcs5D

set_option maxSynthPendingDepth 3

noncomputable section


/-! Controlled loop filling in the open capped-cylinder interior, retaining
its boundary and avoiding any specified countable smooth two-dimensional trace. -/

set_option autoImplicit false
noncomputable section
namespace Poincare4DModern.Outer
open Set Metric Topology Filter Function
open Poincare4DModern.Core Poincare4DModern.DiffTop
open scoped NNReal Topology ContDiff Manifold BigOperators Classical

private abbrev Euc5 := Euc 5

variable {P : Type} [MetricSpace P] [SecondCountableTopology P] [LocallyCompactSpace P]
  [ChartedSpace Euc4 P] [IsManifold (𝓘(ℝ,Euc4)) ∞ P]
  {U : Set P} {hU : IsOpen U} {D : CappedProperEndData U} {eU : U ≃ₜ Euc4}
  {δ : ControlRadius}

/-- A continuous interior disc filling an arbitrary controlled loop, preserving
its prescribed boundary, avoiding a specified closed smooth two-dimensional
trace, and staying at the original strict loop-filling scale. -/
theorem w2_exists_trade_controlled_disc_5d
    (S : WallTrappedSelfIndexedStructure hU D eU δ)
    (γ : C(BoundaryS1, CappedInterior U))
    {Z : Set (CappedInterior U)} (hZ_closed : IsClosed Z)
    (hZ_trace : IsSmooth2DTrace5D Z) (hγZ : ∀ z, γ z ∉ Z) :
    ∃ F : C(ClosedD2, CappedInterior U),
      (∀ z : BoundaryS1, F (boundaryS1ToD2 z) = γ z) ∧
      (∀ u, F u ∉ Z) ∧
      ∀ u, ∃ z : BoundaryS1,
        dist (S.Wctrl.r (F u).1) (S.Wctrl.r (γ z).1) < δ (S.Wctrl.r (F u).1) := by
  let γ_cyl : C(BoundaryS1, CappedCylinder U) :=
    ⟨fun z => (γ z).1, continuous_subtype_val.comp γ.continuous⟩
  obtain ⟨F₀, hF₀_bdry, hF₀_ctrl⟩ := S.Wctrl.loop_fill γ_cyl
  let Ω_cyl : Set (ClosedD2 × CappedCylinder U) :=
    ⋃ z : BoundaryS1, {p | dist (S.Wctrl.r p.2) (S.Wctrl.r (γ_cyl z)) < δ (S.Wctrl.r p.2)}
  have hΩcyl_open : IsOpen Ω_cyl :=
    isOpen_iUnion fun z =>
      isOpen_lt ((S.Wctrl.continuous_r.comp continuous_snd).dist continuous_const)
        (δ.continuous_toFun.comp (S.Wctrl.continuous_r.comp continuous_snd))
  have hF₀_Ω : ∀ u : ClosedD2, (u, F₀ u) ∈ Ω_cyl := fun u => by
    obtain ⟨z, hz⟩ := hF₀_ctrl u
    exact Set.mem_iUnion.mpr ⟨z, hz⟩
  have hF₀_bdry_int : ∀ u : ClosedD2, u.1 ∈ BoundaryS1 → F₀ u ∈ CappedInterior U := fun u hu => by
    have hu_eq : boundaryS1ToD2 ⟨u.1, hu⟩ = u := Subtype.ext rfl
    rw [← hu_eq, hF₀_bdry ⟨u.1, hu⟩]
    exact (γ ⟨u.1, hu⟩).2
  obtain ⟨F₁, hF₁_bdry, hF₁_Ω⟩ :=
    exists_interior_disc_of_cappedCylinder_disc F₀ hF₀_bdry_int hΩcyl_open hF₀_Ω
  let Ω_int : Set (ClosedD2 × CappedInterior U) :=
    (fun p : ClosedD2 × CappedInterior U => (p.1, p.2.1)) ⁻¹' Ω_cyl
  have hΩint_open : IsOpen Ω_int :=
    hΩcyl_open.preimage (continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd))
  have hF₁_bdry_Z : ∀ u : ClosedD2, u.1 ∈ BoundaryS1 → F₁ u ∉ Z := fun u hu => by
    have hval : (F₁ u).1 = (γ ⟨u.1, hu⟩).1 := by
      have h0 : F₀ u = (γ ⟨u.1, hu⟩).1 := by
        simpa [boundaryS1ToD2, γ_cyl] using hF₀_bdry ⟨u.1, hu⟩
      rw [hF₁_bdry u hu, h0]
    have hEq : F₁ u = γ ⟨u.1, hu⟩ := Subtype.ext hval
    rw [hEq]; exact hγZ _
  obtain ⟨F₂, hF₂_avoid, hF₂_bdry, hF₂_Ω⟩ :=
    exists_disc_avoid_smooth2DTrace_5d F₁ hZ_closed hZ_trace hF₁_bdry_Z hΩint_open hF₁_Ω
  refine ⟨F₂, ?_, hF₂_avoid, ?_⟩
  · intro z
    apply Subtype.ext
    rw [hF₂_bdry (boundaryS1ToD2 z) z.2, hF₁_bdry (boundaryS1ToD2 z) z.2, hF₀_bdry z]
    rfl
  · intro u
    obtain ⟨z, hz⟩ := Set.mem_iUnion.mp (hF₂_Ω u)
    exact ⟨z, hz⟩

/-- With the actual small control-radius condition, the filled disc lies in
a radial band increased by at most three eighths of a unit. -/
theorem w2_exists_trade_bounded_disc_5d
    (S : WallTrappedSelfIndexedStructure hU D eU δ) (hδ : ∀ t : HalfLine, δ t ≤ 1/8)
    (γ : C(BoundaryS1, CappedInterior U))
    {Z : Set (CappedInterior U)} (hZ_closed : IsClosed Z)
    (hZ_trace : IsSmooth2DTrace5D Z) (hγZ : ∀ z, γ z ∉ Z)
    (a R : ℝ) (hγ : ∀ z, |S.r_sm (γ z).1 - a| ≤ R) :
    ∃ F : C(ClosedD2, CappedInterior U),
      (∀ z : BoundaryS1, F (boundaryS1ToD2 z) = γ z) ∧
      (∀ u, F u ∉ Z) ∧ ∀ u, |S.r_sm (F u).1 - a| < R + 3/8 := by
  obtain ⟨F, hbd, havoid, hctrl⟩ := w2_exists_trade_controlled_disc_5d S γ hZ_closed hZ_trace hγZ
  refine ⟨F,hbd,havoid,?_⟩
  intro u
  obtain ⟨z,hz⟩ := hctrl u
  have hz' : |(S.Wctrl.r (F u).1).1 - (S.Wctrl.r (γ z).1).1| < 1/8 := by
    have h := lt_of_lt_of_le hz (hδ (S.Wctrl.r (F u).1))
    simpa only [Subtype.dist_eq,Real.dist_eq] using h
  have h1 := abs_lt.mp (S.r_sm_close (F u).1)
  have h2 := abs_lt.mp (S.r_sm_close (γ z).1)
  have h3 := abs_lt.mp hz'
  have h4 := abs_le.mp (hγ z)
  exact abs_lt.mpr ⟨by linarith [h1.1,h2.2,h3.1,h4.1],by linarith [h1.2,h2.1,h3.2,h4.2]⟩

#print axioms w2_exists_trade_controlled_disc_5d
#print axioms w2_exists_trade_bounded_disc_5d
end Poincare4DModern.Outer
