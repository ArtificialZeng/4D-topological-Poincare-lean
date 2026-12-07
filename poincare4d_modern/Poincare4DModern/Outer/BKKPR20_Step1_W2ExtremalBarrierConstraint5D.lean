import Poincare4DModern.Outer.BKKPR20_Step1_W2ExtremalFlow5D

/-! An invariant horizontal cutoff cannot separate two parts of a complete
trajectory lying in the same height plateau. -/
set_option autoImplicit false
noncomputable section

namespace Poincare4DModern.Outer
open Set Metric Topology Filter Function
open Poincare4DModern.Core Poincare4DModern.DiffTop
open scoped NNReal Topology ContDiff Manifold BigOperators

private abbrev Euc5 := Euc 5

variable {M : Type*} [TopologicalSpace M] [T2Space M] [ChartedSpace Euc5 M]
  [IsManifold (𝓘(ℝ, Euc5)) ∞ M]

private lemma w2_layerSqueezeCutoff_eq_one {Δ v : ℝ} (hΔ : 0 < Δ) (hv : |v| ≤ Δ) :
    layerSqueezeCutoff Δ v = 1 := by
  unfold layerSqueezeCutoff
  rw [Real.smoothTransition.zero_of_nonpos, sub_zero]
  apply div_nonpos_of_nonpos_of_nonneg
  · have h := abs_le.mp hv
    nlinarith [mul_nonneg (sub_nonneg.mpr h.2) (by linarith [h.1] : 0 ≤ Δ + v)]
  · positivity

/-- Necessity for the geometric flowbox cutoff: its horizontal function is
constant on every full integral curve whose height stays in its plateau.
This follows from actual differential invariance on the support, and from
nonnegativity (local minimum) on the zero set. -/
theorem w2_barrier_cutoff_constant_on_plateau_orbit_5d
    {ι : Type*} {N : ℕ} {K W : ι → Set M} {F : M → ℝ}
    {X : SmoothVectorField 5 M} {layer : ι → Fin N}
    (B : FlowBoxBarrierData5D K W F X layer) (i : ι)
    {γ : ℝ → M} (hγ : X.IsIntegralCurve γ Set.univ)
    (hplateau : ∀ t : ℝ, |F (γ t) - B.v (layer i)| ≤ B.Δ i) :
    ∀ s t : ℝ, B.χ i (γ s) = B.χ i (γ t) := by
  let f : ℝ → ℝ := B.χ i ∘ γ
  have hd (t : ℝ) : HasDerivAt f (X.lieDeriv (B.χ i) (γ t)) t :=
    hγ.hasDerivAt_comp isOpen_univ (B.hχ i) (Set.mem_univ t)
  have hzero (t : ℝ) : deriv f t = 0 := by
    by_cases ht : B.χ i (γ t) = 0
    · have hm : IsLocalMin f t := Filter.Eventually.of_forall fun u => by
        change B.χ i (γ t) ≤ B.χ i (γ u)
        rw [ht]
        exact (B.hχ_range i _).1
      exact hm.deriv_eq_zero
    · have hmem : γ t ∈ Function.support
          (fun x => B.χ i x * layerSqueezeCutoff (B.Δ i) (F x - B.v (layer i))) := by
        change B.χ i (γ t) * layerSqueezeCutoff (B.Δ i) (F (γ t) - B.v (layer i)) ≠ 0
        rw [w2_layerSqueezeCutoff_eq_one (B.hΔ i) (hplateau t), mul_one]
        exact ht
      have hw : γ t ∈ W i := B.hsupport i (subset_closure hmem)
      rw [(hd t).deriv, B.hχ_inv i _ hw]
  exact is_const_of_deriv_eq_zero (fun t => (hd t).differentiableAt) hzero

/-- If a complete connecting orbit lies in the plateau and meets one edit set,
it must be inside that edit's surrounding box at every time. Consequently
disjoint boxes cannot contain different points on such an orbit. -/
theorem w2_barrier_box_contains_plateau_orbit_5d
    {ι : Type*} {N : ℕ} {K W : ι → Set M} {F : M → ℝ}
    {X : SmoothVectorField 5 M} {layer : ι → Fin N}
    (B : FlowBoxBarrierData5D K W F X layer) (i : ι)
    {γ : ℝ → M} (hγ : X.IsIntegralCurve γ Set.univ)
    (hplateau : ∀ t : ℝ, |F (γ t) - B.v (layer i)| ≤ B.Δ i)
    (t₀ : ℝ) (h₀ : γ t₀ ∈ K i) :
    ∀ t : ℝ, γ t ∈ W i := by
  have hχ₀ : B.χ i (γ t₀) = 1 := (B.hχ_one i _ h₀).eq_of_nhds
  intro t
  have hχt : B.χ i (γ t) = 1 :=
    (w2_barrier_cutoff_constant_on_plateau_orbit_5d B i hγ hplateau t t₀).trans hχ₀
  have hmem : γ t ∈ Function.support
      (fun x => B.χ i x * layerSqueezeCutoff (B.Δ i) (F x - B.v (layer i))) := by
    change B.χ i (γ t) * layerSqueezeCutoff (B.Δ i) (F (γ t) - B.v (layer i)) ≠ 0
    rw [hχt, w2_layerSqueezeCutoff_eq_one (B.hΔ i) (hplateau t)]
    norm_num
  exact B.hsupport i (subset_closure hmem)

/-- The same necessity holds at a limiting critical point of the selected
trajectory, provided its height is in the plateau. -/
theorem w2_barrier_box_contains_plateau_limit_5d
    {ι : Type*} {N : ℕ} {K W : ι → Set M} {F : M → ℝ}
    {X : SmoothVectorField 5 M} {layer : ι → Fin N}
    (B : FlowBoxBarrierData5D K W F X layer) (i : ι)
    {γ : ℝ → M} (hγ : X.IsIntegralCurve γ Set.univ)
    (hplateau : ∀ t : ℝ, |F (γ t) - B.v (layer i)| ≤ B.Δ i)
    (t₀ : ℝ) (h₀ : γ t₀ ∈ K i)
    (p : M) (hp : Tendsto γ atTop (𝓝 p))
    (hpplateau : |F p - B.v (layer i)| ≤ B.Δ i) :
    p ∈ W i := by
  have hχ₀ : B.χ i (γ t₀) = 1 := (B.hχ_one i _ h₀).eq_of_nhds
  have hχt (t : ℝ) : B.χ i (γ t) = 1 :=
    (w2_barrier_cutoff_constant_on_plateau_orbit_5d B i hγ hplateau t t₀).trans hχ₀
  have hlim : Tendsto (B.χ i ∘ γ) atTop (𝓝 (B.χ i p)) :=
    (B.hχ i).continuous.continuousAt.tendsto.comp hp
  have hlim' : Tendsto (B.χ i ∘ γ) atTop (𝓝 (1 : ℝ)) := by
    simpa only [Function.comp_def, hχt] using
      (tendsto_const_nhds : Tendsto (fun _ : ℝ => (1 : ℝ)) atTop (𝓝 1))
  have hχp := tendsto_nhds_unique hlim hlim'
  apply B.hsupport i
  apply subset_closure
  change B.χ i p * layerSqueezeCutoff (B.Δ i) (F p - B.v (layer i)) ≠ 0
  rw [hχp, w2_layerSqueezeCutoff_eq_one (B.hΔ i) hpplateau]
  norm_num

#print axioms w2_barrier_cutoff_constant_on_plateau_orbit_5d
#print axioms w2_barrier_box_contains_plateau_orbit_5d
#print axioms w2_barrier_box_contains_plateau_limit_5d

end Poincare4DModern.Outer
