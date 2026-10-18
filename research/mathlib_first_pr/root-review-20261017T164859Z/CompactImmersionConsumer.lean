module
public import GeneralizedCompactBounds

public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.Normed.Module.FiniteDimension

/-!
# Uniform estimates for injective derivatives on compact sets

A continuous family of injective linear maps with finite-dimensional source has a
uniform positive lower bound on a compact parameter set. On a compact convex set,
this gives a uniform local lower Lipschitz estimate for maps whose derivatives are
close to that family. The target need not be finite-dimensional or complete.

The differentiability assumptions on the perturbed map are only required on the
original compact set. No differentiability outside that set is used.
-/

public section

open Set Metric

variable {X E F : Type*} [TopologicalSpace X]
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

private theorem norm_sub_lower_bound_of_derivative_close {g : E → F} (x y : E)
    (hg : ∀ z ∈ segment ℝ x y, DifferentiableAt ℝ g z) (L : E →L[ℝ] F)
    {m a : ℝ} (hlower : ∀ u : E, m * ‖u‖ ≤ ‖L u‖)
    (hbound : ∀ z ∈ segment ℝ x y, ‖fderiv ℝ g z - L‖ ≤ a) :
    (m - a) * ‖y - x‖ ≤ ‖g y - g x‖ := by
  have hd (z : E) (hz : z ∈ segment ℝ x y) :
      HasFDerivAt (fun z ↦ g z - L z) (fderiv ℝ g z - L) z :=
    (hg z hz).hasFDerivAt.sub L.hasFDerivAt
  have hb := (convex_segment x y).norm_image_sub_le_of_norm_hasFDerivWithin_le
    (fun z hz ↦ (hd z hz).hasFDerivWithinAt) hbound
    (left_mem_segment ℝ x y) (right_mem_segment ℝ x y)
  have he : (g y - L y) - (g x - L x) = (g y - g x) - L (y - x) := by
    rw [map_sub]
    abel
  rw [he, norm_sub_rev] at hb
  have htri := norm_le_norm_sub_add (L (y - x)) (g y - g x)
  have hl := hlower (y - x)
  nlinarith

/-- On a compact convex set, maps whose derivatives approximate a continuous
field of injective linear maps satisfy a uniform local lower Lipschitz estimate.
The perturbed maps need only be differentiable at points of the compact set. -/
theorem IsCompact.exists_pos_norm_sub_le_of_injective [FiniteDimensional ℝ E]
    {s : Set E} (hs : IsCompact s) (hconvex : Convex ℝ s)
    {A : E → E →L[ℝ] F} (hA : ContinuousOn A s)
    (hinj : ∀ x ∈ s, Function.Injective (A x)) :
    ∃ ε > 0, ∃ c > 0, ∃ r > 0, ∀ g : E → F,
      (∀ z ∈ s, DifferentiableAt ℝ g z) →
      (∀ z ∈ s, ‖fderiv ℝ g z - A z‖ < ε) →
      ∀ x ∈ s, ∀ y ∈ s, dist x y < r → c * ‖y - x‖ ≤ ‖g y - g x‖ := by
  obtain ⟨m, hm, hlower⟩ := hs.exists_pos_le_norm_apply hA hinj
  obtain ⟨r, hr, hmod⟩ := Metric.uniformContinuousOn_iff.mp
    (hs.uniformContinuousOn_of_continuous hA) (m / 4) (by positivity)
  refine ⟨m / 4, by positivity, m / 2, by positivity, r, hr, ?_⟩
  intro g hg hclose x hx y hy hxy
  have hb : ∀ z ∈ segment ℝ x y, ‖fderiv ℝ g z - A x‖ ≤ m / 2 := by
    intro z hz
    have hzS : z ∈ s := hconvex.segment_subset hx hy hz
    have hzx : dist z x < r :=
      (mem_closedBall.mp (segment_subset_closedBall_left x y hz)).trans_lt hxy
    have hvariation : ‖A z - A x‖ < m / 4 := by
      simpa only [dist_eq_norm] using hmod z hzS x hx hzx
    calc
      ‖fderiv ℝ g z - A x‖ ≤ ‖fderiv ℝ g z - A z‖ + ‖A z - A x‖ :=
        norm_sub_le_norm_sub_add_norm_sub _ _ _
      _ ≤ m / 2 := by linarith [hclose z hzS]
  have h := norm_sub_lower_bound_of_derivative_close x y
    (fun z hz ↦ hg z (hconvex.segment_subset hx hy hz)) (A x) (hlower x hx) hb
  convert h using 1
  ring

/-- A positive separation radius for distinct coincident source points works
uniformly for all sufficiently small derivative perturbations of an immersion. -/
theorem IsCompact.exists_pos_self_separation_of_fderiv_injective [FiniteDimensional ℝ E]
    {s : Set E} (hs : IsCompact s) (hconvex : Convex ℝ s) {f : E → F}
    (hf : ContinuousOn (fderiv ℝ f) s)
    (hinj : ∀ x ∈ s, Function.Injective (fderiv ℝ f x)) :
    ∃ ε > 0, ∃ r > 0, ∀ g : E → F,
      (∀ z ∈ s, DifferentiableAt ℝ g z) →
      (∀ z ∈ s, ‖fderiv ℝ g z - fderiv ℝ f z‖ < ε) →
      ∀ x ∈ s, ∀ y ∈ s, x ≠ y → g x = g y → r ≤ dist x y := by
  obtain ⟨ε, hε, c, hc, r, hr, hbound⟩ := hs.exists_pos_norm_sub_le_of_injective hconvex hf hinj
  refine ⟨ε, hε, r, hr, ?_⟩
  intro g hg hclose x hx y hy hne heq
  by_contra hnot
  have h := hbound g hg hclose x hx y hy (lt_of_not_ge hnot)
  rw [heq, sub_self, norm_zero] at h
  exact (mul_pos hc (norm_pos_iff.mpr (sub_ne_zero.mpr hne.symm))).not_ge h
