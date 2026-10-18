module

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

/-- A compact continuous family of injective linear maps with finite-dimensional
source has a uniform positive lower bound. -/
theorem IsCompact.exists_pos_le_norm_apply [FiniteDimensional ℝ E]
    {s : Set X} (hs : IsCompact s) {A : X → E →L[ℝ] F}
    (hA : ContinuousOn A s) (hinj : ∀ x ∈ s, Function.Injective (A x)) :
    ∃ m > 0, ∀ x ∈ s, ∀ u : E, m * ‖u‖ ≤ ‖A x u‖ := by
  let B : X × E → F := fun p ↦ A p.1 p.2
  have hB : ContinuousOn B (s ×ˢ sphere (0 : E) 1) :=
    (hA.comp continuousOn_fst
      (fun (p : X × E) (hp : p ∈ s ×ˢ sphere (0 : E) 1) ↦ hp.1)).clm_apply continuousOn_snd
  have hne : ∀ p ∈ s ×ˢ sphere (0 : E) 1, B p ≠ 0 := by
    intro p hp he
    have hu : p.2 ≠ 0 := by
      intro hz
      have hn := mem_sphere_zero_iff_norm.mp hp.2
      rw [hz, norm_zero] at hn
      norm_num at hn
    exact hu (hinj p.1 hp.1 (he.trans (map_zero (A p.1)).symm))
  have hcompact := hs.prod (isCompact_sphere (0 : E) 1)
  obtain ⟨m, hm, hbound⟩ :
      ∃ m > 0, ∀ p ∈ s ×ˢ sphere (0 : E) 1, m ≤ ‖B p‖ := by
    by_cases hnonempty : (s ×ˢ sphere (0 : E) 1).Nonempty
    · obtain ⟨p, hp, hmin⟩ := hcompact.exists_isMinOn hnonempty hB.norm
      exact ⟨‖B p‖, norm_pos_iff.mpr (hne p hp), fun q hq ↦ hmin hq⟩
    · exact ⟨1, zero_lt_one, fun p hp ↦ (hnonempty ⟨p, hp⟩).elim⟩
  refine ⟨m, hm, fun x hx u ↦ ?_⟩
  by_cases hu : u = 0
  · simp only [hu, norm_zero, mul_zero, map_zero, le_refl]
  have hupos : 0 < ‖u‖ := norm_pos_iff.mpr hu
  have hunit : ‖u‖⁻¹ • u ∈ sphere (0 : E) 1 := by
    apply mem_sphere_zero_iff_norm.mpr
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg _)),
      inv_mul_cancel₀ hupos.ne']
  have hb := hbound (x, ‖u‖⁻¹ • u) ⟨hx, hunit⟩
  change m ≤ ‖A x (‖u‖⁻¹ • u)‖ at hb
  rw [map_smul, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg _))] at hb
  calc
    m * ‖u‖ ≤ (‖u‖⁻¹ * ‖A x u‖) * ‖u‖ :=
      mul_le_mul_of_nonneg_right hb (norm_nonneg _)
    _ = ‖A x u‖ := by field_simp

private theorem injective_of_norm_sub_lt {A B : E →L[ℝ] F} {m : ℝ}
    (hlower : ∀ u : E, m * ‖u‖ ≤ ‖A u‖) (hclose : ‖B - A‖ < m) :
    Function.Injective B := by
  intro u v he
  have hd : B (u - v) = 0 := by rw [map_sub, he, sub_self]
  have hop := (A - B).le_opNorm (u - v)
  have hval : (A - B) (u - v) = A (u - v) := by simp only [sub_apply, hd, sub_zero]
  rw [hval] at hop
  by_contra hneq
  have hp : 0 < ‖u - v‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hneq)
  have hle : m ≤ ‖A - B‖ := by
    exact (mul_le_mul_iff_left₀ hp).mp (by
      simpa only [mul_comm] using (hlower (u - v)).trans hop)
  rw [norm_sub_rev] at hclose
  exact hclose.not_ge hle

/-- A single perturbation bound preserves injectivity of every member of a
compact continuous family of injective linear maps. -/
theorem IsCompact.exists_pos_forall_injective_of_norm_sub_lt [FiniteDimensional ℝ E]
    {s : Set X} (hs : IsCompact s) {A : X → E →L[ℝ] F}
    (hA : ContinuousOn A s) (hinj : ∀ x ∈ s, Function.Injective (A x)) :
    ∃ ε > 0, ∀ B : X → E →L[ℝ] F,
      (∀ x ∈ s, ‖B x - A x‖ < ε) → ∀ x ∈ s, Function.Injective (B x) := by
  obtain ⟨m, hm, hlower⟩ := hs.exists_pos_le_norm_apply hA hinj
  exact ⟨m, hm, fun B hB x hx ↦ injective_of_norm_sub_lt (hlower x hx) (hB x hx)⟩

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
