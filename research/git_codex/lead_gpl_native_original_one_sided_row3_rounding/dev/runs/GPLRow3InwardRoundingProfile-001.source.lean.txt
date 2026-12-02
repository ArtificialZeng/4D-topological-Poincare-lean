import GPLCompressionRoundingProfile

noncomputable section
set_option autoImplicit false
open Set Topology
open scoped ContDiff

namespace Poincare4D.Thm51Rows34

/-- Smooth the positive part from the cap side. The profile stays zero
on the torus side and agrees with the old cap depth above the collar. -/
def inwardPositive (δ s : ℝ) : ℝ :=
  s * Real.smoothTransition (s / δ)

theorem inwardPositive_smooth (δ : ℝ) : ContDiff ℝ ∞ (inwardPositive δ) :=
  contDiff_id.mul (Real.smoothTransition.contDiff.comp (contDiff_id.div_const δ))

theorem inwardPositive_of_nonpos {δ s : ℝ} (hδ : 0 < δ) (hs : s ≤ 0) :
    inwardPositive δ s = 0 := by
  rw [inwardPositive, Real.smoothTransition.zero_of_nonpos
    (div_nonpos_of_nonpos_of_nonneg hs hδ.le), mul_zero]

theorem inwardPositive_bounds {δ s : ℝ} (hδ : 0 < δ) :
    0 ≤ inwardPositive δ s ∧ inwardPositive δ s ≤ max s 0 := by
  rcases le_total s 0 with hs | hs
  · rw [inwardPositive_of_nonpos hδ hs]
    exact ⟨le_rfl, le_max_right _ _⟩
  · exact ⟨mul_nonneg hs (Real.smoothTransition.nonneg _),
      (mul_le_of_le_one_right hs (Real.smoothTransition.le_one _)).trans (le_max_left _ _)⟩

def inwardRoundingProfile (δ : ℝ) (t : unitInterval) (s : ℝ) : ℝ :=
  (1 - (t : ℝ)) * max s 0 + (t : ℝ) * inwardPositive δ s

theorem inwardRoundingProfile_continuous (δ : ℝ) :
    Continuous (fun q : unitInterval × ℝ => inwardRoundingProfile δ q.1 q.2) :=
  ((continuous_const.sub (continuous_subtype_val.comp continuous_fst)).mul
    (continuous_snd.max continuous_const)).add
      ((continuous_subtype_val.comp continuous_fst).mul
        ((inwardPositive_smooth δ).continuous.comp continuous_snd))

theorem inwardRoundingProfile_nonneg {δ : ℝ} (hδ : 0 < δ) (t : unitInterval) (s : ℝ) :
    0 ≤ inwardRoundingProfile δ t s :=
  add_nonneg (mul_nonneg (sub_nonneg.mpr (unitInterval.le_one t)) (le_max_right _ _))
    (mul_nonneg (unitInterval.nonneg t) (inwardPositive_bounds hδ).1)

theorem inwardRoundingProfile_initial (δ s : ℝ) : inwardRoundingProfile δ 0 s = max s 0 := by
  simp [inwardRoundingProfile]

theorem inwardRoundingProfile_terminal (δ s : ℝ) :
    inwardRoundingProfile δ 1 s = inwardPositive δ s := by
  simp [inwardRoundingProfile]

theorem inwardRoundingProfile_of_nonpos {δ s : ℝ} (hδ : 0 < δ) (hs : s ≤ 0) (t : unitInterval) :
    inwardRoundingProfile δ t s = 0 := by
  simp [inwardRoundingProfile, max_eq_right hs, inwardPositive_of_nonpos hδ hs]

theorem inwardRoundingProfile_exterior {δ s : ℝ} (hδ : 0 < δ) (hs : δ ≤ |s|)
    (t : unitInterval) : inwardRoundingProfile δ t s = max s 0 := by
  rcases le_total s 0 with hn | hp
  · rw [inwardRoundingProfile_of_nonpos hδ hn, max_eq_right hn]
  · rw [abs_of_nonneg hp] at hs
    rw [inwardRoundingProfile, inwardPositive,
      Real.smoothTransition.one_of_one_le ((le_div_iff₀ hδ).mpr (by simpa using hs)),
      max_eq_left hp, mul_one]
    ring

/-- The terminal meridian offsets admit a smooth linear readback of the
source depth, with the original sign for each end of the cylinder. -/
theorem inwardRounding_normal_smooth (δ : ℝ) (b : Bool) :
    ContDiff ℝ ∞ (fun s : ℝ => (inwardPositive δ s, roundingAngle b s (inwardPositive δ s))) :=
  (inwardPositive_smooth δ).prodMk
    (contDiff_const.mul ((contDiff_id.sub (inwardPositive_smooth δ)).div_const 2))

theorem inwardRounding_normal_rank (δ : ℝ) (b : Bool) (s : ℝ) :
    Function.Injective (fderiv ℝ
      (fun z : ℝ => (inwardPositive δ z, roundingAngle b z (inwardPositive δ z))) s) := by
  let G : ℝ → ℝ × ℝ := fun z => (inwardPositive δ z, roundingAngle b z (inwardPositive δ z))
  let L : ℝ × ℝ →L[ℝ] ℝ := ContinuousLinearMap.fst ℝ ℝ ℝ +
    (if b then (2 : ℝ) else -2) • ContinuousLinearMap.snd ℝ ℝ ℝ
  have he : L ∘ G = id := by
    funext z
    cases b <;> simp [L, G, roundingAngle, smul_eq_mul] <;> ring
  have hG : DifferentiableAt ℝ G s :=
    (inwardRounding_normal_smooth δ b).differentiable (by simp) s
  have hd : fderiv ℝ (L ∘ G) s = L.comp (fderiv ℝ G s) :=
    (L.hasFDerivAt.comp s hG.hasFDerivAt).fderiv
  rw [he, fderiv_id] at hd
  intro x y hxy
  have h := congrArg L hxy
  change (L.comp (fderiv ℝ G s)) x = (L.comp (fderiv ℝ G s)) y at h
  rw [← hd] at h
  exact h

end Poincare4D.Thm51Rows34
