import GPLCompressionReads

noncomputable section
set_option autoImplicit false
open Set Topology
open scoped ContDiff
namespace Poincare4D.Thm51Rows34

/-- A smooth replacement for the positive part, agreeing with it outside
the collar and at its marked center. -/
def roundedPositive (δ s : ℝ) : ℝ :=
  s * Real.smoothTransition ((s + δ) / (2 * δ))

theorem roundedPositive_smooth (δ : ℝ) : ContDiff ℝ ∞ (roundedPositive δ) :=
  contDiff_id.mul (Real.smoothTransition.contDiff.comp ((contDiff_id.add contDiff_const).div_const _))

theorem roundedPositive_zero (δ : ℝ) : roundedPositive δ 0 = 0 := zero_mul _

theorem roundedPositive_eq_posPart {δ s : ℝ} (hδ : 0 < δ) (hs : δ ≤ |s|) :
    roundedPositive δ s = max s 0 := by
  rcases le_total s 0 with hn | hp
  · rw [abs_of_nonpos hn] at hs
    have ha : (s + δ) / (2 * δ) ≤ 0 :=
      div_nonpos_of_nonpos_of_nonneg (by linarith) (by positivity)
    rw [roundedPositive, Real.smoothTransition.zero_of_nonpos ha, mul_zero, max_eq_right hn]
  · rw [abs_of_nonneg hp] at hs
    have ha : 1 ≤ (s + δ) / (2 * δ) := (le_div_iff₀ (by positivity : 0 < 2 * δ)).2 (by linarith)
    rw [roundedPositive, Real.smoothTransition.one_of_one_le ha, mul_one, max_eq_left hp]

theorem roundedPositive_abs (δ s : ℝ) : |roundedPositive δ s| ≤ |s| := by
  rw [roundedPositive, abs_mul, abs_of_nonneg (Real.smoothTransition.nonneg _)]
  exact mul_le_of_le_one_right (abs_nonneg _) (Real.smoothTransition.le_one _)

/-- The homotopy interpolates the two actual normal profiles pointwise. -/
def roundingProfile (δ : ℝ) (t : unitInterval) (s : ℝ) : ℝ :=
  (1 - (t : ℝ)) * max s 0 + (t : ℝ) * roundedPositive δ s

theorem roundingProfile_continuous (δ : ℝ) :
    Continuous (fun q : unitInterval × ℝ => roundingProfile δ q.1 q.2) :=
  ((continuous_const.sub (continuous_subtype_val.comp continuous_fst)).mul
    (continuous_snd.max continuous_const)).add
      ((continuous_subtype_val.comp continuous_fst).mul
        ((roundedPositive_smooth δ).continuous.comp continuous_snd))

theorem roundingProfile_initial (δ s : ℝ) : roundingProfile δ 0 s = max s 0 := by
  simp [roundingProfile]

theorem roundingProfile_terminal (δ s : ℝ) : roundingProfile δ 1 s = roundedPositive δ s := by
  simp [roundingProfile]

theorem roundingProfile_rim (δ : ℝ) (t : unitInterval) : roundingProfile δ t 0 = 0 := by
  simp [roundingProfile, roundedPositive_zero]

theorem roundingProfile_exterior {δ s : ℝ} (hδ : 0 < δ) (hs : δ ≤ |s|) (t : unitInterval) :
    roundingProfile δ t s = max s 0 := by
  rw [roundingProfile, roundedPositive_eq_posPart hδ hs]
  ring

theorem roundingProfile_abs (δ : ℝ) (t : unitInterval) (s : ℝ) :
    |roundingProfile δ t s| ≤ |s| := by
  have ht := unitInterval.nonneg t
  have ht' : 0 ≤ 1 - (t : ℝ) := sub_nonneg.mpr (unitInterval.le_one t)
  have hm : |max s 0| ≤ |s| := by
    rw [abs_of_nonneg (le_max_right _ _)]
    exact max_le (le_abs_self _) (abs_nonneg _)
  calc
    |roundingProfile δ t s| ≤ (1 - (t : ℝ)) * |max s 0| + (t : ℝ) * |roundedPositive δ s| := by
      simpa only [roundingProfile, abs_mul, abs_of_nonneg ht, abs_of_nonneg ht'] using
        abs_add_le ((1 - (t : ℝ)) * max s 0) ((t : ℝ) * roundedPositive δ s)
    _ ≤ (1 - (t : ℝ)) * |s| + (t : ℝ) * |s| :=
      add_le_add (mul_le_mul_of_nonneg_left hm ht')
        (mul_le_mul_of_nonneg_left (roundedPositive_abs δ s) ht)
    _ = |s| := by ring

/-- Real phase offsets on the two physical ends of the original cylinder. -/
def roundingAngle (upper : Bool) (s v : ℝ) : ℝ :=
  (if upper then (1 : ℝ) else -1) * ((s - v) / 2)

theorem roundingAngle_abs {b : Bool} {s v δ : ℝ}
    (hs : |s| ≤ δ) (hv : |v| ≤ δ) : |roundingAngle b s v| ≤ δ := by
  have h := abs_sub_le s 0 v
  rw [sub_zero, zero_sub, abs_neg] at h
  cases b <;> simp [roundingAngle, abs_div] <;> linarith

end Poincare4D.Thm51Rows34
