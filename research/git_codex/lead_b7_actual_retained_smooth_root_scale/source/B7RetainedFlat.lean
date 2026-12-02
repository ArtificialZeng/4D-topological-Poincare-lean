import B7RetainedRoot
import Mathlib.Analysis.SpecialFunctions.SmoothTransition

noncomputable section
set_option autoImplicit false
open Set Topology
open scoped ContDiff
namespace Poincare4D.B7RetainedScale

/-- A positive flat defect across the exact retained circle. -/
def flat (r : ℝ) (z : ℂ) : ℝ :=
  1 - (1/2 : ℝ) * Real.smoothTransition (Complex.normSq z - r^2)

def weight (i o : ℝ) (z : ℂ) : ℝ :=
  1 - Real.smoothTransition ((Complex.normSq z - i^2) / (o^2 - i^2))

theorem sqnorm_eq (z : ℂ) : Complex.normSq z = ‖z‖^2 := by
  rw [Complex.sq_norm]

theorem normSq_smooth : ContDiff ℝ ∞ Complex.normSq := by
  change ContDiff ℝ ∞ (fun z : ℂ => z.re * z.re + z.im * z.im)
  exact (Complex.reCLM.contDiff.mul Complex.reCLM.contDiff).add
    (Complex.imCLM.contDiff.mul Complex.imCLM.contDiff)

theorem flat_smooth (r : ℝ) : ContDiff ℝ ∞ (flat r) :=
  contDiff_const.sub (contDiff_const.mul
    (Real.smoothTransition.contDiff.comp (normSq_smooth.sub contDiff_const)))

theorem flat_bounds (r : ℝ) (z : ℂ) : 0 < flat r z ∧ flat r z ≤ 1 := by
  unfold flat
  constructor
  · linarith [Real.smoothTransition.le_one (Complex.normSq z - r ^ 2)]
  · linarith [Real.smoothTransition.nonneg (Complex.normSq z - r ^ 2)]

theorem flat_eq_one {r : ℝ} (hr : 0 ≤ r) (z : ℂ) :
    flat r z = 1 ↔ ‖z‖ ≤ r := by
  have he : flat r z = 1 ↔ Real.smoothTransition (Complex.normSq z - r^2) = 0 := by
    unfold flat
    constructor <;> intro h <;> linarith
  rw [he, Real.smoothTransition.zero_iff_nonpos, sqnorm_eq]
  constructor
  · intro h
    by_contra hn
    have hlt : r < ‖z‖ := lt_of_not_ge hn
    nlinarith [mul_pos (sub_pos.mpr hlt) (show 0 < ‖z‖ + r by linarith)]
  · intro h
    nlinarith [mul_nonneg (sub_nonneg.mpr h) (add_nonneg hr (norm_nonneg z))]

theorem weight_smooth (i o : ℝ) : ContDiff ℝ ∞ (weight i o) :=
  contDiff_const.sub (Real.smoothTransition.contDiff.comp
    ((normSq_smooth.sub contDiff_const).div_const _))

theorem weight_bounds (i o : ℝ) (z : ℂ) : 0 ≤ weight i o z ∧ weight i o z ≤ 1 :=
  ⟨sub_nonneg.mpr (Real.smoothTransition.le_one _),
    sub_le_self _ (Real.smoothTransition.nonneg _)⟩

theorem weight_one {i o : ℝ} (hi : 0 ≤ i) (hio : i < o) {z : ℂ} (hz : ‖z‖ ≤ i) :
    weight i o z = 1 := by
  have hden : 0 < o^2 - i^2 := by
    nlinarith [mul_pos (sub_pos.mpr hio) (show 0 < o+i by linarith)]
  have hnum : Complex.normSq z - i^2 ≤ 0 := by
    rw [sqnorm_eq]
    nlinarith [mul_nonneg (sub_nonneg.mpr hz) (add_nonneg hi (norm_nonneg z))]
  unfold weight
  rw [Real.smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg hnum hden.le),sub_zero]

theorem weight_zero {i o : ℝ} (hi : 0 ≤ i) (hio : i < o) {z : ℂ} (hz : o ≤ ‖z‖) :
    weight i o z = 0 := by
  have hden : 0 < o^2 - i^2 := by
    nlinarith [mul_pos (sub_pos.mpr hio) (show 0 < o+i by linarith)]
  have hnum : 1 ≤ (Complex.normSq z - i^2) / (o^2 - i^2) := by
    apply (le_div_iff₀ hden).2
    rw [sqnorm_eq]
    nlinarith [mul_nonneg (sub_nonneg.mpr hz)
      (show 0 ≤ ‖z‖+o by linarith [norm_nonneg z])]
  unfold weight
  rw [Real.smoothTransition.one_of_one_le hnum,sub_self]

theorem blend_bounds {a b w : ℝ} (ha : 0 < a ∧ a ≤ 1) (hb : 0 < b ∧ b ≤ 1)
    (hw : 0 ≤ w ∧ w ≤ 1) :
    0 < a + w * (b - a) ∧ a + w * (b - a) ≤ 1 := by
  have h := hw.1.eq_or_lt
  constructor
  · rcases h with he | h
    · rw [← he]
      simpa using ha.1
    · nlinarith [mul_pos h hb.1, mul_nonneg (sub_nonneg.mpr hw.2) ha.1.le]
  · nlinarith [mul_nonneg hw.1 (sub_nonneg.mpr hb.2),
      mul_nonneg (sub_nonneg.mpr hw.2) (sub_nonneg.mpr ha.2)]

theorem blend_eq_one {a b w : ℝ} (ha : a ≤ 1) (hb : b ≤ 1)
    (hw : 0 ≤ w ∧ w ≤ 1) (he : a = 1 ↔ b = 1) :
    a + w * (b - a) = 1 ↔ a = 1 := by
  constructor
  · intro hab
    by_contra hn
    have ha' := lt_of_le_of_ne ha hn
    have hb' := lt_of_le_of_ne hb (fun h => hn (he.mpr h))
    rcases hw.1.eq_or_lt with hz | hz
    · rw [← hz, zero_mul,add_zero] at hab
      exact hn hab
    · nlinarith [mul_pos hz (sub_pos.mpr hb'),
        mul_nonneg (sub_nonneg.mpr hw.2) (sub_nonneg.mpr ha)]
  · intro h
    rw [h,he.mp h,sub_self,mul_zero,add_zero]

/-- The inner affine angular rule in the original phase, complex normal
and cylinder time coordinates, followed by the new vertical scale. -/
def nativeFlat (r lam : ℝ) (p : ℝ × ℂ × ℝ) : ℝ × ℂ × ℝ :=
  let z := (1 - p.2.2 + p.2.2 * lam) • p.2.1
  (p.1,z,p.2.2 * flat r z)

theorem nativeFlat_smooth (r lam : ℝ) : ContDiff ℝ ∞ (nativeFlat r lam) := by
  have ht : ContDiff ℝ ∞ (fun p : ℝ × ℂ × ℝ => p.2.2) := contDiff_snd.comp contDiff_snd
  have hz : ContDiff ℝ ∞ (fun p : ℝ × ℂ × ℝ => p.2.1) := contDiff_fst.comp contDiff_snd
  have h : ContDiff ℝ ∞ (fun p : ℝ × ℂ × ℝ => (1 - p.2.2 + p.2.2 * lam) • p.2.1) :=
    ((contDiff_const.sub ht).add (ht.mul contDiff_const)).smul hz
  exact contDiff_fst.prodMk (h.prodMk (ht.mul ((flat_smooth r).comp h)))

end Poincare4D.B7RetainedScale
