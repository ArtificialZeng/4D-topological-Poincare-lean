import H2LRimPaste
import Mathlib.Topology.Order.IntermediateValue

noncomputable section
set_option autoImplicit false
open Set Function Topology
open scoped ContDiff

namespace Poincare4D.H2L

/-- Smooth throughout the slit tip, equal to the identity far into the
positive half-line. The negative half-line is the shared face. -/
def slitProfile (r s : ℝ) : ℝ := s * Real.smoothTransition (s/r)

private def signedSlitProfile (r s : ℝ) : ℝ := s * Real.smoothTransition (|s|/r)

theorem slitProfile_smooth (r : ℝ) : ContDiff ℝ ∞ (slitProfile r) :=
  contDiff_id.mul (Real.smoothTransition.contDiff.comp (contDiff_id.div_const _))

theorem slitProfile_zero {r s : ℝ} (hr : 0 < r) (hs : s ≤ 0) : slitProfile r s = 0 := by
  simp [slitProfile,Real.smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg hs hr.le)]

theorem slitProfile_nonneg {r : ℝ} (hr : 0 < r) (s : ℝ) : 0 ≤ slitProfile r s := by
  rcases le_total 0 s with h | h
  · exact mul_nonneg h (Real.smoothTransition.nonneg _)
  · rw [slitProfile_zero hr h]

theorem slitProfile_le {r s : ℝ} (hs : 0 ≤ s) : slitProfile r s ≤ s :=
  mul_le_of_le_one_right hs (Real.smoothTransition.le_one _)

private theorem signedSlit_odd (r s : ℝ) : signedSlitProfile r (-s) = -signedSlitProfile r s := by
  simp [signedSlitProfile]

private theorem signedSlit_strict {r : ℝ} (hr : 0 < r) : StrictMono (signedSlitProfile r) := by
  have hpos {x y : ℝ} (hx : 0 ≤ x) (hxy : x < y) : signedSlitProfile r x < signedSlitProfile r y := by
    have hy : 0 < y := hx.trans_lt hxy
    unfold signedSlitProfile
    rw [abs_of_nonneg hx,abs_of_pos hy]
    exact (mul_le_mul_of_nonneg_left
      (Real.smoothTransition.monotone (div_le_div_of_nonneg_right hxy.le hr.le)) hx).trans_lt
      (mul_lt_mul_of_pos_right hxy (Real.smoothTransition.pos_of_pos (div_pos hy hr)))
  intro x y hxy
  rcases le_total 0 x with hx | hx
  · exact hpos hx hxy
  · rcases le_total y 0 with hy | hy
    · have h := hpos (neg_nonneg.2 hy) (neg_lt_neg hxy)
      rw [signedSlit_odd,signedSlit_odd] at h
      linarith
    · have hz : signedSlitProfile r 0 = 0 := by simp [signedSlitProfile]
      have hx' : signedSlitProfile r x ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hx
        (Real.smoothTransition.nonneg _)
      by_cases hy' : y = 0
      · have h := hpos (x := 0) (y := -x) le_rfl (by linarith)
        rw [signedSlit_odd,hz] at h
        rw [hy',hz]
        linarith
      · rw [← hz] at hx'
        exact hx'.trans_lt (hpos le_rfl (lt_of_le_of_ne hy (Ne.symm hy')))

private theorem signedSlit_eq {r s : ℝ} (hr : 0 < r) (hs : r ≤ |s|) :
    signedSlitProfile r s = s := by
  have he : 1 ≤ |s|/r := (le_div_iff₀ hr).2 (by simpa using hs)
  simp [signedSlitProfile,Real.smoothTransition.one_of_one_le he]

private theorem signedSlit_surjective {r : ℝ} (hr : 0 < r) : Surjective (signedSlitProfile r) := by
  intro t
  let a := max r |t|
  have ha : 0 < a := hr.trans_le (le_max_left _ _)
  have h : Continuous (signedSlitProfile r) :=
    continuous_id.mul (Real.smoothTransition.continuous.comp (continuous_id.abs.div_const _))
  have hm : t ∈ Icc (signedSlitProfile r (-a)) (signedSlitProfile r a) := by
    rw [signedSlit_eq hr (by rw [abs_neg,abs_of_pos ha]; exact le_max_left _ _),
      signedSlit_eq hr (by rw [abs_of_pos ha]; exact le_max_left _ _)]
    exact abs_le.mp (le_max_right _ _)
  obtain ⟨s,_,hs⟩ := intermediate_value_Icc (show -a ≤ a by linarith) h.continuousOn hm
  exact ⟨s,hs⟩

/-- The first shear runs in the inverse signed profile. -/
def slitInverse {r : ℝ} (hr : 0 < r) : ℝ ≃o ℝ :=
  ((signedSlit_strict hr).orderIsoOfSurjective _ (signedSlit_surjective hr)).symm

private theorem slitInverse_nonneg {r : ℝ} (hr : 0 < r) {v : ℝ} (hv : 0 ≤ v) :
    0 ≤ slitInverse hr v := by
  have hz : signedSlitProfile r 0 = 0 := by simp [signedSlitProfile]
  have h := (slitInverse hr).monotone hv
  have hzero : slitInverse hr (signedSlitProfile r 0) = 0 :=
    StrictMono.orderIsoOfSurjective_symm_apply_self _ (signedSlit_strict hr) (signedSlit_surjective hr) 0
  have hi : slitInverse hr 0 = 0 := (congrArg (slitInverse hr) hz.symm).trans hzero
  rwa [hi] at h

theorem slitInverse_le_r {r : ℝ} (hr : 0 < r) {v : ℝ} (hv : v ≤ r) : slitInverse hr v ≤ r := by
  have h := (slitInverse hr).monotone hv
  have hr' : signedSlitProfile r r = r := signedSlit_eq hr (le_abs_self _)
  have hfix : slitInverse hr (signedSlitProfile r r) = r :=
    StrictMono.orderIsoOfSurjective_symm_apply_self _ (signedSlit_strict hr) (signedSlit_surjective hr) r
  have hi : slitInverse hr r = r := (congrArg (slitInverse hr) hr'.symm).trans hfix
  rwa [hi] at h

theorem slitInverse_criterion {r : ℝ} (hr : 0 < r) {v : ℝ} (hv : 0 ≤ v) (a : ℝ) :
    0 ≤ a + slitInverse hr v ↔ slitProfile r (-a) ≤ v := by
  rcases le_total 0 a with ha | ha
  · rw [slitProfile_zero hr (neg_nonpos.2 ha)]
    exact iff_of_true (add_nonneg ha (slitInverse_nonneg hr hv)) hv
  · have hs : signedSlitProfile r (-a) = slitProfile r (-a) := by
      unfold signedSlitProfile slitProfile
      rw [abs_of_nonneg (neg_nonneg.2 ha)]
    rw [← hs]
    have he : slitInverse hr (signedSlitProfile r (-a)) = -a :=
      StrictMono.orderIsoOfSurjective_symm_apply_self _ (signedSlit_strict hr) (signedSlit_surjective hr) (-a)
    have hiff : signedSlitProfile r (-a) ≤ v ↔ -a ≤ slitInverse hr v := by
      calc _ ↔ slitInverse hr (signedSlitProfile r (-a)) ≤ slitInverse hr v :=
          (slitInverse hr).le_iff_le.symm
        _ ↔ _ := by rw [he]
    rw [hiff]
    constructor <;> intro h <;> linarith

theorem slitInverse_abs_nonneg {r : ℝ} (hr : 0 < r) (v : ℝ) : 0 ≤ slitInverse hr |v| :=
  slitInverse_nonneg hr (abs_nonneg v)

end Poincare4D.H2L
