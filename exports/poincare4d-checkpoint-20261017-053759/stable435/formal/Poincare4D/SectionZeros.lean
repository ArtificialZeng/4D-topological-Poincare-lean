import Poincare4D.ZeroPositions
import Poincare4D.NormalSectionConstruction

/-!
The exact zeros and actual polynomial germs of the explicit cutoff field.
The normal section is the literal bounded section constructed in the imported
source.  These results do not define or identify a preferred longitude.
-/

noncomputable section

open Set Metric Topology
open Poincare4D.GlobalSelfPlumbing
open Poincare4D.GlobalPlumbingCore
open Poincare4D.GlobalPlumbingPushOff
open Poincare4D.NormalSectionConstruction

namespace Poincare4D.NormalSectionZeros

theorem weight_ne_zero_bounds {z : Plane} (hz : weight z ≠ 0) :
    ‖z‖ < 3 / 2 ∧ |z.im| < 1 / 2 := by
  have he : ∃ b : Bool, beta b z ≠ 0 := by
    by_cases h : beta false z = 0
    · exact ⟨true, by simpa [weight, h] using hz⟩
    · exact ⟨false, h⟩
  obtain ⟨b, hb⟩ := he
  have hd : dist z (GlobalSelfPlumbing.center b) < 1 / 2 :=
    (beta_pos_iff_dist_lt b z).mp (lt_of_le_of_ne (beta_nonneg b z) (Ne.symm hb))
  refine ⟨by linarith [norm_le_dist_center_add_one b z], ?_⟩
  have hi := Complex.abs_im_le_norm (z - GlobalSelfPlumbing.center b)
  have hc : (GlobalSelfPlumbing.center b).im = 0 := by
    cases b <;> norm_num [GlobalSelfPlumbing.center]
  simp only [Complex.sub_im, hc, sub_zero] at hi
  rw [← dist_eq_norm] at hi
  exact hi.trans_lt hd

theorem polynomial_re_of_alpha_zero {z : Plane} (hz : alpha z = 0) :
    (polynomial z).re = (z.re^2 - z.im^2 + 9 / 4) / 9 := by
  rw [polynomial_of_alpha_zero hz]
  norm_num [pow_two, Complex.mul_re, Complex.div_re]

theorem field_re (z : Plane) :
    (field z).re = (1 - weight z) * (polynomial z).re + weight z := by
  simp [field, Complex.mul_re]

theorem field_re_pos_of_weight_ne_zero {z : Plane} (hz : weight z ≠ 0) :
    0 < (field z).re := by
  obtain ⟨hn, hi⟩ := weight_ne_zero_bounds hz
  have ha : alpha z = 0 := alpha_eq_zero_of_norm_le (by linarith)
  have hp : 0 < (polynomial z).re := by
    rw [polynomial_re_of_alpha_zero ha]
    obtain ⟨hi₁, hi₂⟩ := abs_lt.mp hi
    nlinarith [sq_nonneg z.re, mul_pos (by linarith : 0 < 1 / 2 - z.im)
      (by linarith : 0 < 1 / 2 + z.im)]
  rw [field_re]
  have hw := weight_le_one z
  have hwpos : 0 < weight z := lt_of_le_of_ne (weight_nonneg z) (Ne.symm hz)
  exact add_pos_of_nonneg_of_pos (mul_nonneg (by linarith) hp.le) hwpos

theorem polynomial_eq_zero_iff (z : Plane) :
    polynomial z = 0 ↔ z = zeroPoint false ∨ z = zeroPoint true := by
  constructor
  · intro hp
    have he : z^2 = -(9 / 4 : Plane) * (1 - (alpha z : Plane)) := by
      have hnum := (div_eq_zero_iff).mp hp
      have hsum : z^2 + (9 / 4 : Plane) * (1 - (alpha z : Plane)) = 0 := by
        rcases hnum with h | h
        · exact h
        · norm_num at h
      linear_combination hsum
    have hn := congrArg norm he
    rw [norm_pow, norm_mul, norm_neg, norm_one_sub_real_coe _ (alpha_le_one z)] at hn
    norm_num at hn
    have ha := alpha_nonneg z
    have hz : ‖z‖ ≤ 3 / 2 := by nlinarith [norm_nonneg z]
    have hα : alpha z = 0 := alpha_eq_zero_of_norm_le (by linarith)
    apply (quadratic_eq_zero_iff z).mp
    rw [polynomial_of_alpha_zero hα] at hp
    exact (div_eq_zero_iff.mp hp).resolve_right (by norm_num)
  · intro hz
    have hn : ‖z‖ = 3 / 2 := by rcases hz with rfl | rfl <;> exact norm_zeroPoint _
    rw [polynomial_of_alpha_zero (alpha_eq_zero_of_norm_le (by rw [hn]; norm_num))]
    rw [(quadratic_eq_zero_iff z).mpr hz]
    simp

theorem field_eq_zero_iff (z : Plane) :
    field z = 0 ↔ z = zeroPoint false ∨ z = zeroPoint true := by
  constructor
  · intro hz
    have hw : weight z = 0 := by
      by_contra h
      have hp := field_re_pos_of_weight_ne_zero h
      rw [hz] at hp
      norm_num at hp
    rw [field_of_weight_zero hw] at hz
    exact (polynomial_eq_zero_iff z).mp hz
  · intro hz
    have hw : weight z = 0 := by
      have hdist (b : Bool) : 1 / 2 ≤ dist z (GlobalSelfPlumbing.center b) := by
        rcases hz with rfl | rfl
        · exact (by norm_num : (1 / 2 : ℝ) ≤ 3 / 2).trans (zeroPoint_far_from_center false b)
        · exact (by norm_num : (1 / 2 : ℝ) ≤ 3 / 2).trans (zeroPoint_far_from_center true b)
      simp [weight, beta_eq_zero_of_dist_ge false (hdist false),
        beta_eq_zero_of_dist_ge true (hdist true)]
    rw [field_of_weight_zero hw]
    exact (polynomial_eq_zero_iff z).mpr hz

theorem field_near_zeroPoint (b : Bool) {z : Plane}
    (hz : z ∈ ball (zeroPoint b) (1 / 8)) :
    field z = (z^2 + (9 / 4 : Plane)) / 9 := by
  have ha := alpha_eq_zero_of_norm_le (near_zeroPoint_norm hz).le
  have hw : weight z = 0 := by
    simp [weight, beta_eq_zero_of_dist_ge false (near_zeroPoint_far_from_center hz false).le,
      beta_eq_zero_of_dist_ge true (near_zeroPoint_far_from_center hz true).le]
  rw [field_of_weight_zero hw, polynomial_of_alpha_zero ha]

theorem field_eventuallyEq_polynomial (b : Bool) :
    field =ᶠ[𝓝 (zeroPoint b)] (fun z => (z^2 + (9 / 4 : Plane)) / 9) := by
  filter_upwards [Metric.ball_mem_nhds (zeroPoint b) (by norm_num : (0 : ℝ) < 1 / 8)] with z hz
  exact field_near_zeroPoint b hz

theorem normalSection_eq_zero_iff (negative : Bool) (w : NormalDisk)
    (hw : (w : Plane) ≠ 0) (x : SourceDisk) :
    (normalSection negative w x : Plane) = 0 ↔
      x = zeroSource false ∨ x = zeroSource true := by
  rw [normalSection_apply, mul_eq_zero]
  simp only [hw, false_or]
  have ht : KinkyPlumbing.planeTwist (!negative) (field (x : Plane)) = 0 ↔
      field (x : Plane) = 0 := by
    cases negative <;> simp [KinkyPlumbing.planeTwist]
  rw [ht, field_eq_zero_iff]
  constructor
  · rintro (h | h)
    · exact Or.inl (Subtype.ext h)
    · exact Or.inr (Subtype.ext h)
  · rintro (h | h)
    · exact Or.inl (congrArg Subtype.val h)
    · exact Or.inr (congrArg Subtype.val h)

theorem normalSection_near_zeroPoint (negative b : Bool) (w : NormalDisk) (x : SourceDisk)
    (hx : (x : Plane) ∈ ball (zeroPoint b) (1 / 8)) :
    (normalSection negative w x : Plane) =
      (w : Plane) * KinkyPlumbing.planeTwist (!negative)
        (((x : Plane)^2 + (9 / 4 : Plane)) / 9) := by
  rw [normalSection_apply, field_near_zeroPoint b hx]

theorem normalField_eventuallyEq_polynomial (negative b : Bool) (w : Plane) :
    (fun z : Plane => w * KinkyPlumbing.planeTwist (!negative) (field z)) =ᶠ[𝓝 (zeroPoint b)]
      (fun z => w * KinkyPlumbing.planeTwist (!negative) ((z^2 + (9 / 4 : Plane)) / 9)) := by
  filter_upwards [field_eventuallyEq_polynomial b] with z hz
  rw [hz]

theorem normalSection_eventuallyEq_polynomial (negative b : Bool) (w : NormalDisk) :
    (fun x : SourceDisk => (normalSection negative w x : Plane)) =ᶠ[𝓝 (zeroSource b)]
      (fun x => (w : Plane) * KinkyPlumbing.planeTwist (!negative)
        (((x : Plane)^2 + (9 / 4 : Plane)) / 9)) := by
  have h : ContinuousAt (fun x : SourceDisk => (x : Plane)) (zeroSource b) :=
    continuous_subtype_val.continuousAt
  have he : (fun x : SourceDisk => (x : Plane)) ⁻¹' ball (zeroPoint b) (1 / 8) ∈
      𝓝 (zeroSource b) := h.preimage_mem_nhds
        (Metric.ball_mem_nhds (zeroPoint b) (by norm_num : (0 : ℝ) < 1 / 8))
  filter_upwards [he] with x hx
  exact normalSection_near_zeroPoint negative b w x hx

end Poincare4D.NormalSectionZeros
