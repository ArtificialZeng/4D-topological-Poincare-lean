import SupportedTarget

noncomputable section
set_option autoImplicit false
namespace Poincare4D.ActualC3SupportedRounding
open Set Topology unitInterval
open scoped ContDiff
open ActualC3SmoothCrease (smoothCrease creaseMap)
open ActualC3NegativeNativeReadout (negativePhysical)
open ActualC3NativeRadiusReadout (readoutRect)

theorem eps_pos : 0 < eps := by norm_num [eps]

theorem chi_contDiff : ContDiff ℝ ∞ chi := by
  exact (Real.smoothTransition.contDiff.comp ((contDiff_const.mul contDiff_id).sub contDiff_const)).mul
    (Real.smoothTransition.contDiff.comp (contDiff_const.sub (contDiff_const.mul contDiff_id)))

theorem chi_bounds (t : ℝ) : 0 ≤ chi t ∧ chi t ≤ 1 := by
  refine ⟨mul_nonneg (Real.smoothTransition.nonneg _) (Real.smoothTransition.nonneg _), ?_⟩
  exact (mul_le_mul (Real.smoothTransition.le_one _) (Real.smoothTransition.le_one _)
    (Real.smoothTransition.nonneg _) (zero_le_one : (0 : ℝ) ≤ 1)).trans_eq (one_mul 1)

theorem chi_zero_left {t : ℝ} (ht : t ≤ 5/64) : chi t = 0 := by
  have h : 64*t-5 ≤ 0 := by linarith
  simp only [chi, Real.smoothTransition.zero_of_nonpos h, zero_mul]

theorem chi_zero_right {t : ℝ} (ht : 11/64 ≤ t) : chi t = 0 := by
  have h : 11-64*t ≤ 0 := by linarith
  simp only [chi, Real.smoothTransition.zero_of_nonpos h, mul_zero]

theorem chi_zero_outside (t : ℝ) (ht : t ≤ 5/64 ∨ 11/64 ≤ t) : chi t = 0 :=
  ht.elim chi_zero_left chi_zero_right

theorem chi_one {t : ℝ} (ht0 : 6/64 ≤ t) (ht1 : t ≤ 10/64) : chi t = 1 := by
  have h0 : 1 ≤ 64*t-5 := by linarith
  have h1 : 1 ≤ 11-64*t := by linarith
  simp only [chi, Real.smoothTransition.one_of_one_le h0,
    Real.smoothTransition.one_of_one_le h1, one_mul]

theorem K_eq_prod : K = Icc (5/64 : ℝ) (11/64) ×ˢ Icc (1/8-eps) (1/8+eps) := by
  ext x
  change (5/64 ≤ x.1 ∧ x.1 ≤ 11/64 ∧ |x.2-1/8| ≤ eps) ↔ _
  rw [abs_le]
  constructor
  · rintro ⟨h0,h1,h2,h3⟩
    exact ⟨⟨h0,h1⟩, by constructor <;> linarith⟩
  · rintro ⟨⟨h0,h1⟩,h2,h3⟩
    exact ⟨h0,h1, by constructor <;> linarith⟩

theorem isCompact_K : IsCompact K := by
  rw [K_eq_prod]
  exact isCompact_Icc.prod isCompact_Icc

theorem K_subset_readoutRect : K ⊆ readoutRect := by
  rintro x ⟨h0,h1,hq⟩
  have habs := abs_le.mp hq
  change x.1 ∈ Ioo (1/16 : ℝ) (3/16) ∧ x.2 ∈ Ioo (31/256 : ℝ) (33/256)
  dsimp [eps] at habs
  exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith [habs.1], by linarith [habs.2]⟩⟩

theorem weight_bounds (s : I) (t : ℝ) : 0 ≤ (s:ℝ)*chi t ∧ (s:ℝ)*chi t ≤ 1 := by
  exact ⟨mul_nonneg s.property.1 (chi_bounds t).1,
    (mul_le_mul s.property.2 (chi_bounds t).2 (chi_bounds t).1
      (zero_le_one : (0 : ℝ) ≤ 1)).trans_eq (one_mul 1)⟩

theorem beta_bound (s : I) (t q : ℝ) : |beta s t q| ≤ |q| := by
  obtain ⟨hw0,hw1⟩ := weight_bounds s t
  have hm : |max q 0| ≤ |q| := by
    rw [abs_of_nonneg (le_max_right q 0)]
    exact max_le (le_abs_self q) (abs_nonneg q)
  have hb := ActualC3SmoothCrease.abs_smoothCrease_le eps q
  calc
    |beta s t q| ≤ |(1-(s:ℝ)*chi t)*max q 0| + |(s:ℝ)*chi t*smoothCrease eps q| :=
      abs_add_le _ _
    _ = (1-(s:ℝ)*chi t)*|max q 0| + ((s:ℝ)*chi t)*|smoothCrease eps q| := by
      rw [abs_mul, abs_mul, abs_of_nonneg (sub_nonneg.mpr hw1), abs_of_nonneg hw0]
    _ ≤ (1-(s:ℝ)*chi t)*|q| + ((s:ℝ)*chi t)*|q| :=
      add_le_add (mul_le_mul_of_nonneg_left hm (sub_nonneg.mpr hw1))
        (mul_le_mul_of_nonneg_left hb hw0)
    _ = |q| := by ring

theorem continuous_H : Continuous H := by
  unfold H creaseMap beta chi smoothCrease
  fun_prop

theorem beta_zero (t q : ℝ) : beta 0 t q = max q 0 := by simp [beta]

theorem beta_of_chi_zero (s : I) {t : ℝ} (ht : chi t = 0) (q : ℝ) :
    beta s t q = max q 0 := by simp [beta, ht]

theorem beta_of_radial_outside (s : I) (t : ℝ) {q : ℝ} (hq : eps ≤ |q|) :
    beta s t q = max q 0 := by
  unfold beta
  rw [ActualC3SmoothCrease.smoothCrease_eq_max eps_pos hq]
  ring

theorem H_zero (x : ℝ × ℝ) : H (0,x) = negativePhysical x := by
  exact (ActualC3SmoothCrease.creaseMap_congr x (beta_zero x.1 _)).trans
    (ActualC3SmoothCrease.creaseMap_max x)

theorem H_eq_original_outside (s : I) (x : ℝ × ℝ) (hx : x ∉ K) :
    H (s,x) = negativePhysical x := by
  have hb : beta s x.1 (x.2-1/8) = max (x.2-1/8) 0 := by
    by_cases h0 : 5/64 ≤ x.1
    · by_cases h1 : x.1 ≤ 11/64
      · have hq : eps < |x.2-1/8| := lt_of_not_ge (fun hq => hx ⟨h0,h1,hq⟩)
        exact beta_of_radial_outside s x.1 hq.le
      · exact beta_of_chi_zero s (chi_zero_right (le_of_lt (lt_of_not_ge h1))) _
    · exact beta_of_chi_zero s (chi_zero_left (le_of_lt (lt_of_not_ge h0))) _
  exact (ActualC3SmoothCrease.creaseMap_congr x hb).trans
    (ActualC3SmoothCrease.creaseMap_max x)

theorem H_one_core (x : ℝ × ℝ) (ht0 : 6/64 ≤ x.1) (ht1 : x.1 ≤ 10/64) :
    H (1,x) = creaseMap (smoothCrease eps) x := by
  apply ActualC3SmoothCrease.creaseMap_congr x
  simp [beta, chi_one ht0 ht1]

end Poincare4D.ActualC3SupportedRounding
