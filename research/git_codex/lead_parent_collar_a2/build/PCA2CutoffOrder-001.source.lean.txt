import PCA2ReadoutPieces

noncomputable section
set_option autoImplicit false
namespace Poincare4D.ParentCollarLead.PCA2

/-- A quantitative bound at the zero endpoint of the actual smooth cutoff. -/
theorem smoothTransition_le_two_mul {x : ℝ} (hx : 0 ≤ x) : Real.smoothTransition x ≤ 2*x := by
  by_cases hh : 1/2 ≤ x
  · exact (Real.smoothTransition.le_one x).trans (by linarith)
  · by_cases hz : x = 0
    · subst x; norm_num [Real.smoothTransition.zero_of_nonpos]
    have hx0 : 0 < x := lt_of_le_of_ne hx (Ne.symm hz)
    have hb : 0 < 1-x := by linarith
    have hi : (1-x)⁻¹ ≤ 2 := by
      rw [inv_eq_one_div,div_le_iff₀ hb]
      linarith
    have he : Real.exp (2-x⁻¹) ≤ 2*x := by
      have h := Real.add_one_le_exp (x⁻¹-2)
      have hm := mul_le_mul_of_nonneg_left h hx
      have hix : x*x⁻¹ = 1 := mul_inv_cancel₀ hx0.ne'
      have hh' : 1 ≤ 2*x*Real.exp (x⁻¹-2) := by nlinarith
      rw [show 2-x⁻¹ = -(x⁻¹-2) by ring,Real.exp_neg,inv_eq_one_div]
      exact (div_le_iff₀ (Real.exp_pos _)).mpr hh'
    change expNegInvGlue x / (expNegInvGlue x + expNegInvGlue (1-x)) ≤ 2*x
    rw [expNegInvGlue,if_neg hx0.not_ge,expNegInvGlue,if_neg hb.not_ge]
    calc Real.exp (-x⁻¹)/(Real.exp (-x⁻¹)+Real.exp (-(1-x)⁻¹)) ≤
        Real.exp (-x⁻¹)/Real.exp (-(1-x)⁻¹) :=
        div_le_div_of_nonneg_left (Real.exp_pos _).le (Real.exp_pos _)
          (le_add_of_nonneg_left (Real.exp_pos _).le)
      _ = Real.exp (-x⁻¹- (-(1-x)⁻¹)) := (Real.exp_sub _ _).symm
      _ ≤ Real.exp (2-x⁻¹) := Real.exp_le_exp.mpr (by linarith)
      _ ≤ 2*x := he

theorem jCut_le_edge {η X : ℝ} (hη : 0 < η) (hX : 0 ≤ X) (hXη : X ≤ η) :
    jCut η X ≤ 4*(η-X)/η := by
  have ha : 0 ≤ 2-2*|X|/η := by
    rw [abs_of_nonneg hX]
    have hh : 2*X/η ≤ 2 := (div_le_iff₀ hη).mpr (by linarith)
    linarith
  have hh := smoothTransition_le_two_mul ha
  change Real.smoothTransition (2-2*|X|/η) ≤ _
  calc Real.smoothTransition (2-2*|X|/η) ≤ 2*(2-2*|X|/η) := hh
    _ = 4*(η-X)/η := by rw [abs_of_nonneg hX]; field_simp [hη.ne']; ring

end Poincare4D.ParentCollarLead.PCA2
