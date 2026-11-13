import HMRetract

noncomputable section
set_option autoImplicit false
namespace Poincare4D.H1.Handle.HM

/-- Derivative of Mathlib's flat exponential, including its flat endpoint. -/
theorem glue_hasDerivAt (x : ℝ) :
    HasDerivAt expNegInvGlue (x⁻¹ ^ 2 * expNegInvGlue x) x := by
  simpa using expNegInvGlue.hasDerivAt_polynomial_eval_inv_mul (1 : Polynomial ℝ) x

theorem glue_deriv_bounds (x : ℝ) :
    0 ≤ x⁻¹ ^ 2 * expNegInvGlue x ∧ x⁻¹ ^ 2 * expNegInvGlue x ≤ 2 := by
  refine ⟨mul_nonneg (sq_nonneg _) (expNegInvGlue.nonneg _), ?_⟩
  by_cases hx : x ≤ 0
  · simp [expNegInvGlue.zero_of_nonpos hx]
  · have hx' : 0 < x := lt_of_not_ge hx
    have he := Real.pow_div_factorial_le_exp x⁻¹ (inv_nonneg.mpr hx'.le) 2
    norm_num at he
    rw [expNegInvGlue, ite_eq_right hx, Real.exp_neg, ← div_eq_mul_inv]
    apply (div_le_iff₀ (Real.exp_pos _)).mpr
    nlinarith

theorem transition_denom_lower (x : ℝ) :
    (1 : ℝ)/9 ≤ expNegInvGlue x + expNegInvGlue (1-x) := by
  have hexp : Real.exp 2 < 9 := by
    have he := Real.exp_one_lt_three
    have hp := Real.exp_pos 1
    rw [show (2 : ℝ) = 1+1 by norm_num, Real.exp_add]
    nlinarith
  have hhalf : (1 : ℝ)/9 ≤ expNegInvGlue (1/2) := by
    norm_num [expNegInvGlue, Real.exp_neg]
    rw [← one_div (Real.exp 2)]
    apply (le_div_iff₀ (Real.exp_pos 2)).mpr
    linarith
  by_cases hx : (1 : ℝ)/2 ≤ x
  · have hm := expNegInvGlue.monotone hx
    have hp := expNegInvGlue.nonneg (1-x)
    linarith
  · have hm := expNegInvGlue.monotone (show (1 : ℝ)/2 ≤ 1-x by linarith)
    have hp := expNegInvGlue.nonneg x
    linarith

theorem transition_hasDerivAt (x : ℝ) :
    HasDerivAt Real.smoothTransition
      ((x⁻¹ ^ 2 * expNegInvGlue x * expNegInvGlue (1-x) +
        expNegInvGlue x * ((1-x)⁻¹ ^ 2 * expNegInvGlue (1-x))) /
        (expNegInvGlue x + expNegInvGlue (1-x)) ^ 2) x := by
  have hf := glue_hasDerivAt x
  have hg := (glue_hasDerivAt (1-x)).comp x ((hasDerivAt_const x 1).sub (hasDerivAt_id x))
  have h := hf.div (hf.add hg) (Real.smoothTransition.pos_denom x).ne'
  convert h using 1 <;> ring

/-- A certified uniform bound with ample margin: 0 ≤ smoothTransition' ≤ 18. -/
theorem transition_deriv_bounds (x : ℝ) :
    0 ≤ deriv Real.smoothTransition x ∧ deriv Real.smoothTransition x ≤ 18 := by
  rw [(transition_hasDerivAt x).deriv]
  have hx := glue_deriv_bounds x
  have hy := glue_deriv_bounds (1-x)
  have fx := expNegInvGlue.nonneg x
  have fy := expNegInvGlue.nonneg (1-x)
  have hd := transition_denom_lower x
  have hp := Real.smoothTransition.pos_denom x
  have hn : x⁻¹ ^ 2 * expNegInvGlue x * expNegInvGlue (1-x) +
      expNegInvGlue x * ((1-x)⁻¹ ^ 2 * expNegInvGlue (1-x)) ≤
      2*(expNegInvGlue x + expNegInvGlue (1-x)) := by
    nlinarith [mul_le_mul_of_nonneg_right hx.2 fy,
      mul_le_mul_of_nonneg_left hy.2 fx]
  constructor
  · apply div_nonneg
    · positivity
    · positivity
  · apply (div_le_iff₀ (sq_pos_of_pos hp)).mpr
    have hh : 2*(expNegInvGlue x + expNegInvGlue (1-x)) ≤
        18*(expNegInvGlue x + expNegInvGlue (1-x))^2 := by
      nlinarith [mul_nonneg hp.le (show 0 ≤ 18*(expNegInvGlue x + expNegInvGlue (1-x))-2 by linarith)]
    exact hn.trans hh

/-- The numerical inequality requested by the frozen model's regularity argument. -/
theorem transition_slope_lt (x : ℝ) : |deriv Real.smoothTransition x| < (999 : ℝ)/2 := by
  rw [abs_of_nonneg (transition_deriv_bounds x).1]
  linarith [(transition_deriv_bounds x).2]

theorem beta_hasDerivAt (s : ℝ) :
    HasDerivAt beta (deriv Real.smoothTransition ((1000-s)/999) * (-(1:ℝ)/999)) s := by
  have ht : HasDerivAt Real.smoothTransition
      (deriv Real.smoothTransition ((1000-s)/999)) ((1000-s)/999) := by
    rw [(transition_hasDerivAt _).deriv]
    exact transition_hasDerivAt _
  have hi : HasDerivAt (fun s : ℝ => (1000-s)/999) (-(1:ℝ)/999) s := by
    convert (((hasDerivAt_const s 1000).sub (hasDerivAt_id s)).div_const 999) using 1 <;> norm_num
  exact ht.comp s hi

theorem beta_deriv_bounds (s : ℝ) :
    -(18 : ℝ)/999 ≤ deriv beta s ∧ deriv beta s ≤ 0 := by
  rw [(beta_hasDerivAt s).deriv]
  have h := transition_deriv_bounds ((1000-s)/999)
  constructor <;> nlinarith

theorem mu1_radial_coefficients (s : ℝ) :
    0 < 1 + 2 * deriv beta s ∧ -1 + 4 * deriv beta s < 0 := by
  have h := beta_deriv_bounds s
  constructor <;> linarith

end Poincare4D.H1.Handle.HM
