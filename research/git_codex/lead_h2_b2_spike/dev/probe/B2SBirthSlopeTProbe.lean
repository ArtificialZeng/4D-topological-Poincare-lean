import B2SBirthSlopeX
noncomputable section
set_option autoImplicit false
namespace Poincare4D.B2S

/-- Norm control for the transverse error of a product cutoff. -/
theorem product_transverse_error {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {S a R c t u : ℝ} {dv : E}
    (hS : 0 ≤ S) (ha : 0 < a) (_hR : 0 < R) (_hc : 0 ≤ c)
    (ht : |t| ≤ 2*a) (hu0 : 0 ≤ u) (hu1 : u ≤ 1) (hdv : ‖dv‖ ≤ c/R) :
    ‖(S*t*u) • dv‖ ≤ S*(2*a)*(c/R) := by
  rw [norm_smul,Real.norm_eq_abs,abs_mul,abs_mul,abs_of_nonneg hS,abs_of_nonneg hu0]
  calc S * |t| * u * ‖dv‖ ≤ S*(2*a)*1*(c/R) := by gcongr
       _ = S*(2*a)*(c/R) := by ring

theorem product_transverse_lower {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {S a R c t u : ℝ} {g dv : E}
    (hS : 0 ≤ S) (ha : 0 < a) (hR : 0 < R) (hc : 0 ≤ c)
    (ht : |t| ≤ 2*a) (hu0 : 0 ≤ u) (hu1 : u ≤ 1) (hdv : ‖dv‖ ≤ c/R)
    (hg : 2*R ≤ ‖g‖) :
    2*R-S*(2*a)*(c/R) ≤ ‖g-(S*t*u) • dv‖ := by
  have he := product_transverse_error hS ha hR hc ht hu0 hu1 hdv
  have hn := norm_sub_norm_le g ((S*t*u) • dv)
  linarith

theorem product_transverse_positive {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {S a R c t u : ℝ} {g dv : E}
    (hS : 0 ≤ S) (ha : 0 < a) (hR : 0 < R) (hc : 0 ≤ c)
    (ht : |t| ≤ 2*a) (hu0 : 0 ≤ u) (hu1 : u ≤ 1) (hdv : ‖dv‖ ≤ c/R)
    (hg : 2*R ≤ ‖g‖) (hsmall : S*a*c < R^2) :
    0 < ‖g-(S*t*u) • dv‖ := by
  have hl := product_transverse_lower hS ha hR hc ht hu0 hu1 hdv hg
  have he : (S*(2*a)*(c/R))*R = 2*(S*a*c) := by field_simp
  have hpos : 0 < 2*R-S*(2*a)*(c/R) := by
    by_contra hn
    have hb : 2*R ≤ S*(2*a)*(c/R) := by linarith
    have hm := mul_le_mul_of_nonneg_right hb hR.le
    rw [he] at hm
    nlinarith
  exact hpos.trans_le hl

theorem smallBirthParameter_transverse {a R c : ℝ}
    (ha : 0 < a) (hR : 0 < R) (hc : 0 < c) :
    (smallBirthParameter a R c+smallBirthParameter a R c)*a*c < R^2 := by
  have hs := min_le_right (a^2/(16*(1+2*c))) (R^2/(16*a*c))
  have hd : 0 < 16*a*c := by positivity
  have hb := (le_div_iff₀ hd).mp hs
  unfold smallBirthParameter
  nlinarith [sq_pos_of_pos hR]
end Poincare4D.B2S
