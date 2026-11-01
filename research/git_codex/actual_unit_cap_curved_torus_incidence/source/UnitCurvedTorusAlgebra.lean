import UnitCurvedTorusTarget

noncomputable section
set_option autoImplicit false
namespace Poincare4D.ActualUnitCapCurvedTorusIncidence

def normalCircleExpression (beta : ℂ) (epsilon x y : ℝ) : ℝ :=
  2*(beta.re*x+beta.im*y)+epsilon*(x^2+y^2)

theorem normal_circle_norm_sq (beta : ℂ) (epsilon x y : ℝ) :
    ‖beta+(epsilon : ℂ)*((x : ℂ)+Complex.I*(y : ℂ))‖^2=
      ‖beta‖^2+epsilon*normalCircleExpression beta epsilon x y := by
  simp only [Complex.sq_norm,Complex.normSq_apply,Complex.add_re,Complex.add_im,
    Complex.mul_re,Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,
    Complex.I_re,Complex.I_im,zero_mul,mul_zero,one_mul,zero_add,add_zero,sub_zero]
  dsimp only [normalCircleExpression]
  ring

theorem normal_circle_norm_one_iff (beta : ℂ) (hbeta : ‖beta‖=1)
    (epsilon x y : ℝ) (hepsilon : 0<epsilon) :
    ‖beta+(epsilon : ℂ)*((x : ℂ)+Complex.I*(y : ℂ))‖=1 ↔
      normalCircleExpression beta epsilon x y=0 := by
  have hs := normal_circle_norm_sq beta epsilon x y
  rw [hbeta] at hs
  simp only [one_pow] at hs
  constructor
  · intro h
    rw [h] at hs
    have hz : epsilon*normalCircleExpression beta epsilon x y=0 := by nlinarith [hs]
    exact (mul_eq_zero.mp hz).resolve_left (ne_of_gt hepsilon)
  · intro h
    rw [h,mul_zero,add_zero] at hs
    nlinarith [norm_nonneg (beta+(epsilon : ℂ)*((x : ℂ)+Complex.I*(y : ℂ)))]

end Poincare4D.ActualUnitCapCurvedTorusIncidence
#print axioms Poincare4D.ActualUnitCapCurvedTorusIncidence.normal_circle_norm_one_iff
