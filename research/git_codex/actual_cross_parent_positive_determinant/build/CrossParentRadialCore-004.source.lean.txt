import CrossParentJacobianTools
import SeamCoords

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 8000000
namespace Poincare4D.ActualCrossParentPositiveDeterminant
open ThreeStageSmoothAtlas
open GlobalSelfPlumbing (normalRadius)

def radialPolarStage (p : V) : V :=
  (collarRadius1 p.2.im p.1.re • expI p.1.im,
   collarRadius2 p.2.im p.1.re • expI p.2.re)

/-- The actual regularized radii and polar angles, with the native coordinate ordering. -/
theorem radial_polar_det (p : V) (hd : 0 < p.2.im) :
    DifferentiableAt ℝ radialPolarStage p ∧
    LinearMap.det (fderiv ℝ radialPolarStage p).toLinearMap =
      (1-p.2.im/(2*Real.sqrt (p.1.re^2+p.2.im^2))) *
        collarRadius1 p.2.im p.1.re * collarRadius2 p.2.im p.1.re := by
  have h0 := c0.hasFDerivAt (x := p)
  have h1 := c1.hasFDerivAt (x := p)
  have h2 := c2.hasFDerivAt (x := p)
  have h3 := c3.hasFDerivAt (x := p)
  let T := Real.sqrt (p.1.re^2+p.2.im^2)
  have hT : 0 < T := Real.sqrt_pos.mpr (by nlinarith [sq_nonneg p.1.re])
  have hQ : p.1.re^2+p.2.im^2 ≠ 0 := by nlinarith [sq_nonneg p.1.re]
  have hS := ((h0.pow 2).add (h3.pow 2)).sqrt hQ
  let ds : D := T⁻¹ • (p.1.re • c0 + p.2.im • c3)
  have hSS : HasFDerivAt (fun q : V => Real.sqrt (q.1.re^2+q.2.im^2)) ds p := by
    convert hS using 1
    · rfl
    · apply ContinuousLinearMap.ext
      intro z
      simp only [ds, smul_apply, add_apply, c0_apply, c3_apply,
        Pi.add_apply, smul_eq_mul, pow_one, Nat.reduceSub, one_div]
      dsimp [T]
      ring
  let dr1 : D := (2:ℝ)⁻¹ • (c0+ds)-c3
  let dr2 : D := (2:ℝ)⁻¹ • (-c0+ds)-c3
  have hR1 : HasFDerivAt (fun q : V => collarRadius1 q.2.im q.1.re) dr1 p :=
    ((hdiv (h0.add hSS) 2).const_add normalRadius).sub h3
  have hR2 : HasFDerivAt (fun q : V => collarRadius2 q.2.im q.1.re) dr2 p :=
    ((hdiv (h0.neg.add hSS) 2).const_add normalRadius).sub h3
  let E1 := expI p.1.im
  let E2 := expI p.2.re
  let r1 := collarRadius1 p.2.im p.1.re
  let r2 := collarRadius2 p.2.im p.1.re
  have hE1 := (hasDerivAt_expI p.1.im).hasFDerivAt.comp p h1
  have hE2 := (hasDerivAt_expI p.2.re).hasFDerivAt.comp p h2
  have hF : HasFDerivAt radialPolarStage
      ((r1 • ((ContinuousLinearMap.toSpanSingleton ℝ (Complex.I*E1)).comp c1) + dr1.smulRight E1).prod
       (r2 • ((ContinuousLinearMap.toSpanSingleton ℝ (Complex.I*E2)).comp c2) + dr2.smulRight E2)) p := by
    convert (hR1.smul hE1).prodMk (hR2.smul hE2) using 1
    · rfl
    · rfl
  refine ⟨hF.differentiableAt, ?_⟩
  let a := (1+p.1.re/T)/2
  let b := p.2.im/(2*T)-1
  let c := (-1+p.1.re/T)/2
  have hM : LinearMap.toMatrix basis4 basis4 (fderiv ℝ radialPolarStage p).toLinearMap =
      !![a*E1.re,-r1*E1.im,0,b*E1.re;
         a*E1.im,r1*E1.re,0,b*E1.im;
         c*E2.re,0,-r2*E2.im,b*E2.re;
         c*E2.im,0,r2*E2.re,b*E2.im] := by
    rw [hF.fderiv, real_matrix]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp only [dr1,dr2,ds,a,b,c,ContinuousLinearMap.prod_apply, add_apply,
        sub_apply, smul_apply, neg_apply,
        ContinuousLinearMap.comp_apply, ContinuousLinearMap.smulRight_apply,
        ContinuousLinearMap.toSpanSingleton_apply, c0_apply,c1_apply,c2_apply,c3_apply,
        Complex.zero_re,Complex.zero_im,Complex.one_re,Complex.one_im,Complex.I_re,Complex.I_im,
        Complex.add_re,Complex.add_im,Complex.smul_re,Complex.smul_im,Complex.mul_re,Complex.mul_im,
        smul_eq_mul, zero_mul,mul_zero,one_mul,mul_one,add_zero,zero_add, neg_zero,neg_mul,
        div_eq_mul_inv, mul_inv_rev]
    all_goals ring
  have hE1sq : E1.re^2+E1.im^2 = 1 := by
    calc
      _ = Complex.normSq E1 := by simp [Complex.normSq_apply, pow_two]
      _ = ‖E1‖^2 := Complex.normSq_eq_norm_sq _
      _ = 1 := by simp [E1,norm_expI]
  have hE2sq : E2.re^2+E2.im^2 = 1 := by
    calc
      _ = Complex.normSq E2 := by simp [Complex.normSq_apply, pow_two]
      _ = ‖E2‖^2 := Complex.normSq_eq_norm_sq _
      _ = 1 := by simp [E2,norm_expI]
  have hDet : LinearMap.det (fderiv ℝ radialPolarStage p).toLinearMap =
      (a-c)*(-b)*r1*r2*(E1.re^2+E1.im^2)*(E2.re^2+E2.im^2) := by
    rw [← LinearMap.det_toMatrix basis4,hM,Matrix.det_succ_row_zero]
    simp [Fin.sum_univ_succ,Matrix.submatrix_apply,Matrix.det_fin_three,
      show (1:Fin 4).succAbove (2:Fin 3) = 3 from rfl,
      show (3:Fin 4).succAbove (2:Fin 3) = 2 from rfl]
    ring
  rw [hDet,hE1sq,hE2sq]
  dsimp [a,b,c,r1,r2,T]
  ring

theorem radial_polar_det_positive (p : V) (hd : 0 < p.2.im) (hR : p.2.im < normalRadius) :
    0 < LinearMap.det (fderiv ℝ radialPolarStage p).toLinearMap := by
  rw [(radial_polar_det p hd).2]
  have hT : 0 < Real.sqrt (p.1.re^2+p.2.im^2) :=
    Real.sqrt_pos.mpr (by nlinarith [sq_nonneg p.1.re])
  have hb := (sqrt_sum_bounds p.1.re p.2.im).2.1
  rw [abs_of_pos hd] at hb
  have hf : 0 < 1-p.2.im/(2*Real.sqrt (p.1.re^2+p.2.im^2)) := by
    have hlt : p.2.im < 2*Real.sqrt (p.1.re^2+p.2.im^2) := by linarith
    exact sub_pos.mpr ((div_lt_one (by positivity)).mpr hlt)
  have hr := collarRadius_bounds hd.le p.1.re
  have hr1 : 0 < collarRadius1 p.2.im p.1.re := by linarith [hr.1]
  have hr2 : 0 < collarRadius2 p.2.im p.1.re := by linarith [hr.2.1]
  exact mul_pos (mul_pos hf hr1) hr2

end Poincare4D.ActualCrossParentPositiveDeterminant
#print axioms Poincare4D.ActualCrossParentPositiveDeterminant.radial_polar_det_positive
