import CLRGeometry

noncomputable section
set_option autoImplicit false
open Set
namespace Poincare4D.ParentCollarLead.CLR
open ThreeStageSmoothAtlas
open GlobalSelfPlumbing (portRadius)
open BoundaryPeriodicOutside

theorem outward_coefficient_le_two {t u : ℝ}
    (ht : -(1/64 : ℝ) ≤ t) (ht0 : t ≤ 0) (hu : |u| ≤ 1/16) :
    outwardCoefficient t u ≤ 2 := by
  have hs : |Real.sin (u/2)| ≤ 1 := Real.abs_sin_le_one _
  have hc : |Real.cos (u/2)| ≤ 1 := Real.abs_cos_le_one _
  have hta : |t| ≤ 1/64 := by rw [abs_of_nonpos ht0]; linarith
  have h3 : |3-2*t| ≤ 4 := by rw [abs_of_nonneg (by linarith)]; linarith
  have h6 : |6-5*t| ≤ 7 := by rw [abs_of_nonneg (by linarith)]; linarith
  have h1 : |1-t| ≤ 2 := by rw [abs_of_nonneg (by linarith)]; linarith
  have hb1 : |2*t*(3-2*t)*Real.sin (u/2)| ≤ 1/8 := by
    calc
      _ = 2*|t| *|3-2*t| *|Real.sin (u/2)| := by rw [abs_mul,abs_mul,abs_mul]; norm_num
      _ ≤ 2*(1/64)*4*1 := by gcongr
      _ = _ := by norm_num
  have hb2 : |2*portRadius*t*(6-5*t)*(Real.sin (u/2))^2| ≤ 1/4 := by
    calc
      _ = (1/2)*|t| *|6-5*t| *|Real.sin (u/2)| ^2 := by
        simp only [abs_mul,abs_pow]; norm_num [portRadius]
      _ ≤ (1/2)*(1/64)*7*1^2 := by gcongr
      _ ≤ _ := by norm_num
  have hb3 : |4*u*t*(1-t)^2*Real.cos (u/2)| ≤ 1/4 := by
    calc
      _ = 4*|u| *|t| *|1-t| ^2*|Real.cos (u/2)| := by
        simp only [abs_mul,abs_pow]; norm_num
      _ ≤ 4*(1/16)*(1/64)*2^2*1 := by gcongr
      _ ≤ _ := by norm_num
  have hb0 : 3*portRadius*(1-t) ≤ 1 := by norm_num [portRadius]; linarith
  unfold outwardCoefficient
  linarith [(le_abs_self (2*t*(3-2*t)*Real.sin (u/2))),
    neg_le_abs (2*portRadius*t*(6-5*t)*(Real.sin (u/2))^2),
    neg_le_abs (4*u*t*(1-t)^2*Real.cos (u/2))]

theorem gamma_radius_lower {t u : ℝ}
    (ht : -(1/64 : ℝ) ≤ t) (ht0 : t ≤ 0) (hu : |u| ≤ 1/16) :
    portRadius + 2*t ≤ ‖gamma t u-1‖ := by
  have h := mul_le_mul_of_nonpos_left (outward_coefficient_le_two ht ht0 hu) ht0
  have hp := projection_le_norm t u
  rw [projection_eq] at hp
  linarith

theorem gamma_reflected_radius (t u : ℝ) : ‖gamma (1-t) u+1‖ = ‖gamma t u-1‖ := by
  rw [gamma_reflect]
  have he : -star (gamma t u)+1 = -star (gamma t u-1) := by simp; ring
  rw [he, norm_neg, norm_star]

theorem outside_radius_lower (negative j : Bool) (q : ℂ × ℂ)
    (hx : 0 ≤ jSide j*(q.1.re-jTau j))
    (hx1 : jSide j*(q.1.re-jTau j) ≤ 1/128) (hu : |q.2.re| ≤ 1/16) :
    portRadius-4*(jSide j*(q.1.re-jTau j)) ≤ (jOut negative j q).1.re := by
  let X := jSide j*(q.1.re-jTau j)
  have ht : -(1/64 : ℝ) ≤ -2*X := by dsimp [X]; linarith
  have ht0 : -2*X ≤ 0 := by dsimp [X]; linarith
  have hh := gamma_radius_lower ht ht0 hu
  cases j with
  | false =>
    simp only [jOut,jOutT,jShift,Bool.false_eq_true,↓reduceIte]
    dsimp [X,jSide,jTau] at hh ⊢
    norm_num at hh ⊢
    linarith
  | true =>
    simp only [jOut,jOutT,jShift,↓reduceIte,sub_neg_eq_add]
    change portRadius-4*X ≤ ‖gamma (2-2*q.1.re) q.2.re+1‖
    have he : 2-2*q.1.re = 1-(-2*X) := by dsimp [X,jSide,jTau]; norm_num; ring
    rw [he,gamma_reflected_radius]
    linarith

end Poincare4D.ParentCollarLead.CLR
