import PCTSSmoothAngles

noncomputable section
set_option autoImplicit false
open Set Metric
namespace Poincare4D.ParentCollarLead
namespace PCTS
open ThreeStageSmoothAtlas PCA2
open GlobalSelfPlumbing (Ambient portRadius normalRadius)
open BoundaryPeriodicLocal (epsilon phaseConstant)
open BoundaryPeriodicOutside (hump smoothstep gammaY)

theorem time_poly_bounds (t : ℝ)
    (ht : t ∈ Icc (-1/64 : ℝ) 0 ∨ t ∈ Icc (1 : ℝ) (65/64)) :
    |hump t| ≤ 1/32 ∧ 0 ≤ smoothstep t ∧ smoothstep t ≤ 1 := by
  have hx : ∀ x : ℝ, 0 ≤ x → x ≤ 1/64 →
      x*(1+x) ≤ 1/32 ∧ 0 ≤ 3*x^2+2*x^3 ∧ 3*x^2+2*x^3 ≤ 1 := by
    intro x h0 h1
    have h2 := mul_nonneg h0 (sub_nonneg.mpr h1)
    have h3 := mul_nonneg (sq_nonneg x) (sub_nonneg.mpr h1)
    refine ⟨by nlinarith, by positivity, by nlinarith⟩
  rcases ht with ht|ht
  · obtain ⟨ha,hb,hc⟩ := hx (-t) (by linarith [ht.2]) (by linarith [ht.1])
    have ht0 := ht.1
    have ht1 := ht.2
    unfold hump smoothstep
    rw [abs_le]
    refine ⟨⟨by nlinarith,by nlinarith [sq_nonneg t]⟩,?_,?_⟩ <;> nlinarith
  · obtain ⟨ha,hb,hc⟩ := hx (t-1) (by linarith [ht.1]) (by linarith [ht.2])
    have ht0 := ht.1
    have ht1 := ht.2
    have hp := mul_nonneg (show 0 ≤ t-1 by linarith) (show 0 ≤ t by linarith)
    unfold hump smoothstep
    rw [abs_le]
    refine ⟨⟨by nlinarith,by nlinarith⟩,?_,?_⟩ <;> nlinarith

theorem jOut_time_bounds (j : Bool) (q : Ambient)
    (hlo : 0 ≤ jSide j * (q.1.re-jTau j))
    (hhi : jSide j * (q.1.re-jTau j) ≤ 1/128) :
    jOutT j q ∈ Icc (-1/64 : ℝ) 0 ∨ jOutT j q ∈ Icc (1 : ℝ) (65/64) := by
  cases j
  · left
    simp only [jSide,jTau,Bool.false_eq_true,↓reduceIte,one_mul,sub_zero] at hlo hhi
    constructor <;> dsimp [jOutT] <;> linarith
  · right
    simp only [jSide,jTau,↓reduceIte,neg_one_mul] at hlo hhi
    constructor <;> dsimp [jOutT] <;> linarith

theorem gamma_im_positive (t u : ℝ)
    (ht : t ∈ Icc (-1/64 : ℝ) 0 ∨ t ∈ Icc (1 : ℝ) (65/64))
    (hu : |u| ≤ 1/16) : 0 < (BoundaryPeriodicOutside.gamma t u).im := by
  have hh := (time_poly_bounds t ht).1
  have hh' := abs_le.mp hh
  have hh2 : (hump t)^2 ≤ 1/1024 := by
    nlinarith [mul_nonneg (by linarith : 0 ≤ 1/32-hump t) (by linarith : 0 ≤ 1/32+hump t)]
  have hu' := abs_le.mp hu
  have hc : 7/8 ≤ Real.cos (u/2) := by
    have hu2 : u^2 ≤ 1/256 := by
      nlinarith [mul_nonneg (by linarith : 0 ≤ 1/16-u) (by linarith : 0 ≤ 1/16+u)]
    nlinarith [Real.one_sub_sq_div_two_le_cos (x := u/2)]
  have hp : 7/32 ≤ portRadius+3*portRadius*hump t := by
    norm_num [portRadius]; linarith
  have hc' := mul_le_mul_of_nonneg_left hc ((by norm_num : (0:ℝ) ≤ 7/32).trans hp)
  have hterm : 4*u*(hump t)^2 ≤ 1/4096 := by
    calc 4*u*(hump t)^2 ≤ (4*(1/16))*((1/1024 : ℝ)) := by
          apply mul_le_mul (by linarith) hh2 (sq_nonneg _) (by norm_num)
         _ = 1/4096 := by norm_num
  rw [BoundaryPeriodicOutside.gamma_im]
  unfold gammaY
  nlinarith

theorem argAt_window_of_im_pos (z : ℂ) (hz : 0 < z.im) :
    |argAt (Real.pi/2) z - Real.pi/2| < Real.pi/2 := by
  unfold argAt
  rw [add_sub_cancel_left]
  apply Complex.abs_arg_lt_pi_div_two_iff.mpr
  left
  simpa [Circle.coe_exp,Complex.exp_mul_I,Complex.mul_re] using hz

theorem outside_angle_bounds (negative j : Bool) (q : Ambient)
    (hu : |q.2.re| ≤ 1/16) (hv : |q.2.im| ≤ 1/16)
    (hlo : 0 ≤ jSide j * (q.1.re-jTau j))
    (hhi : jSide j * (q.1.re-jTau j) ≤ 1/128) :
    |(jOut negative j q).2.re-Real.pi/2| < Real.pi/2 ∧
      |jTheta negative (jOut negative j q)-Real.pi/2| < Real.pi/2 := by
  have ht := jOut_time_bounds j q hlo hhi
  have hY := gamma_im_positive (jOutT j q) q.2.re ht hu
  have hY' : 0 < (BoundaryPeriodicOutside.gamma (jOutT j q) q.2.re-jShift j).im := by
    cases j <;> simpa [jShift] using hY
  refine ⟨argAt_window_of_im_pos _ hY',?_⟩
  have hs := (time_poly_bounds (jOutT j q) ht).2
  have heps : |epsilon negative| = 1 := by cases negative <;> norm_num [epsilon]
  have hstep : |1-2*smoothstep (jOutT j q)| ≤ 1 := by rw [abs_le]; constructor <;> linarith
  have hmul : |epsilon negative*(1-2*smoothstep (jOutT j q))*q.2.re/2| ≤ 1/32 := by
    rw [abs_div,abs_mul,abs_mul,heps,one_mul,abs_of_pos (by norm_num : (0:ℝ)<2)]
    have h := mul_le_mul hstep hu (abs_nonneg _) (by norm_num : (0:ℝ)≤1)
    norm_num at h
    linarith
  have he : jTheta negative (jOut negative j q)-Real.pi/2 =
      -(epsilon negative*(1-2*smoothstep (jOutT j q))*q.2.re/2)+q.2.im := by
    simp [jTheta,jOut,BoundaryPeriodicFamily.normalAngle]
    ring
  rw [he]
  have hb : |-(epsilon negative*(1-2*smoothstep (jOutT j q))*q.2.re/2)+q.2.im| ≤ 1/32+1/16 :=
    (abs_add_le _ _).trans (add_le_add (by rw [abs_neg]; exact hmul) hv)
  exact hb.trans_lt (by linarith [Real.two_le_pi])

end PCTS
end Poincare4D.ParentCollarLead
