import PCA2SmallChoice

noncomputable section
set_option autoImplicit false
open Set
namespace Poincare4D.ParentCollarLead
namespace PCA2
open ThreeStageSmoothAtlas
open GlobalSelfPlumbing (normalRadius portRadius)
open BoundaryPeriodicLocal (gap epsilon phaseConstant)

theorem smoothWeight_bounds (d σ : ℝ) : 0 ≤ smoothWeight d σ ∧ smoothWeight d σ ≤ 1 := by
  have h := sq_lip_abs (σ-gap/2) (σ+gap/2) d
  have he : (σ-gap/2)-(σ+gap/2) = -gap := by ring
  rw [he, abs_neg, abs_of_pos BoundaryPeriodicLocal.gap_pos] at h
  obtain ⟨hl, hu⟩ := abs_le.mp h
  unfold smoothWeight
  norm_num [gap, normalRadius, portRadius] at *
  constructor <;> linarith

theorem centered_arg_window (z : ℂ) (hz : 0 < z.im) :
    |argAt (Real.pi/2) z - Real.pi/2| < Real.pi/2 := by
  have he : (Circle.exp (-(Real.pi/2)) : ℂ) = -Complex.I := by
    rw [Circle.exp_neg, Circle.coe_inv]
    have hp : (Circle.exp (Real.pi/2) : ℂ) = Complex.I := by
      rw [Circle.coe_exp]
      simpa only [Complex.ofReal_div, Complex.ofReal_ofNat] using Complex.exp_pi_div_two_mul_I
    rw [hp]
    simp
  unfold argAt
  rw [add_sub_cancel_left, he]
  apply Complex.abs_arg_lt_pi_div_two_iff.mpr
  left
  simpa [Complex.mul_re] using hz

theorem outside_cone_time (j : Bool) (q : ℂ × ℂ)
    (hlo : 0 ≤ jSide j * (q.1.re-jTau j)) (hhi : jSide j * (q.1.re-jTau j) ≤ 1/128) :
    (-1/64 ≤ jOutT j q ∧ jOutT j q ≤ 65/64) ∧
    (-1/32 ≤ BoundaryPeriodicOutside.hump (jOutT j q) ∧ BoundaryPeriodicOutside.hump (jOutT j q) ≤ 0) := by
  have hs := mul_nonneg hlo (sub_nonneg.mpr hhi)
  cases j <;> norm_num [jSide, jTau, jOutT, BoundaryPeriodicOutside.hump] at *
  all_goals
    refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩ <;> nlinarith

theorem smoothstep_small_range {t : ℝ} (hlo : -1/64 ≤ t) (hhi : t ≤ 65/64) :
    0 ≤ BoundaryPeriodicOutside.smoothstep t ∧ BoundaryPeriodicOutside.smoothstep t ≤ 1 := by
  have h1 := mul_nonneg (sq_nonneg t) (show 0 ≤ 3-2*t by linarith)
  have h2 := mul_nonneg (sq_nonneg (1-t)) (show 0 ≤ 1+2*t by linarith)
  unfold BoundaryPeriodicOutside.smoothstep
  constructor <;> nlinarith

theorem gammaY_pos_near {t u : ℝ}
    (hh0 : -1/32 ≤ BoundaryPeriodicOutside.hump t) (hh1 : BoundaryPeriodicOutside.hump t ≤ 0)
    (hu : |u| ≤ 1/16) : 0 < BoundaryPeriodicOutside.gammaY t u := by
  have hu' := abs_le.mp hu
  have hsq := mul_nonneg (show 0 ≤ u+1/16 by linarith) (show 0 ≤ 1/16-u by linarith)
  have hcos : 1/2 ≤ Real.cos (u/2) := by
    have hc := Real.one_sub_sq_div_two_le_cos (x := u/2)
    nlinarith
  let h := BoundaryPeriodicOutside.hump t
  have hh : h^2 ≤ 1/32 := by
    have hs := mul_nonneg (show 0 ≤ h+1/32 from by dsimp [h]; linarith)
      (show 0 ≤ -h from neg_nonneg.mpr hh1)
    nlinarith
  have he : 4*u*h^2 ≤ 1/128 :=
    (mul_le_mul_of_nonneg_right (show 4*u ≤ 1/4 by linarith) (sq_nonneg h)).trans
      (by nlinarith)
  have ha : 29/128 ≤ portRadius+3*portRadius*h := by norm_num [portRadius]; dsimp [h]; linarith
  have hm := mul_nonneg (show 0 ≤ portRadius+3*portRadius*h from (by norm_num : (0:ℝ) ≤ 29/128).trans ha) (sub_nonneg.mpr hcos)
  unfold BoundaryPeriodicOutside.gammaY
  change 0 < (portRadius+3*portRadius*h)*Real.cos (u/2)-4*u*h^2
  nlinarith only [hm, ha, he]

theorem normalAngle_window (negative : Bool) {t u v : ℝ}
    (htlo : -1/64 ≤ t) (hthi : t ≤ 65/64) (hu : |u| ≤ 1/16) (hv : |v| ≤ 1/16) :
    |BoundaryPeriodicFamily.normalAngle negative t u v - Real.pi/2| < Real.pi/2 := by
  obtain ⟨hs0, hs1⟩ := smoothstep_small_range htlo hthi
  have hw : |1-2*BoundaryPeriodicOutside.smoothstep t| ≤ 1 := by rw [abs_le]; constructor <;> linarith
  have heps : |epsilon negative| = 1 := by cases negative <;> norm_num [epsilon]
  have hp : |epsilon negative*(1-2*BoundaryPeriodicOutside.smoothstep t)*u/2| ≤ 1/32 := by
    rw [abs_div, abs_mul, abs_mul, heps, one_mul]
    norm_num
    nlinarith [mul_le_mul_of_nonneg_right hw (abs_nonneg u)]
  have htri := abs_add_le (-(epsilon negative*(1-2*BoundaryPeriodicOutside.smoothstep t)*u/2)) v
  have he : BoundaryPeriodicFamily.normalAngle negative t u v - Real.pi/2 =
      -(epsilon negative*(1-2*BoundaryPeriodicOutside.smoothstep t)*u/2)+v := by
    unfold BoundaryPeriodicFamily.normalAngle
    ring
  rw [he]
  rw [abs_neg] at htri
  exact htri.trans_lt (by linarith [Real.two_le_pi])

theorem outside_angles (negative j : Bool) (q : ℂ × ℂ)
    (hlo : 0 ≤ jSide j * (q.1.re-jTau j)) (hhi : jSide j * (q.1.re-jTau j) ≤ 1/128)
    (hu : |q.2.re| ≤ 1/16) (hv : |q.2.im| ≤ 1/16) :
    |(jOut negative j q).2.re - Real.pi/2| < Real.pi/2 ∧
      |jTheta negative (jOut negative j q)-Real.pi/2| < Real.pi/2 := by
  obtain ⟨⟨htlo,hthi⟩,⟨hh0,hh1⟩⟩ := outside_cone_time j q hlo hhi
  have hg : 0 < (BoundaryPeriodicOutside.gamma (jOutT j q) q.2.re-jShift j).im := by
    have hy := gammaY_pos_near hh0 hh1 hu
    cases j <;> simpa [jShift, BoundaryPeriodicOutside.gamma_im] using hy
  refine ⟨centered_arg_window _ hg, ?_⟩
  have hn := normalAngle_window negative htlo hthi hu hv
  have he : jTheta negative (jOut negative j q) = BoundaryPeriodicFamily.normalAngle negative (jOutT j q) q.2.re q.2.im := by
    simp [jTheta, jOut]
    ring
  rw [he]
  exact hn

def phaseRef (negative j : Bool) : ℝ := if j then (if negative then 3*Real.pi/2 else Real.pi/2) else Real.pi/2

def phaseModel (negative j : Bool) (β v w : ℝ) : ℂ :=
  if j then ⟨-β+epsilon negative*phaseConstant negative+epsilon negative*(1-w)*v+
    (if negative then 2*Real.pi else 0), v⟩ else ⟨β+epsilon negative*w*v,v⟩

theorem phaseModel_window (negative j : Bool) (β v w : ℝ)
    (hβ : |β-phaseRef negative j| < 1/16) (hv : |v| ≤ 1/16) (hw0 : 0 ≤ w) (hw1 : w ≤ 1) :
    |(phaseModel negative j β v w).re-Real.pi/2| < Real.pi/2 ∧
    |(phaseModel negative j β v w).im-epsilon negative*(phaseModel negative j β v w).re+
      phaseConstant negative-Real.pi/2| < Real.pi/2 := by
  have hprod (a : ℝ) (ha0 : 0 ≤ a) (ha1 : a ≤ 1) : |a*v| ≤ 1/16 := by
    rw [abs_mul, abs_of_nonneg ha0]
    exact (mul_le_mul_of_nonneg_right ha1 (abs_nonneg v)).trans (by simpa using hv)
  obtain ⟨hvl,hvu⟩ := abs_le.mp (hprod w hw0 hw1)
  obtain ⟨hwl,hwu⟩ := abs_le.mp (hprod (1-w) (by linarith) (by linarith))
  rw [abs_lt] at hβ
  cases negative <;> cases j <;> simp only [phaseModel, phaseRef, epsilon, phaseConstant,
    Bool.false_eq_true, ↓reduceIte, one_mul, neg_one_mul, zero_mul, add_zero, mul_zero] at hβ ⊢
  all_goals
    constructor <;> rw [abs_lt] <;> constructor <;> nlinarith [Real.two_le_pi]

/-- Regularizing the graph perturbs the base phase by at most half the regularized depth. -/
theorem base_phase_depth_lip (negative : Bool) (d u v : ℝ) (hd : 0 ≤ d) :
    |(collarBase negative d (u,v)).2-(collarBase negative 0 (u,v)).2| ≤ d/2 := by
  cases negative with
  | false => simpa [collarBase] using (div_nonneg hd (by norm_num : (0:ℝ) ≤ 2))
  | true =>
    have h := graph_lip hd (by norm_num : (0:ℝ) ≤ 0) (u+v/2)
    rw [sub_zero, abs_of_nonneg hd] at h
    change |(smoothGraph d (u+v/2)+u+3*v/2)/2-(smoothGraph 0 (u+v/2)+u+3*v/2)/2| ≤ d/2
    have he : (smoothGraph d (u+v/2)+u+3*v/2)/2-(smoothGraph 0 (u+v/2)+u+3*v/2)/2 =
      (smoothGraph d (u+v/2)-smoothGraph 0 (u+v/2))/2 := by ring
    rw [he, abs_div, abs_of_pos (by norm_num : (0:ℝ) < 2)]
    linarith only [h]

end PCA2
end Poincare4D.ParentCollarLead
