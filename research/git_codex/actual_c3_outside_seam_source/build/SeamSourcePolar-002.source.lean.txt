import SeamSourceTarget
noncomputable section
set_option autoImplicit false
namespace Poincare4D.ActualC3OutsideSeamSource
open Set Metric Topology Function
open FiniteKinkPorts (outerRadius)
open GlobalSelfPlumbing (normalRadius)
open ThreeStageSmoothAtlas (eArg)

lemma R_pos (m : ℕ) : 0 < outerRadius m := FiniteKinkPorts.outerRadius_pos m
lemma R_ge (m : ℕ) : (4:ℝ) ≤ outerRadius m := by
  unfold outerRadius
  have := Nat.cast_nonneg (α := ℝ) m
  linarith

lemma radius_continuous (m : ℕ) : Continuous (radius m) := by
  apply Continuous.if_le (continuous_const.sub continuous_id)
    ((continuous_const.sub (continuous_id.div_const normalRadius)).mul continuous_const)
    continuous_const continuous_id
  intro d hd
  change (0:ℝ) = d at hd
  subst d
  simp

lemma depth_continuous (m : ℕ) : Continuous (depth m) := by
  apply Continuous.if_le (continuous_const.sub continuous_id)
    (continuous_const.mul (continuous_const.sub (continuous_id.div_const (outerRadius m))))
    continuous_id continuous_const
  intro r hr
  change r = outerRadius m at hr
  change outerRadius m-r = normalRadius*(1-r/outerRadius m)
  rw [hr, sub_self, div_self (R_pos m).ne', sub_self, mul_zero]

lemma depth_radius (m : ℕ) (d : ℝ) : depth m (radius m d) = d := by
  by_cases hd : 0 ≤ d
  · rw [radius, ite_eq_left hd, depth, ite_eq_left (by linarith)]
    ring
  · have hn : d < 0 := lt_of_not_ge hd
    have hR := R_pos m
    have hgt : outerRadius m < (1-d/normalRadius)*outerRadius m := by
      norm_num [normalRadius] at *
      nlinarith
    rw [radius, ite_eq_right hd, depth, ite_eq_right (not_le.mpr hgt)]
    field_simp [normalRadius]
    ring

lemma radius_depth (m : ℕ) (r : ℝ) : radius m (depth m r) = r := by
  by_cases hr : r ≤ outerRadius m
  · rw [depth, ite_eq_left hr, radius, ite_eq_left (by linarith)]
    ring
  · have hR := R_pos m
    have hneg : normalRadius*(1-r/outerRadius m) < 0 := by
      apply mul_neg_of_pos_of_neg (by norm_num [normalRadius])
      have : 1 < r/outerRadius m := (lt_div_iff₀ hR).mpr (by simpa using lt_of_not_ge hr)
      linarith
    rw [depth, ite_eq_right hr, radius, ite_eq_right (not_le.mpr hneg)]
    field_simp [normalRadius]
    ring

lemma radius_bounds (m : ℕ) {d : ℝ} (hd : d ∈ Ioo (-1/64:ℝ) (1/64)) :
    outerRadius m-1/64 < radius m d ∧ radius m d < (9/8)*outerRadius m := by
  have hR := R_pos m
  have hR4 := R_ge m
  by_cases h : 0 ≤ d
  · rw [radius,ite_eq_left h]
    constructor <;> linarith [hd.1,hd.2]
  · rw [radius,ite_eq_right h]
    norm_num [normalRadius]
    constructor <;> nlinarith [hd.1,hd.2,lt_of_not_ge h]

lemma radius_pos (m : ℕ) {d : ℝ} (hd : d ∈ Ioo (-1/64:ℝ) (1/64)) : 0 < radius m d := by
  have := (radius_bounds m hd).1
  linarith [R_ge m]

lemma depth_bounds (m : ℕ) {r : ℝ}
    (hr : outerRadius m-1/64 < r ∧ r < (9/8)*outerRadius m) :
    depth m r ∈ Ioo (-1/64:ℝ) (1/64) := by
  have hR := R_pos m
  by_cases h : r ≤ outerRadius m
  · rw [depth,ite_eq_left h]
    constructor <;> linarith [hr.1,hr.2]
  · rw [depth,ite_eq_right h]
    have hdiv0 : 1 < r/outerRadius m := (lt_div_iff₀ hR).mpr (by simpa using lt_of_not_ge h)
    have hdiv1 : r/outerRadius m < 9/8 := (div_lt_iff₀ hR).mpr hr.2
    norm_num [normalRadius]
    constructor <;> linarith

lemma sourceMap_continuous (m : ℕ) : Continuous (sourceMap m) :=
  ((radius_continuous m).comp continuous_fst).smul
    (ThreeStageSmoothAtlas.contDiff_eArg.continuous.comp continuous_snd)

lemma sourceMap_norm (m : ℕ) {x : ℝ × ℝ} (hx : x ∈ sourceBox) :
    ‖sourceMap m x‖ = radius m x.1 := by
  rw [sourceMap, norm_smul, ThreeStageSmoothAtlas.norm_eArg, mul_one,
    Real.norm_of_nonneg (radius_pos m hx.1).le]

lemma sourceMap_arg (m : ℕ) {x : ℝ × ℝ} (hx : x ∈ sourceBox) :
    Complex.arg (sourceMap m x) = 2*Real.pi*x.2-2*Real.pi := by
  rw [sourceMap, Complex.real_smul, Complex.arg_real_mul _ (radius_pos m hx.1),
    ThreeStageSmoothAtlas.arg_eArg hx.2]

lemma sourceMap_im_neg (m : ℕ) {x : ℝ × ℝ} (hx : x ∈ sourceBox) : (sourceMap m x).im < 0 := by
  apply Complex.arg_neg_iff.mp
  rw [sourceMap_arg m hx]
  have := Real.pi_pos
  nlinarith [hx.2.2]

def angle (z : ℂ) : ℝ := 1+Complex.arg z/(2*Real.pi)

lemma angle_bounds {z : ℂ} (hz : z.im < 0) : angle z ∈ Ioo (1/2:ℝ) 1 := by
  have hp := Real.pi_pos
  have hlo := Complex.neg_pi_lt_arg z
  have hhi := Complex.arg_neg_iff.mpr hz
  have h0 : -(1/2:ℝ) < Complex.arg z/(2*Real.pi) :=
    (lt_div_iff₀ (by positivity)).mpr (by nlinarith)
  have h1 : Complex.arg z/(2*Real.pi) < 0 := div_neg_of_neg_of_pos hhi (by positivity)
  constructor <;> dsimp [angle] <;> linarith

lemma angle_sourceMap (m : ℕ) {x : ℝ × ℝ} (hx : x ∈ sourceBox) : angle (sourceMap m x) = x.2 := by
  rw [angle,sourceMap_arg m hx]
  field_simp
  ring

lemma polar_inverse {z : ℂ} (hz : z.im < 0) : ‖z‖ • eArg (angle z) = z := by
  have hsl : z ∈ Complex.slitPlane := Or.inr (ne_of_lt hz)
  have h := congrArg Prod.fst (ThreeStageSmoothAtlas.childCoord_childInv 0 0
    (δ := 1) (by norm_num) (y := (z,0)) hsl)
  simpa [ThreeStageSmoothAtlas.childCoord,ThreeStageSmoothAtlas.childInv,angle, ← Complex.ofReal_mul, ← Complex.ofReal_div] using h

lemma angle_continuousOn : ContinuousOn angle {z : ℂ | z.im < 0} := by
  intro z hz
  exact (continuousAt_const.add ((Complex.continuousAt_arg (Or.inr (ne_of_lt hz))).div_const _)).continuousWithinAt

end Poincare4D.ActualC3OutsideSeamSource
