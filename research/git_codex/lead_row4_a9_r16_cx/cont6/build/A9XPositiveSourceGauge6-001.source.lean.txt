import A9XPositiveCenterRead6

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 800000
open Set Topology
namespace Poincare4D.A9X
open GlobalSelfPlumbing (normalRadius)

/-- Source coordinates read directly from the two real radial components
of the positive plumbing model. -/
def positiveSourceGauge (q : ℝ × ℝ) : ℝ × ℝ :=
  (q.1*normalRadius + (2-q.1)*max (-q.2) 0,
   q.1*normalRadius + (2-q.1)*max q.2 0)

def positiveSourceInverse (p : ℝ × ℝ) : ℝ × ℝ :=
  (min p.1 p.2 / normalRadius,(p.2-p.1)/(2-min p.1 p.2/normalRadius))

private theorem normalRadius_pos6 : 0 < normalRadius := by norm_num [normalRadius]

theorem positiveSourceGauge_min (q : ℝ × ℝ) (hq : q.1 < 2) :
    min (positiveSourceGauge q).1 (positiveSourceGauge q).2 = q.1*normalRadius := by
  have h : 0 ≤ 2-q.1 := by linarith
  rcases le_or_gt q.2 0 with he | he
  · simp only [positiveSourceGauge,max_eq_left (neg_nonneg.mpr he),max_eq_right he,mul_zero,add_zero]
    exact min_eq_right (le_add_of_nonneg_right (mul_nonneg h (neg_nonneg.mpr he)))
  · simp only [positiveSourceGauge,max_eq_left he.le,max_eq_right (neg_nonpos.mpr he.le),mul_zero,add_zero]
    exact min_eq_left (le_add_of_nonneg_right (mul_nonneg h he.le))

theorem positiveSourceGauge_difference (q : ℝ × ℝ) :
    (positiveSourceGauge q).2 - (positiveSourceGauge q).1 = (2-q.1)*q.2 := by
  rcases le_or_gt q.2 0 with h | h
  · simp [positiveSourceGauge,max_eq_left (neg_nonneg.mpr h),max_eq_right h]
  · simp [positiveSourceGauge,max_eq_left h.le,max_eq_right (neg_nonpos.mpr h.le)]

theorem positiveSourceInverse_left (q : ℝ × ℝ) (hq : q.1 < 2) :
    positiveSourceInverse (positiveSourceGauge q) = q := by
  have he : min (positiveSourceGauge q).1 (positiveSourceGauge q).2 / normalRadius = q.1 := by
    rw [positiveSourceGauge_min q hq,mul_div_cancel_right₀ _ normalRadius_pos6.ne']
  apply Prod.ext
  · exact he
  · change ((positiveSourceGauge q).2-(positiveSourceGauge q).1) /
      (2 - min (positiveSourceGauge q).1 (positiveSourceGauge q).2 / normalRadius) = q.2
    rw [positiveSourceGauge_difference,he,mul_div_cancel_left₀ _ (by linarith)]

theorem positiveSourceInverse_right (p : ℝ × ℝ) (hp : min p.1 p.2 < 2*normalRadius) :
    positiveSourceGauge (positiveSourceInverse p) = p := by
  let u := min p.1 p.2 / normalRadius
  have hu : u < 2 := (div_lt_iff₀ normalRadius_pos6).mpr hp
  have hpn : 0 < 2-u := by linarith
  have h0 : u*normalRadius = min p.1 p.2 := div_mul_cancel₀ _ normalRadius_pos6.ne'
  change (u*normalRadius+(2-u)*max (-((p.2-p.1)/(2-u))) 0,
    u*normalRadius+(2-u)*max ((p.2-p.1)/(2-u)) 0) = p
  rw [h0,← neg_div]
  rcases le_or_gt p.1 p.2 with h | h
  · rw [min_eq_left h,max_eq_right (div_nonpos_of_nonpos_of_nonneg (by linarith) hpn.le),
      max_eq_left (div_nonneg (sub_nonneg.mpr h) hpn.le)]
    apply Prod.ext <;> dsimp only
    · ring
    · field_simp [hpn.ne']
      <;> ring
  · rw [min_eq_right h.le,max_eq_left (div_nonneg (by linarith) hpn.le),
      max_eq_right (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr h.le) hpn.le)]
    apply Prod.ext <;> dsimp only
    · field_simp [hpn.ne']
      <;> ring
    · ring

def positiveGaugeChart : OpenPartialHomeomorph (ℝ × ℝ) (ℝ × ℝ) where
  toPartialEquiv :=
    { toFun := positiveSourceGauge
      invFun := positiveSourceInverse
      source := {q | q.1 < 2}
      target := {p | min p.1 p.2 < 2*normalRadius}
      map_source' := fun q hq => by
        change q.1 < 2 at hq
        change min (positiveSourceGauge q).1 (positiveSourceGauge q).2 < _
        rw [positiveSourceGauge_min q hq]
        exact mul_lt_mul_of_pos_right hq normalRadius_pos6
      map_target' := fun p hp => (div_lt_iff₀ normalRadius_pos6).mpr hp
      left_inv' := fun q hq => positiveSourceInverse_left q hq
      right_inv' := fun p hp => positiveSourceInverse_right p hp }
  open_source := isOpen_lt continuous_fst continuous_const
  open_target := isOpen_lt (continuous_fst.min continuous_snd) continuous_const
  continuousOn_toFun := by unfold positiveSourceGauge; fun_prop
  continuousOn_invFun := by
    let u := fun p : ℝ × ℝ => min p.1 p.2 / normalRadius
    have hu : Continuous u := (continuous_fst.min continuous_snd).div_const _
    have hd : Continuous (fun p => 2-u p) := continuous_const.sub hu
    have hn (p : ℝ × ℝ) (hp : min p.1 p.2 < 2*normalRadius) : 2-u p ≠ 0 := by
      have h : u p < 2 := (div_lt_iff₀ normalRadius_pos6).mpr hp
      linarith
    exact hu.continuousOn.prodMk
      ((continuous_snd.sub continuous_fst).continuousOn.div hd.continuousOn hn)

end Poincare4D.A9X
