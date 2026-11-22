import A9XBendProfile4
import A9XGeneratorNative3

noncomputable section
set_option autoImplicit false
open Set Topology Metric
open scoped ContDiff
namespace Poincare4D.A9X
open Thm51Rows34.R2
open GlobalSelfPlumbing (normalRadius portRadius)

def leftBendRadius (m t s : ℝ) : ℝ :=
  t*normalRadius + (2-t)*(movingBendPositive m t s - s)

def leftBendAngle (m t s : ℝ) : ℝ :=
  Real.pi/2 + movingBendPositive m t s

def leftBendRaw (m t s : ℝ) : FourSpace :=
  (leftBendRadius m t s • (Circle.exp (leftBendAngle m t s) : ℂ),
   (t*normalRadius) • (Circle.exp (leftBendAngle m t s) : ℂ))

theorem leftBend_stationary (m t s : ℝ) (h : bendWidth t ≤ |s|) :
    leftBendRaw m t s = leftBendRaw 0 t s := by
  simp only [leftBendRaw,leftBendRadius,leftBendAngle,movingBend_stationary _ _ _ h]

theorem leftBend_lower_radius (m u : unitInterval) (s : ℝ) :
    u.val*(7/64) ≤ leftBendRadius m.val u.val s := by
  have hw := bendWidth_bounds u
  have hδ := (abs_le.mp (movingBend_deviation m u s)).1
  have hη : -(u.val/128) ≤ movingBendPositive m.val u.val s - s := by
    linarith [le_max_left s 0,hw.2.1]
  have hu := u.property.1
  have hu' := u.property.2
  have he := mul_le_mul_of_nonneg_left hη (show 0 ≤ 2-u.val by linarith)
  have hfactor := mul_le_mul_of_nonpos_right (show 2-u.val ≤ 2 by linarith)
    (show -(u.val/128) ≤ 0 by linarith)
  unfold leftBendRadius
  norm_num [normalRadius] at *
  linarith

theorem leftBend_upper_radius (m u : unitInterval) {s : ℝ} (hs : |s| ≤ 1/64) :
    leftBendRadius m.val u.val s ≤ portRadius := by
  have hw := bendWidth_bounds u
  have hδ := (abs_le.mp (movingBend_deviation m u s)).2
  have hm : max s 0 - s ≤ 1/64 := by
    by_cases h : 0 ≤ s
    · rw [max_eq_left h,sub_self]; norm_num
    · rw [max_eq_right (le_of_not_ge h)]
      have := (abs_le.mp hs).1
      linarith
  have hu₀ := u.property.1
  have hu₁ := u.property.2
  have hη : movingBendPositive m.val u.val s - s ≤ (3/128 : ℝ) := by
    linarith [hw.2.1]
  have he := mul_le_mul_of_nonneg_left hη (show 0 ≤ 2-u.val by linarith)
  unfold leftBendRadius
  norm_num [normalRadius,portRadius] at *
  linarith

theorem leftBendRaw_closedCross (m u : unitInterval) {s : ℝ} (hs : |s| ≤ 1/64) :
    leftBendRaw m.val u.val s ∈ KinkyPlumbing.closedCrossSet normalRadius portRadius := by
  have h₁ : 0 ≤ leftBendRadius m.val u.val s :=
    (mul_nonneg u.property.1 (by norm_num)).trans (leftBend_lower_radius m u s)
  have h₂ : 0 ≤ u.val*normalRadius := mul_nonneg u.property.1 (by norm_num)
  left
  change ‖leftBendRadius m.val u.val s • (Circle.exp (leftBendAngle m.val u.val s) : ℂ)‖ ≤ portRadius ∧
    ‖(u.val*normalRadius) • (Circle.exp (leftBendAngle m.val u.val s) : ℂ)‖ ≤ normalRadius
  rw [norm_smul,norm_smul,Real.norm_of_nonneg h₁,Real.norm_of_nonneg h₂,Circle.norm_coe,mul_one,mul_one]
  exact ⟨leftBend_upper_radius m u hs,mul_le_of_le_one_left (by norm_num) u.property.2⟩

theorem leftBendRaw_off_axes (m u : unitInterval) (hu : 0 < u.val) (s : ℝ) :
    (leftBendRaw m.val u.val s).1 ≠ 0 ∧ (leftBendRaw m.val u.val s).2 ≠ 0 := by
  have h₁ : 0 < leftBendRadius m.val u.val s :=
    (mul_pos hu (by norm_num)).trans_le (leftBend_lower_radius m u s)
  have h₂ : 0 < u.val*normalRadius := mul_pos hu (by norm_num)
  exact ⟨smul_ne_zero h₁.ne' (Circle.coe_ne_zero _),smul_ne_zero h₂.ne' (Circle.coe_ne_zero _)⟩

theorem leftBendRaw_strict (m u : unitInterval) (hu₀ : 0 < u.val) (hu₁ : u.val < 1)
    {s : ℝ} (hs : |s| ≤ bendWidth u.val) :
    unscaleGenerator (leftBendRaw m.val u.val s) ∈ strictStrip := by
  have hm : max s 0 - s ≤ bendWidth u.val := by
    by_cases h : 0 ≤ s
    · rw [max_eq_left h,sub_self]
      exact (bendWidth_bounds u).1
    · rw [max_eq_right (le_of_not_ge h)]
      linarith [(abs_le.mp hs).1]
  have hδ := (abs_le.mp (movingBend_deviation m u s)).2
  have hη : movingBendPositive m.val u.val s - s ≤ 2*bendWidth u.val := by linarith
  have hf : 0 ≤ 2-u.val := by linarith [u.property.2]
  have he := mul_le_mul_of_nonneg_left hη hf
  have hw := bendWidth_bounds u
  have hx := mul_le_mul_of_nonneg_right (show 2-u.val ≤ 2 by linarith [u.property.1])
    (show 0 ≤ 2*bendWidth u.val by linarith [hw.1])
  have h₁ : leftBendRadius m.val u.val s < normalRadius := by
    calc
      leftBendRadius m.val u.val s ≤ u.val*normalRadius + 4*bendWidth u.val := by
        unfold leftBendRadius
        linarith [he,hx]
      _ ≤ u.val*normalRadius + 4*((1-u.val)/128) := by
        have hh := mul_le_mul_of_nonneg_left hw.2.2 (show (0:ℝ) ≤ 4 by norm_num)
        linarith
      _ < normalRadius := by
        have ht : (0 : ℝ) < 1-u.val := sub_pos.mpr hu₁
        norm_num [normalRadius]
        linarith
  have h₂ : 0 ≤ leftBendRadius m.val u.val s :=
    (mul_nonneg u.property.1 (by norm_num)).trans (leftBend_lower_radius m u s)
  have ha := leftBendRaw_off_axes m u hu₀ s
  apply unscaleGenerator_strict _ _ _ ha.1 ha.2
  · change ‖leftBendRadius m.val u.val s • (Circle.exp _ : ℂ)‖ < normalRadius
    rwa [norm_smul,Real.norm_of_nonneg h₂,Circle.norm_coe,mul_one]
  · change ‖(u.val*normalRadius) • (Circle.exp _ : ℂ)‖ < portRadius
    rw [norm_smul,Real.norm_of_nonneg (mul_nonneg u.property.1 (by norm_num)),Circle.norm_coe,mul_one]
    exact (mul_le_of_le_one_left (by norm_num) u.property.2).trans_lt (by norm_num [normalRadius,portRadius])

theorem leftBendRaw_continuous :
    Continuous (fun q : ℝ × ℝ × ℝ => leftBendRaw q.1 q.2.1 q.2.2) := by
  have hB : Continuous (fun q : ℝ × ℝ × ℝ => bendPositive (bendWidth q.2.1) q.2.2) := by
    have hc : Continuous (fun q : ℝ × ℝ × ℝ => (bendWidth q.2.1,q.2.2)) := by
      unfold bendWidth
      fun_prop
    exact bendPositive_continuous.comp hc
  have hP : Continuous (fun q : ℝ × ℝ × ℝ => movingBendPositive q.1 q.2.1 q.2.2) := by
    unfold movingBendPositive
    exact ((continuous_const.sub continuous_fst).mul
      ((continuous_snd.comp continuous_snd).max continuous_const)).add (continuous_fst.mul hB)
  have ha : Continuous (fun q : ℝ × ℝ × ℝ =>
      (Circle.exp (leftBendAngle q.1 q.2.1 q.2.2) : ℂ)) :=
    continuous_subtype_val.comp (Circle.exp.continuous.comp (continuous_const.add hP))
  exact ((((continuous_fst.comp continuous_snd).mul continuous_const).add
    ((continuous_const.sub (continuous_fst.comp continuous_snd)).mul
      (hP.sub (continuous_snd.comp continuous_snd)))).smul ha).prodMk
      (((continuous_fst.comp continuous_snd).mul continuous_const).smul ha)

theorem leftBendRaw_literal (s : ℝ) (hs : |s| ≤ 1/64) (u : unitInterval) :
    ∃ h : Real.pi/2 + s ∈ Icc (BoundaryPeriodicLocal.leftParameter true) (BoundaryPeriodicLocal.rightParameter true),
      leftBendRaw 0 u.val s = generatorLocalFlowCoords true (generatorTimeAt true (Real.pi/2+s) h) u := by
  have hN := (abs_le.mp hs).1
  have hP := (abs_le.mp hs).2
  have hg : (1/64 : ℝ) < BoundaryPeriodicLocal.gap := by
    norm_num [BoundaryPeriodicLocal.gap,normalRadius,portRadius]
  have h : Real.pi/2 + s ∈ Icc (BoundaryPeriodicLocal.leftParameter true)
      (BoundaryPeriodicLocal.rightParameter true) := by
    change Real.pi/2-BoundaryPeriodicLocal.gap ≤ _ ∧ _ ≤ 3*Real.pi/2+BoundaryPeriodicLocal.gap
    exact ⟨by linarith,by linarith [Real.pi_pos]⟩
  refine ⟨h,?_⟩
  unfold leftBendRaw leftBendAngle leftBendRadius
  rw [movingBend_zero]
  rcases le_total s 0 with hz | hz
  · rw [max_eq_right hz,add_zero,negativeLeft_flow _ (by linarith) h u,
      show Real.pi/2-(Real.pi/2+s) = -s by ring,zero_sub,circleExp_halfPi]
  · rw [max_eq_left hz,sub_self,mul_zero,add_zero,negativeMiddle_flow _ (by linarith)
      (by linarith [Real.two_le_pi]) h u]

end Poincare4D.A9X
