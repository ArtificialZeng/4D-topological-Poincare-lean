import H2JStatements
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.Calculus.ContDiff.Deriv

noncomputable section
set_option autoImplicit false
open Set MeasureTheory Filter
open scoped ContDiff Topology Interval

namespace Poincare4D.H2K

private theorem transition_reflect (x : ℝ) :
    Real.smoothTransition (1-x) + Real.smoothTransition x = 1 := by
  have hp := (Real.smoothTransition.pos_denom x).ne'
  rw [Real.smoothTransition,Real.smoothTransition,show 1-(1-x)=x by ring,add_comm
    (expNegInvGlue (1-x)) (expNegInvGlue x),← add_div]
  rw [add_comm (expNegInvGlue (1-x)) (expNegInvGlue x),div_self hp]

def transitionPrimitive (x : ℝ) : ℝ :=
  ∫ t in 0..x, Real.smoothTransition t

theorem transitionPrimitive_hasDeriv (x : ℝ) :
    HasDerivAt transitionPrimitive (Real.smoothTransition x) x := by
  have hc := Real.smoothTransition.continuous
  apply intervalIntegral.integral_hasDerivAt_right (hc.intervalIntegrable 0 x)
  · exact hc.stronglyMeasurable.stronglyMeasurableAtFilter
  · exact hc.continuousAt

theorem transitionPrimitive_smooth : ContDiff ℝ ∞ transitionPrimitive := by
  rw [contDiff_infty_iff_deriv]
  refine ⟨fun x => (transitionPrimitive_hasDeriv x).differentiableAt,?_⟩
  have he : deriv transitionPrimitive = Real.smoothTransition :=
    funext fun x => (transitionPrimitive_hasDeriv x).deriv
  rw [he]
  exact Real.smoothTransition.contDiff

theorem transitionPrimitive_nonpos {x : ℝ} (hx : x ≤ 0) :
    transitionPrimitive x = 0 := by
  unfold transitionPrimitive
  rw [intervalIntegral.integral_congr
    (g := fun _ => (0:ℝ)) (fun t ht => Real.smoothTransition.zero_of_nonpos
      (by rw [uIcc_comm,uIcc_of_le hx] at ht; exact ht.2))]
  simp

theorem transitionPrimitive_one : transitionPrimitive 1 = 1/2 := by
  have hc := Real.smoothTransition.continuous
  have hc' : Continuous (fun t : ℝ => Real.smoothTransition (1-t)) := hc.comp (continuous_const.sub continuous_id)
  have he := intervalIntegral.integral_comp_sub_left (a := (0:ℝ)) (b := 1) Real.smoothTransition 1
  rw [sub_self,sub_zero] at he
  have hs := intervalIntegral.integral_add (μ := volume) (hc'.intervalIntegrable 0 1) (hc.intervalIntegrable 0 1)
  rw [he] at hs
  have h : (fun x : ℝ => Real.smoothTransition (1-x) + Real.smoothTransition x) = fun _ => (1:ℝ) :=
    funext transition_reflect
  rw [h,intervalIntegral.integral_const,smul_eq_mul,mul_one] at hs
  change (1:ℝ)-0 = transitionPrimitive 1 + transitionPrimitive 1 at hs
  linarith

theorem transitionPrimitive_ge_one {x : ℝ} (hx : 1 ≤ x) :
    transitionPrimitive x = x-1/2 := by
  have hc := Real.smoothTransition.continuous
  have he := intervalIntegral.integral_add_adjacent_intervals (μ := volume) (hc.intervalIntegrable 0 1) (hc.intervalIntegrable 1 x)
  change transitionPrimitive 1 + (∫ t in 1..x, Real.smoothTransition t) = transitionPrimitive x at he
  rw [transitionPrimitive_one,intervalIntegral.integral_congr
    (g := fun _ => (1:ℝ)) (fun t ht => Real.smoothTransition.one_of_one_le
      (by rw [uIcc_of_le hx] at ht; exact ht.1)),intervalIntegral.integral_const] at he
  change (1:ℝ)/2+(x-1)*1 = transitionPrimitive x at he
  linarith

/-- Smooth positive part with the exact two affine tails. -/
def softPositive (e x : ℝ) : ℝ :=
  (2*e) * transitionPrimitive ((x+e)/(2*e))

theorem softPositive_smooth (e : ℝ) : ContDiff ℝ ∞ (softPositive e) := by
  unfold softPositive
  exact contDiff_const.mul (transitionPrimitive_smooth.comp ((contDiff_id.add contDiff_const).div_const _))

theorem softPositive_hasDeriv {e : ℝ} (he : 0 < e) (x : ℝ) :
    HasDerivAt (softPositive e) (Real.smoothTransition ((x+e)/(2*e))) x := by
  have harg : HasDerivAt (fun y : ℝ => (y+e)/(2*e)) (1/(2*e)) x :=
    ((hasDerivAt_id x).add_const e).div_const _
  have hd := ((transitionPrimitive_hasDeriv ((x+e)/(2*e))).comp x harg).const_mul (2*e)
  convert hd using 1
  · rfl
  · field_simp [he.ne']

@[simp] theorem softPositive_eq_zero {e x : ℝ} (he : 0 < e) (hx : x ≤ -e) :
    softPositive e x = 0 := by
  rw [softPositive,transitionPrimitive_nonpos (div_nonpos_of_nonpos_of_nonneg (by linarith) (by positivity)),mul_zero]

@[simp] theorem softPositive_eq_self {e x : ℝ} (he : 0 < e) (hx : e ≤ x) :
    softPositive e x = x := by
  rw [softPositive,transitionPrimitive_ge_one ((le_div_iff₀ (by positivity)).2 (by linarith))]
  field_simp
  ring

end Poincare4D.H2K
