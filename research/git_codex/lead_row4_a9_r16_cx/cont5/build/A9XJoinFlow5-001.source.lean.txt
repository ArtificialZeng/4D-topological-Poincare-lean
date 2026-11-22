import A9XOrdinaryParameters5
import A9XStagePort5

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 700000
open Set Metric Topology
namespace Poincare4D.A9X
open Thm51Rows34.R2 (FourSpace)
open GlobalSelfPlumbing (normalRadius portRadius)
open BoundaryPeriodicLocal (gap leftParameter rightParameter longitudinal)

def joinArmHeight (b : Bool) (t s : ℝ) : ℝ :=
  t*normalRadius+(2-t)*joinLocalEta b s

theorem joinArmHeight_eq (b : Bool) (t s : ℝ) :
    joinArmHeight b t s = portRadius+(2-t)*(2*joinGeneratorWidth b)*s := by
  unfold joinArmHeight joinLocalEta
  norm_num [normalRadius,portRadius,gap]
  ring

theorem joinLocalFlow_coords {b : Bool} (j : Bool) (s : OrdinaryJoinParameter b) (hs : s.val ≤ 0)
    (u : unitInterval) :
    let k := joinArmHeight b u.val s.val
    let n := u.val*normalRadius
    generatorLocalFlowCoords b (joinLocalTime j s hs) u =
      if j then
        if b then (n • (-Complex.I),k • (-Complex.I)) else (n • Complex.I,k • Complex.I)
      else (k • Complex.I,n • Complex.I) := by
  let e := joinLocalEta b s.val
  let t := joinLocalTime j s hs
  have he := joinLocalEta_mem s hs
  have hl := joinLocalLongitudinal j s hs
  change longitudinal b t = (if b then if j then 3*Real.pi/2+e else Real.pi/2-e
    else if j then e else -e) at hl
  cases b <;> cases j
  · have h : -e ∈ Icc (leftParameter false) (rightParameter false) := by
      change -gap ≤ -e ∧ -e ≤ gap
      exact ⟨by linarith [he.2],by linarith [he.1,BoundaryPeriodicLocal.gap_pos]⟩
    have ht : generatorTimeAt false (-e) h = t := by
      apply BoundaryPeriodicCore.injective_longitudinal false
      rw [generatorTimeAt_read,hl]
      rfl
    change generatorLocalFlowCoords false t u = _
    rw [← ht,positiveFirstArm_flow _ (neg_nonpos.mpr he.1) h,circleExp_halfPi,neg_neg]
    rfl
  · have h : e ∈ Icc (leftParameter false) (rightParameter false) := by
      change -gap ≤ e ∧ e ≤ gap
      exact ⟨by linarith [he.1,BoundaryPeriodicLocal.gap_pos],he.2⟩
    have ht : generatorTimeAt false e h = t := by
      apply BoundaryPeriodicCore.injective_longitudinal false
      rw [generatorTimeAt_read,hl]
      rfl
    change generatorLocalFlowCoords false t u = _
    rw [← ht,positiveSecondArm_flow _ he.1 h,circleExp_halfPi]
    rfl
  · have h : Real.pi/2-e ∈ Icc (leftParameter true) (rightParameter true) := by
      change Real.pi/2-gap ≤ Real.pi/2-e ∧ Real.pi/2-e ≤ 3*Real.pi/2+gap
      exact ⟨by linarith [he.2],by linarith [he.1,BoundaryPeriodicLocal.gap_pos,Real.pi_pos]⟩
    have ht : generatorTimeAt true (Real.pi/2-e) h = t := by
      apply BoundaryPeriodicCore.injective_longitudinal true
      rw [generatorTimeAt_read,hl]
      rfl
    change generatorLocalFlowCoords true t u = _
    rw [← ht,negativeLeft_flow _ (by linarith [he.1]) h,circleExp_halfPi,
      show Real.pi/2-(Real.pi/2-e) = e by ring]
    rfl
  · have h : 3*Real.pi/2+e ∈ Icc (leftParameter true) (rightParameter true) := by
      change Real.pi/2-gap ≤ 3*Real.pi/2+e ∧ 3*Real.pi/2+e ≤ 3*Real.pi/2+gap
      exact ⟨by linarith [he.1,BoundaryPeriodicLocal.gap_pos,Real.pi_pos],by linarith [he.2]⟩
    have ht : generatorTimeAt true (3*Real.pi/2+e) h = t := by
      apply BoundaryPeriodicCore.injective_longitudinal true
      rw [generatorTimeAt_read,hl]
      rfl
    change generatorLocalFlowCoords true t u = _
    rw [← ht,negativeRight_flow _ (by linarith [he.1]) h,joinExp_threeHalfPi,
      show 3*Real.pi/2+e-3*Real.pi/2 = e by ring]
    rfl

theorem outsideGamma_core_norm (v : unitInterval) :
    ‖BoundaryPeriodicOutside.gamma v.val 0‖ ≤ 3/2 := by
  let z := BoundaryPeriodicOutside.gamma v.val 0
  have hR : |z.re| ≤ 1 := by
    have h := BoundaryPeriodicOutside.smoothstep_mem v.property
    change |(BoundaryPeriodicOutside.gamma v.val 0).re| ≤ 1
    rw [BoundaryPeriodicOutside.gamma_core_re]
    exact abs_le.mpr ⟨by linarith [h.2],by linarith [h.1]⟩
  have hI : |z.im| ≤ 7/16 := by
    have h₀ := mul_nonneg v.property.1 (sub_nonneg.mpr v.property.2)
    have h₁ : v.val*(1-v.val) ≤ 1/4 := by nlinarith [sq_nonneg (v.val-1/2)]
    change |(BoundaryPeriodicOutside.gamma v.val 0).im| ≤ 7/16
    rw [BoundaryPeriodicOutside.gamma_core_im]
    norm_num [portRadius] at *
    exact abs_le.mpr ⟨by nlinarith,by nlinarith⟩
  change ‖z‖ ≤ _
  have he : ((z.re : ℝ) : ℂ) + ((z.im : ℝ) : ℂ)*Complex.I = z := Complex.re_add_im z
  have h := norm_add_le ((z.re : ℝ) : ℂ) (((z.im : ℝ) : ℂ)*Complex.I)
  rw [he,norm_mul,Complex.norm_I,mul_one,Complex.norm_real,Complex.norm_real,Real.norm_eq_abs,
    Real.norm_eq_abs] at h
  linarith

end Poincare4D.A9X
