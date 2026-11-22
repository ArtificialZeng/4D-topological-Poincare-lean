import A9XGeneratorArms3
import A9XCornerRank3

noncomputable section
set_option autoImplicit false
open Set Topology Metric
namespace Poincare4D.A9X
open GlobalSelfPlumbing (normalRadius portRadius)
open BoundaryPeriodicLocal (leftParameter rightParameter gap)
open Thm51Rows34.R2

def negativeAngleBand : Set ℝ := Ioo (Real.pi/2 - 1/64) (Real.pi/2 + 1/64)

def negativeTimeBand : Set unitInterval := {u | (1/3 : ℝ) < u.val ∧ u.val < 2/3}

theorem negativeAngle_mem_local {l : ℝ} (hl : l ∈ negativeAngleBand) :
    l ∈ Icc (leftParameter true) (rightParameter true) := by
  have hgl : (1/64 : ℝ) < gap := by norm_num [gap,normalRadius,portRadius]
  have hπ := Real.pi_pos
  change Real.pi/2-gap ≤ l ∧ l ≤ 3*Real.pi/2+gap
  exact ⟨by linarith [hl.1],by linarith [hl.2]⟩

theorem negativeAngle_below_pi {l : ℝ} (hl : l ∈ negativeAngleBand) : l ≤ Real.pi := by
  linarith [hl.2,Real.two_le_pi]

theorem circleExp_re (θ : ℝ) : (Circle.exp θ : ℂ).re = Real.cos θ := by
  rw [Circle.coe_exp,Complex.exp_mul_I,← Complex.ofReal_cos,← Complex.ofReal_sin]
  simp
  exact (congrArg Complex.re (Complex.ofReal_cos θ)).symm

theorem circleExp_halfPi : (Circle.exp (Real.pi/2) : ℂ) = Complex.I := by
  rw [Circle.coe_exp,show ((Real.pi / 2 : ℝ) : ℂ) = (Real.pi : ℂ) / 2 by push_cast; ring,
    Complex.exp_pi_div_two_mul_I]

private theorem scalar_pos_bound (x : ℝ) (u : unitInterval)
    (hx : 0 ≤ x ∧ x < 1/64) (hu : u ∈ negativeTimeBand) :
    0 < u.val * normalRadius + (2-u.val)*x ∧ u.val * normalRadius + (2-u.val)*x < normalRadius := by
  have hux : 0 ≤ u.val*x := mul_nonneg u.property.1 hx.1
  have hnx : 0 ≤ (2-u.val)*x := mul_nonneg (by linarith [u.property.2]) hx.1
  have hul := hu.1
  have huu := hu.2
  norm_num [normalRadius] at *
  constructor <;> linarith [hx.2]

theorem negativeFlow_window (l : ℝ) (hl : l ∈ negativeAngleBand)
    (u : unitInterval) (hu : u ∈ negativeTimeBand) :
    let v := generatorLocalFlowCoords true (generatorTimeAt true l (negativeAngle_mem_local hl)) u
    ‖v.1‖ < normalRadius ∧ ‖v.2‖ < portRadius ∧ v.1 ≠ 0 ∧ v.2 ≠ 0 ∧
      v.1.re ≤ 0 ∧ v.2.re ≤ 0 ∧ 0 ≤ v.1.im - v.2.im := by
  have hN : (0 : ℝ) < normalRadius := by norm_num [normalRadius]
  have hb : u.val * normalRadius < normalRadius :=
    (mul_lt_mul_of_pos_right (hu.2.trans (by norm_num)) hN).trans_eq (one_mul _)
  have hR : normalRadius < portRadius := by norm_num [normalRadius,portRadius]
  have hpos : 0 < u.val * normalRadius := mul_pos ((by norm_num : (0:ℝ) < 1/3).trans hu.1) hN
  have hmem := negativeAngle_mem_local hl
  dsimp only
  rcases le_total l (Real.pi/2) with hh | hh
  · rw [negativeLeft_flow l hh hmem u,circleExp_halfPi]
    have hn := scalar_pos_bound (Real.pi/2-l) u
      ⟨sub_nonneg.mpr hh,by linarith [hl.1]⟩ hu
    refine ⟨?_,?_,smul_ne_zero hn.1.ne' Complex.I_ne_zero,
      smul_ne_zero hpos.ne' Complex.I_ne_zero,?_,?_,?_⟩
    · rw [norm_smul,Real.norm_of_nonneg hn.1.le,Complex.norm_I,mul_one]
      exact hn.2
    · rw [norm_smul,Real.norm_of_nonneg hpos.le,Complex.norm_I,mul_one]
      exact hb.trans hR
    · simp
    · simp
    · simp only [Complex.smul_im,Complex.I_im,mul_one,smul_eq_mul]
      have := mul_nonneg (show 0 ≤ 2-u.val by linarith [u.property.2]) (sub_nonneg.mpr hh)
      linarith
  · have hπ := negativeAngle_below_pi hl
    have hπ' : l ≤ 3 * Real.pi/2 := by linarith [Real.pi_pos]
    rw [negativeMiddle_flow l hh hπ' hmem u]
    have hn : (Circle.exp l : ℂ) ≠ 0 := Circle.coe_ne_zero _
    have hr : ‖(u.val * normalRadius) • (Circle.exp l : ℂ)‖ < normalRadius := by
      rwa [norm_smul,Real.norm_of_nonneg hpos.le,Circle.norm_coe,mul_one]
    have he : ((u.val * normalRadius) • (Circle.exp l : ℂ)).re ≤ 0 := by
      rw [Complex.smul_re,circleExp_re,smul_eq_mul]
      exact mul_nonpos_of_nonneg_of_nonpos hpos.le
        (Real.cos_nonpos_of_pi_div_two_le_of_le hh (by linarith [Real.pi_pos]))
    exact ⟨hr,hr.trans hR,smul_ne_zero hpos.ne' hn,smul_ne_zero hpos.ne' hn,he,he,by simp⟩

theorem negativeFlow_center (u : unitInterval) :
    generatorLocalFlowCoords true
      (generatorTimeAt true (Real.pi/2) (negativeAngle_mem_local
        (show Real.pi/2 ∈ negativeAngleBand from ⟨by linarith,by linarith⟩))) u =
      ((u.val * normalRadius) • Complex.I,(u.val * normalRadius) • Complex.I) := by
  rw [negativeMiddle_flow _ le_rfl (by linarith [Real.pi_pos]),circleExp_halfPi]

end Poincare4D.A9X
