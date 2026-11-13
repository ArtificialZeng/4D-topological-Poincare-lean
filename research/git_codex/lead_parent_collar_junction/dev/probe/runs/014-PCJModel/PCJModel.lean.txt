import PCJDepthDeriv
import PCollConeModel

noncomputable section
set_option autoImplicit false
open Set Metric Topology
open scoped ContDiff
namespace Poincare4D.ParentCollarLead
open ThreeStageSmoothAtlas

/-- The radial slope depends on the cone coordinate y; the transverse row also depends on D/W. -/
def pcjSlope (a b y : ℝ) : ℝ :=
  -b - (a - b) * Real.smoothTransition y - ((a - b) * y + 2) * stD y

theorem pcj_hasDerivAt_coneModel {a b W X : ℝ} (hW : 0 < W) :
    HasDerivAt (coneModel a b W) (pcjSlope a b (2 * X / W)) X := by
  have ht := (hasDerivAt_st (2 * X / W)).comp X (((hasDerivAt_id X).const_mul 2).div_const W)
  have hg := ((hasDerivAt_id X).const_mul (a - b)).add_const W
  have hh := ((hasDerivAt_id X).const_mul (-b)).sub (ht.mul hg)
  simp only [Function.comp_apply, id_eq] at hh
  convert hh using 1
  · ext x
    simp [coneModel]
  · simp only [pcjSlope]
    field_simp [hW.ne']
    <;> ring

theorem pcj_slope_le {a b y : ℝ} (hab : b - a ≤ 2) :
    pcjSlope a b y ≤ - min a b := by
  have hs0 := Real.smoothTransition.nonneg y
  have hs1 := Real.smoothTransition.le_one y
  have hb : min a b ≤ b + (a - b) * Real.smoothTransition y := by
    rcases le_total a b with h | h
    · rw [min_eq_left h]
      nlinarith
    · rw [min_eq_right h]
      nlinarith
  have hc : 0 ≤ ((a - b) * y + 2) * stD y := by
    by_cases hd : stD y = 0
    · simp [hd]
    · have hy := stD_support hd
      have hn : 0 ≤ (a - b) * y + 2 := by
        rcases le_total a b with h | h
        · nlinarith
        · nlinarith
      exact mul_nonneg hn (stD_nonneg y)
  unfold pcjSlope
  linarith

theorem pcj_slope_pos_sign (y : ℝ) : pcjSlope (1 / 2) (3 / 2) y ≤ -1 / 2 := by
  have h := pcj_slope_le (a := (1 : ℝ) / 2) (b := 3 / 2) (y := y) (by norm_num)
  norm_num at h ⊢
  exact h

theorem pcj_slope_neg_sign (y : ℝ) : pcjSlope (2 * Real.pi + 1 / 2) (3 / 2) y ≤ -3 / 2 := by
  have hπ := Real.pi_pos
  have h := pcj_slope_le (a := 2 * Real.pi + 1 / 2) (b := 3 / 2) (y := y) (by linarith)
  rw [min_eq_right (by linarith [Real.two_le_pi])] at h
  convert h using 1 <;> ring

end Poincare4D.ParentCollarLead
