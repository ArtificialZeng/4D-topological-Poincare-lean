import Poincare4D.GlobalSelfPlumbing
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! An explicit radial change from the finite one-kink outside disk of radius
eight to the global one-kink outside disk of radius three.  The entire disk of
radius two, containing both plumbing ports and their collars, is fixed. -/
noncomputable section
set_option autoImplicit false

namespace Poincare4D.CoreFramedTubeBridge.SingleKink
open GlobalSelfPlumbing

def radialMap (z : Plane) : Plane :=
  ((max (2 : ℝ) ‖z‖ + 10) / (6 * max (2 : ℝ) ‖z‖)) • z

def radialInverse (z : Plane) : Plane :=
  ((6 * max (2 : ℝ) ‖z‖ - 10) / max (2 : ℝ) ‖z‖) • z

theorem radialMap_fixed {z : Plane} (hz : ‖z‖ ≤ 2) : radialMap z = z := by
  norm_num [radialMap, max_eq_left hz]

theorem radialInverse_fixed {z : Plane} (hz : ‖z‖ ≤ 2) : radialInverse z = z := by
  norm_num [radialInverse, max_eq_left hz]

theorem radialMap_outer {z : Plane} (hz : 2 ≤ ‖z‖) :
    radialMap z = ((‖z‖ + 10) / (6 * ‖z‖)) • z := by
  simp only [radialMap, max_eq_right hz]

theorem radialInverse_outer {z : Plane} (hz : 2 ≤ ‖z‖) :
    radialInverse z = ((6 * ‖z‖ - 10) / ‖z‖) • z := by
  simp only [radialInverse, max_eq_right hz]

theorem norm_radialMap_outer {z : Plane} (hz : 2 ≤ ‖z‖) :
    ‖radialMap z‖ = (‖z‖ + 10) / 6 := by
  have hp : 0 < ‖z‖ := by linarith
  rw [radialMap_outer hz, norm_smul, Real.norm_eq_abs,
    abs_of_pos (div_pos (by linarith) (mul_pos (by norm_num) hp))]
  field_simp

theorem norm_radialInverse_outer {z : Plane} (hz : 2 ≤ ‖z‖) :
    ‖radialInverse z‖ = 6 * ‖z‖ - 10 := by
  have hp : 0 < ‖z‖ := by linarith
  rw [radialInverse_outer hz, norm_smul, Real.norm_eq_abs,
    abs_of_pos (div_pos (by linarith) hp)]
  field_simp

theorem radialInverse_radialMap (z : Plane) : radialInverse (radialMap z) = z := by
  by_cases hz : ‖z‖ ≤ 2
  · rw [radialMap_fixed hz, radialInverse_fixed hz]
  · have hz' : 2 ≤ ‖z‖ := (lt_of_not_ge hz).le
    have hn := norm_radialMap_outer hz'
    have hlarge : 2 ≤ ‖radialMap z‖ := by rw [hn]; linarith
    rw [radialInverse_outer hlarge, hn, radialMap_outer hz', smul_smul]
    have hp : ‖z‖ ≠ 0 := ne_of_gt (by linarith)
    have hp' : ‖z‖ + 10 ≠ 0 := ne_of_gt (by linarith)
    have hscalar : (6 * ((‖z‖ + 10) / 6) - 10) / ((‖z‖ + 10) / 6) *
        ((‖z‖ + 10) / (6 * ‖z‖)) = 1 := by
      field_simp
      ring
    rw [hscalar, one_smul]

theorem radialMap_radialInverse (z : Plane) : radialMap (radialInverse z) = z := by
  by_cases hz : ‖z‖ ≤ 2
  · rw [radialInverse_fixed hz, radialMap_fixed hz]
  · have hz' : 2 ≤ ‖z‖ := (lt_of_not_ge hz).le
    have hn := norm_radialInverse_outer hz'
    have hlarge : 2 ≤ ‖radialInverse z‖ := by rw [hn]; linarith
    rw [radialMap_outer hlarge, hn, radialInverse_outer hz', smul_smul]
    have hp : ‖z‖ ≠ 0 := ne_of_gt (by linarith)
    have hp' : 6 * ‖z‖ - 10 ≠ 0 := ne_of_gt (by linarith)
    have hscalar : ((6 * ‖z‖ - 10) + 10) / (6 * (6 * ‖z‖ - 10)) *
        ((6 * ‖z‖ - 10) / ‖z‖) = 1 := by
      field_simp
      ring
    rw [hscalar, one_smul]

theorem continuous_radialMap : Continuous radialMap := by
  have hc : Continuous (fun z : Plane => max (2 : ℝ) ‖z‖) :=
    continuous_const.max continuous_norm
  exact ((hc.add continuous_const).div (continuous_const.mul hc)
    (fun z => ne_of_gt (mul_pos (by norm_num) (lt_of_lt_of_le (by norm_num)
      (le_max_left (2 : ℝ) ‖z‖))))).smul continuous_id

theorem continuous_radialInverse : Continuous radialInverse := by
  have hc : Continuous (fun z : Plane => max (2 : ℝ) ‖z‖) :=
    continuous_const.max continuous_norm
  exact (((continuous_const.mul hc).sub continuous_const).div hc
    (fun z => ne_of_gt (lt_of_lt_of_le (by norm_num) (le_max_left (2 : ℝ) ‖z‖)))).smul
      continuous_id

def radialHomeomorph : Plane ≃ₜ Plane where
  toFun := radialMap
  invFun := radialInverse
  left_inv := radialInverse_radialMap
  right_inv := radialMap_radialInverse
  continuous_toFun := continuous_radialMap
  continuous_invFun := continuous_radialInverse

theorem radialHomeomorph_fixed {z : Plane} (hz : ‖z‖ ≤ 2) :
    radialHomeomorph z = z := radialMap_fixed hz

theorem radialHomeomorph_norm_le_three_iff (z : Plane) :
    ‖radialHomeomorph z‖ ≤ 3 ↔ ‖z‖ ≤ 8 := by
  change ‖radialMap z‖ ≤ 3 ↔ ‖z‖ ≤ 8
  by_cases hz : ‖z‖ ≤ 2
  · rw [radialMap_fixed hz]
    constructor <;> intro h <;> linarith
  · rw [norm_radialMap_outer (lt_of_not_ge hz).le]
    constructor <;> intro h <;> linarith

theorem radialHomeomorph_norm_le_two_iff (z : Plane) :
    ‖radialHomeomorph z‖ ≤ 2 ↔ ‖z‖ ≤ 2 := by
  change ‖radialMap z‖ ≤ 2 ↔ ‖z‖ ≤ 2
  by_cases hz : ‖z‖ ≤ 2
  · rw [radialMap_fixed hz]
  · rw [norm_radialMap_outer (lt_of_not_ge hz).le]
    constructor <;> intro h <;> linarith

theorem radialHomeomorph_outer_eight {z : Plane} (hz : ‖z‖ = 8) :
    radialHomeomorph z = (3 / 8 : ℝ) • z := by
  change radialMap z = _
  rw [radialMap_outer (by linarith), hz]
  norm_num

end Poincare4D.CoreFramedTubeBridge.SingleKink
