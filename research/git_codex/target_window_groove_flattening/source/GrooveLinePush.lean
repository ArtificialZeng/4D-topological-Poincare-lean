import ActualTargetWindowArchBProfile

/-! The explicit cutoff half-line push used by the actual A-groove map. -/
noncomputable section
set_option autoImplicit false
namespace Poincare4D.ActualBoundaryPsi.TargetWindowGrooveFlattening
open Complex Set Metric Topology
open Poincare4D.ActualBoundaryPsi.TorusCore
open Poincare4D.ActualBoundaryPsi.TargetWindowProduct
open Poincare4D.ActualBoundaryPsi.TargetWindowCell

def linePush (a g y : ℝ) : ℝ := y - g / (a - g) * max (a - y) 0

def linePull (a g y : ℝ) : ℝ := y + g / a * max (a - y) 0

theorem linePush_eq_self (a g y : ℝ) (hy : a ≤ y) : linePush a g y = y := by
  simp [linePush, max_eq_right (by linarith : a - y ≤ 0)]

theorem linePull_eq_self (a g y : ℝ) (hy : a ≤ y) : linePull a g y = y := by
  simp [linePull, max_eq_right (by linarith : a - y ≤ 0)]

theorem linePush_zero_clearance (a y : ℝ) : linePush a 0 y = y := by simp [linePush]
theorem linePull_zero_clearance (a y : ℝ) : linePull a 0 y = y := by simp [linePull]

theorem linePush_le_cut {a g y : ℝ} (_ha : 0 < a) (hg : 0 ≤ g) (hga : g < a)
    (hy : y ≤ a) : linePush a g y ≤ a := by
  unfold linePush
  have hc : 0 ≤ g / (a - g) := div_nonneg hg (by linarith)
  nlinarith [mul_nonneg hc (le_max_right (a - y) 0)]

theorem linePull_le_cut {a g y : ℝ} (ha : 0 < a) (_hg : 0 ≤ g) (hga : g < a)
    (hy : y ≤ a) : linePull a g y ≤ a := by
  unfold linePull
  rw [max_eq_left (by linarith)]
  have hc : g / a ≤ 1 := (div_le_one ha).mpr hga.le
  have h := mul_le_mul_of_nonneg_right hc (show 0 ≤ a - y by linarith)
  linarith

theorem linePush_linePull {a g : ℝ} (ha : 0 < a) (hg : 0 ≤ g) (hga : g < a) (y : ℝ) :
    linePush a g (linePull a g y) = y := by
  by_cases hy : y ≤ a
  · have hp := linePull_le_cut ha hg hga hy
    unfold linePush linePull
    rw [max_eq_left (by linarith : 0 ≤ a - y),
      max_eq_left (show 0 ≤ a - (y + g / a * (a - y)) by simpa [linePull, max_eq_left (by linarith : 0 ≤ a - y)] using sub_nonneg.mpr hp)]
    field_simp [ha.ne', (sub_pos.mpr hga).ne']
    ring
  · rw [linePull_eq_self _ _ _ (not_le.mp hy).le,
      linePush_eq_self _ _ _ (not_le.mp hy).le]

theorem linePull_linePush {a g : ℝ} (ha : 0 < a) (hg : 0 ≤ g) (hga : g < a) (y : ℝ) :
    linePull a g (linePush a g y) = y := by
  by_cases hy : y ≤ a
  · have hp := linePush_le_cut ha hg hga hy
    unfold linePull linePush
    rw [max_eq_left (by linarith : 0 ≤ a - y),
      max_eq_left (show 0 ≤ a - (y - g / (a - g) * (a - y)) by simpa [linePush, max_eq_left (by linarith : 0 ≤ a - y)] using sub_nonneg.mpr hp)]
    field_simp [ha.ne', (sub_pos.mpr hga).ne']
    ring
  · rw [linePush_eq_self _ _ _ (not_le.mp hy).le,
      linePull_eq_self _ _ _ (not_le.mp hy).le]

theorem linePush_nonneg_iff {a g : ℝ} (ha : 0 < a) (_hg : 0 ≤ g) (hga : g < a) (y : ℝ) :
    0 ≤ linePush a g y ↔ g ≤ y := by
  by_cases hy : y ≤ a
  · have he : (a - g) * linePush a g y = a * (y - g) := by
      unfold linePush
      rw [max_eq_left (by linarith)]
      field_simp [(sub_pos.mpr hga).ne']
      ring
    constructor <;> intro h
    · by_contra hc
      have hprod := mul_nonneg (sub_pos.mpr hga).le h
      nlinarith
    · have hprod := mul_nonneg ha.le (sub_nonneg.mpr h)
      nlinarith
  · rw [linePush_eq_self _ _ _ (not_le.mp hy).le]
    constructor <;> intro h <;> linarith

theorem linePull_nonneg {a g y : ℝ} (ha : 0 < a) (hg : 0 ≤ g) (hy : 0 ≤ y) :
    0 ≤ linePull a g y := by
  unfold linePull
  exact add_nonneg hy (mul_nonneg (div_nonneg hg ha.le) (le_max_right _ _))

end Poincare4D.ActualBoundaryPsi.TargetWindowGrooveFlattening
