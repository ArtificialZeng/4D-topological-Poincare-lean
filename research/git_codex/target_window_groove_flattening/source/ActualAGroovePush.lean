import GrooveLinePush

/-! Actual A-groove clearance, outside equivalence and support separation. -/
noncomputable section
set_option autoImplicit false
namespace Poincare4D.ActualBoundaryPsi.TargetWindowGrooveFlattening
open Complex Set Metric Topology
open Poincare4D.ActualBoundaryPsi.TorusCore
open Poincare4D.ActualBoundaryPsi.TargetWindowProduct
open Poincare4D.ActualBoundaryPsi.TargetWindowCell
open Poincare4D.BingShrinking.Whitehead

def grooveRadius : ℝ := 1 / 32
def cutoff : ℝ := 1 / 4

def aOutside (z : ℝ × ℂ) : Prop := grooveRadius ^ 2 ≤ (archARadius z - 1) ^ 2 + z.2.im ^ 2
def bOutside (z : ℝ × ℂ) : Prop := grooveRadius ^ 2 ≤ (archBRadius z - 1) ^ 2 + z.2.re ^ 2

def aClearance (z : ℝ × ℂ) : ℝ :=
  Real.sqrt (max (grooveRadius ^ 2 - (archARadius z - 1) ^ 2) 0)

theorem continuous_aClearance : Continuous aClearance := by
  unfold aClearance archARadius
  fun_prop

theorem aClearance_nonneg (z : ℝ × ℂ) : 0 ≤ aClearance z := Real.sqrt_nonneg _

theorem aClearance_sq (z : ℝ × ℂ) :
    aClearance z ^ 2 = max (grooveRadius ^ 2 - (archARadius z - 1) ^ 2) 0 :=
  Real.sq_sqrt (le_max_right _ _)

theorem aClearance_le_radius (z : ℝ × ℂ) : aClearance z ≤ grooveRadius := by
  have h := Real.sqrt_le_sqrt (show max (grooveRadius ^ 2 - (archARadius z - 1) ^ 2) 0 ≤
      grooveRadius ^ 2 from max_le (by nlinarith [sq_nonneg (archARadius z - 1)]) (sq_nonneg _))
  simpa only [aClearance, Real.sqrt_sq (by norm_num [grooveRadius] : 0 ≤ grooveRadius)] using h

theorem aClearance_lt_cutoff (z : ℝ × ℂ) : aClearance z < cutoff := by
  have h := aClearance_le_radius z
  norm_num [grooveRadius, cutoff] at *
  linarith

theorem aClearance_pos_iff (z : ℝ × ℂ) :
    0 < aClearance z ↔ (archARadius z - 1) ^ 2 < grooveRadius ^ 2 := by
  rw [aClearance, Real.sqrt_pos]
  simp only [lt_max_iff, lt_self_iff_false, or_false]
  constructor <;> intro h <;> linarith

theorem aOutside_iff_clearance {z : ℝ × ℂ} (hy : 0 ≤ z.2.im) :
    aOutside z ↔ aClearance z ≤ z.2.im := by
  have hs := aClearance_sq z
  have hg := aClearance_nonneg z
  constructor
  · intro h
    have hm : max (grooveRadius ^ 2 - (archARadius z - 1) ^ 2) 0 ≤ z.2.im ^ 2 :=
      max_le (by dsimp [aOutside] at h; linarith) (sq_nonneg _)
    nlinarith
  · intro h
    have hm := le_max_left (grooveRadius ^ 2 - (archARadius z - 1) ^ 2) 0
    dsimp [aOutside]
    nlinarith

theorem aClearance_eq_zero_of_two_le_real {z : ℝ × ℂ} (hx : 2 ≤ z.2.re) :
    aClearance z = 0 := by
  have hR0 : 0 ≤ archARadius z := Real.sqrt_nonneg _
  have hs := Real.sq_sqrt (show 0 ≤ z.2.re ^ 2 +
    max (128 * (z.1 - (2 * Real.pi + θA))) 0 ^ 2 by positivity)
  change archARadius z ^ 2 = _ at hs
  have hR : 2 ≤ archARadius z := by nlinarith [sq_nonneg (max (128 * (z.1 - (2 * Real.pi + θA))) 0)]
  have hm : grooveRadius ^ 2 - (archARadius z - 1) ^ 2 ≤ 0 := by
    norm_num [grooveRadius]; nlinarith
  simp [aClearance, max_eq_right hm]

/-- B is absent on the actual A-changed low strip. Low y alone is insufficient. -/
theorem bOutside_of_a_changed_low {z : ℝ × ℂ} (hx : 0 ≤ z.2.re)
    (hy0 : 0 ≤ z.2.im) (hy1 : z.2.im ≤ cutoff) (hg : 0 < aClearance z) :
    grooveRadius ^ 2 < (archBRadius z - 1) ^ 2 + z.2.re ^ 2 := by
  by_cases hx1 : cutoff ≤ z.2.re
  · norm_num [grooveRadius, cutoff] at *
    nlinarith [sq_nonneg (archBRadius z - 1)]
  · have hA := (aClearance_pos_iff z).mp hg
    have hθ : 2 * Real.pi + θA < z.1 := by
      by_contra hc
      have hm : max (128 * (z.1 - (2 * Real.pi + θA))) 0 = 0 := max_eq_right (by linarith)
      have hR : archARadius z = z.2.re := by
        simp only [archARadius, hm, zero_pow (by norm_num : 2 ≠ 0), add_zero, Real.sqrt_sq hx]
      rw [hR] at hA
      norm_num [grooveRadius, cutoff] at *
      nlinarith
    have hm : max (128 * ((2 * Real.pi + θB) - z.1)) 0 = 0 := by
      apply max_eq_right
      unfold θA θB at *
      linarith
    have hR : archBRadius z = z.2.im := by
      simp only [archBRadius, hm, zero_pow (by norm_num : 2 ≠ 0), add_zero, Real.sqrt_sq hy0]
    rw [hR]
    norm_num [grooveRadius, cutoff] at *
    nlinarith [sq_nonneg z.2.re]

def setImag (z : ℝ × ℂ) (y : ℝ) : ℝ × ℂ := (z.1, (z.2.re : ℂ) + (y : ℂ) * I)
@[simp] theorem setImag_fst (z : ℝ × ℂ) (y : ℝ) : (setImag z y).1 = z.1 := rfl
@[simp] theorem setImag_re (z : ℝ × ℂ) (y : ℝ) : (setImag z y).2.re = z.2.re := by simp [setImag]
@[simp] theorem setImag_im (z : ℝ × ℂ) (y : ℝ) : (setImag z y).2.im = y := by simp [setImag]
@[simp] theorem setImag_self (z : ℝ × ℂ) : setImag z z.2.im = z := by
  apply Prod.ext
  · rfl
  · apply Complex.ext <;> simp [setImag]
@[simp] theorem setImag_setImag (z : ℝ × ℂ) (y y' : ℝ) : setImag (setImag z y) y' = setImag z y' := by simp [setImag]
@[simp] theorem aClearance_setImag (z : ℝ × ℂ) (y : ℝ) : aClearance (setImag z y) = aClearance z := by
  simp [aClearance, archARadius]

def aPush (z : ℝ × ℂ) : ℝ × ℂ := setImag z (linePush cutoff (aClearance z) z.2.im)
def aPull (z : ℝ × ℂ) : ℝ × ℂ := setImag z (linePull cutoff (aClearance z) z.2.im)

theorem aPull_aPush (z : ℝ × ℂ) : aPull (aPush z) = z := by
  unfold aPull aPush
  rw [aClearance_setImag, setImag_im,
    linePull_linePush (by norm_num [cutoff]) (aClearance_nonneg z) (aClearance_lt_cutoff z),
    setImag_setImag, setImag_self]

theorem aPush_aPull (z : ℝ × ℂ) : aPush (aPull z) = z := by
  unfold aPull aPush
  rw [aClearance_setImag, setImag_im,
    linePush_linePull (by norm_num [cutoff]) (aClearance_nonneg z) (aClearance_lt_cutoff z),
    setImag_setImag, setImag_self]

theorem continuous_setImag {f : (ℝ × ℂ) → ℝ} (hf : Continuous f) :
    Continuous (fun z => setImag z (f z)) := by unfold setImag; fun_prop

theorem continuous_aPush : Continuous aPush := by
  apply continuous_setImag
  have hy : Continuous (fun z : ℝ × ℂ => z.2.im) := by fun_prop
  have hc : Continuous (fun z => aClearance z / (cutoff - aClearance z)) :=
    continuous_aClearance.div (continuous_const.sub continuous_aClearance)
      (fun z => (sub_pos.mpr (aClearance_lt_cutoff z)).ne')
  exact hy.sub (hc.mul ((continuous_const.sub hy).max continuous_const))

theorem continuous_aPull : Continuous aPull := by
  apply continuous_setImag
  have hy : Continuous (fun z : ℝ × ℂ => z.2.im) := by fun_prop
  exact hy.add ((continuous_aClearance.div_const cutoff).mul ((continuous_const.sub hy).max continuous_const))

def aPushHomeomorph : (ℝ × ℂ) ≃ₜ (ℝ × ℂ) where
  toFun := aPush
  invFun := aPull
  left_inv := aPull_aPush
  right_inv := aPush_aPull
  continuous_toFun := continuous_aPush
  continuous_invFun := continuous_aPull

end Poincare4D.ActualBoundaryPsi.TargetWindowGrooveFlattening
