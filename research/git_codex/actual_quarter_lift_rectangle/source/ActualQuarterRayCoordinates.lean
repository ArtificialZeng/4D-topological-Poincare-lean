import ActualQuarterFloorImage

/-! Explicit ray coordinates on the unchanged quarter lift. No disk certificate
or choice of a new floor map is used. -/
noncomputable section
set_option autoImplicit false
namespace Poincare4D.ActualQuarterLiftRectangle
open Complex Set Metric Topology
open Poincare4D.ActualPuncturedTorusQuadrant

def J : Set ℝ := Icc 0 1
def direction (u : ℝ) : ℂ := (u : ℂ) - ((1 - u : ℝ) : ℂ) * I
def rayNorm (u : ℝ) : ℝ := ‖direction u‖
def rayMax (u : ℝ) : ℝ := max u (1 - u)
def lower (u : ℝ) : ℝ := (1 / 40) / rayNorm u
def upper (u : ℝ) : ℝ := (1 / 2) / rayMax u
def rayPoint (u t : ℝ) : ℂ := (t : ℂ) * direction u
def mass (w : ℂ) : ℝ := w.re - w.im
def coordinate (w : ℂ) : ℝ := w.re / mass w

@[simp] theorem direction_re (u : ℝ) : (direction u).re = u := by simp [direction]
@[simp] theorem direction_im (u : ℝ) : (direction u).im = -(1 - u) := by simp [direction]
@[simp] theorem rayPoint_re (u t : ℝ) : (rayPoint u t).re = t * u := by simp [rayPoint]
@[simp] theorem rayPoint_im (u t : ℝ) : (rayPoint u t).im = -(t * (1 - u)) := by simp [rayPoint]; ring
@[simp] theorem mass_rayPoint (u t : ℝ) : mass (rayPoint u t) = t := by simp [mass]; ring

theorem rayMax_pos (u : ℝ) : 0 < rayMax u := by
  have h₁ := le_max_left u (1 - u)
  have h₂ := le_max_right u (1 - u)
  dsimp [rayMax]; linarith

theorem rayMax_le_rayNorm (u : ℝ) : rayMax u ≤ rayNorm u := by
  apply max_le
  · have h := Complex.abs_re_le_norm (direction u)
    simp only [direction_re] at h
    exact (le_abs_self u).trans h
  · have h := Complex.abs_im_le_norm (direction u)
    simp only [direction_im, abs_neg] at h
    exact (le_abs_self (1 - u)).trans h

theorem rayNorm_pos (u : ℝ) : 0 < rayNorm u :=
  (rayMax_pos u).trans_le (rayMax_le_rayNorm u)

theorem lower_pos (u : ℝ) : 0 < lower u := div_pos (by norm_num) (rayNorm_pos u)

theorem lower_lt_upper (u : ℝ) : lower u < upper u := by
  apply (div_lt_div_iff₀ (rayNorm_pos u) (rayMax_pos u)).mpr
  have h := rayMax_le_rayNorm u
  have hp := rayMax_pos u
  nlinarith

theorem continuous_direction : Continuous direction := by unfold direction; fun_prop
theorem continuous_rayNorm : Continuous rayNorm := continuous_direction.norm
theorem continuous_rayMax : Continuous rayMax := by unfold rayMax; fun_prop
theorem continuous_lower : Continuous lower :=
  continuous_const.div continuous_rayNorm (fun u => (rayNorm_pos u).ne')
theorem continuous_upper : Continuous upper :=
  continuous_const.div continuous_rayMax (fun u => (rayMax_pos u).ne')

theorem rayPoint_norm (u t : ℝ) (ht : 0 ≤ t) : ‖rayPoint u t‖ = t * rayNorm u := by
  simp [rayPoint, rayNorm, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg ht]

theorem rayPoint_mem (u t : ℝ) (hu : u ∈ J) (ht : lower u ≤ t ∧ t ≤ upper u) :
    rayPoint u t ∈ quarterLift := by
  have ht0 : 0 ≤ t := (lower_pos u).le.trans ht.1
  have hm := (le_div_iff₀ (rayMax_pos u)).mp ht.2
  have hn := (div_le_iff₀ (rayNorm_pos u)).mp ht.1
  have h₁ := le_max_left u (1 - u)
  have h₂ := le_max_right u (1 - u)
  have hx : t * u ≤ 1 / 2 := by dsimp [rayMax] at hm; nlinarith
  have hy : t * (1 - u) ≤ 1 / 2 := by dsimp [rayMax] at hm; nlinarith
  have hs : ‖rayPoint u t‖ ^ 2 = (rayPoint u t).re ^ 2 + (rayPoint u t).im ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]; ring
  have hnorm : (1 / 40 : ℝ) ≤ ‖rayPoint u t‖ := by rw [rayPoint_norm u t ht0]; exact hn
  change 0 ≤ (rayPoint u t).re ∧ (rayPoint u t).re ≤ 1 / 2 ∧
    -(1 / 2) ≤ (rayPoint u t).im ∧ (rayPoint u t).im ≤ 0 ∧
      (1 / 40 : ℝ) ^ 2 ≤ (rayPoint u t).re ^ 2 + (rayPoint u t).im ^ 2
  simp only [rayPoint_re, rayPoint_im]
  refine ⟨mul_nonneg ht0 hu.1, hx, by linarith, ?_, ?_⟩
  · exact neg_nonpos.mpr (mul_nonneg ht0 (by linarith [hu.2]))
  · simp only [rayPoint_re, rayPoint_im] at hs
    nlinarith [norm_nonneg (rayPoint u t)]

theorem mass_pos (w : quarterLift) : 0 < mass w.val := by
  have hw := w.property
  change 0 ≤ w.val.re ∧ w.val.re ≤ 1 / 2 ∧ -(1 / 2) ≤ w.val.im ∧
    w.val.im ≤ 0 ∧ (1 / 40 : ℝ) ^ 2 ≤ w.val.re ^ 2 + w.val.im ^ 2 at hw
  by_contra h
  have hm : w.val.re - w.val.im ≤ 0 := not_lt.mp h
  have hx : w.val.re = 0 := by linarith [hw.1, hw.2.2.2.1]
  have hy : w.val.im = 0 := by linarith [hw.1, hw.2.2.2.1]
  rw [hx, hy] at hw
  norm_num at hw

theorem coordinate_mem (w : quarterLift) : coordinate w.val ∈ J := by
  have hm := mass_pos w
  have hw := w.property
  refine ⟨div_nonneg hw.1 hm.le, (div_le_one hm).mpr ?_⟩
  dsimp [mass]; linarith [hw.2.2.2.1]

theorem rayPoint_reconstruct (w : quarterLift) :
    rayPoint (coordinate w.val) (mass w.val) = w.val := by
  have hn := (mass_pos w).ne'
  apply Complex.ext
  · rw [rayPoint_re]; dsimp [coordinate]; field_simp
  · rw [rayPoint_im]; dsimp [coordinate]
    calc
      -(mass w.val * (1 - w.val.re / mass w.val)) = w.val.re - mass w.val := by
        field_simp; ring
      _ = w.val.im := by simp [mass]

theorem coordinate_rayPoint (u t : ℝ) (ht : 0 < t) : coordinate (rayPoint u t) = u := by
  simp only [coordinate, rayPoint_re, mass_rayPoint]
  field_simp

theorem mass_bounds (w : quarterLift) :
    lower (coordinate w.val) ≤ mass w.val ∧ mass w.val ≤ upper (coordinate w.val) := by
  have hp := mass_pos w
  have hu := coordinate_mem w
  have hpoint := rayPoint_reconstruct w
  have hx : mass w.val * coordinate w.val = w.val.re := by
    simpa only [rayPoint_re] using congrArg Complex.re hpoint
  have hy : mass w.val * (1 - coordinate w.val) = -w.val.im := by
    have h := congrArg Complex.im hpoint
    simp only [rayPoint_im] at h; linarith
  constructor
  · apply (div_le_iff₀ (rayNorm_pos _)).mpr
    have hnorm : (1 / 40 : ℝ) ≤ ‖w.val‖ := by
      have hsq : ‖w.val‖ ^ 2 = w.val.re ^ 2 + w.val.im ^ 2 := by
        rw [Complex.sq_norm, Complex.normSq_apply]; ring
      have hw := w.property.2.2.2.2
      nlinarith [norm_nonneg w.val]
    have he := congrArg norm hpoint
    rw [rayPoint_norm _ _ hp.le] at he
    exact he ▸ hnorm
  · apply (le_div_iff₀ (rayMax_pos _)).mpr
    rcases le_total (coordinate w.val) (1 - coordinate w.val) with h | h
    · rw [rayMax, max_eq_right h, hy]; linarith [w.property.2.2.1]
    · rw [rayMax, max_eq_left h, hx]; exact w.property.2.1

end Poincare4D.ActualQuarterLiftRectangle
