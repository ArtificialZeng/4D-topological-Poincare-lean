import PCJCutoffBounds

noncomputable section
set_option autoImplicit false
open Set Metric Topology
open scoped ContDiff
namespace Poincare4D.ParentCollarLead
open ThreeStageSmoothAtlas

def pcjCr (a y t : ℝ) : ℝ := t *
  (Real.smoothTransition y - y * (1 + (a - 3 / 2) * y / 2) * stD y)

/-- Uniform bound for the genuine y,t family, with no t~1 assumption. -/
theorem pcj_cr_bound {a A y t B : ℝ} (ha : 1 / 2 ≤ a) (hA : a ≤ A)
    (ht0 : 0 ≤ t) (ht1 : t ≤ 1) (hB : 0 ≤ B) (hd : stD y ≤ B) :
    |pcjCr a y t| ≤ 1 + (A + 2) * B := by
  have hA0 : 0 < A + 2 := by linarith
  have hs0 := Real.smoothTransition.nonneg y
  have hs1 := Real.smoothTransition.le_one y
  have hterm : |y * (1 + (a - 3 / 2) * y / 2) * stD y| ≤ (A + 2) * B := by
    by_cases hz : stD y = 0
    · simp only [hz, mul_zero, abs_zero]
      positivity
    · have hy := stD_support hz
      have hk0 : 0 ≤ 1 + (a - 3 / 2) * y / 2 := by nlinarith
      have hk1 : 1 + (a - 3 / 2) * y / 2 ≤ A + 2 := by
        rcases le_total a (3 / 2) with h | h <;> nlinarith
      rw [abs_of_nonneg (mul_nonneg (mul_nonneg hy.1 hk0) (stD_nonneg y))]
      have hy0 := hy.1
      have hy1 := hy.2
      have hdn := stD_nonneg y
      calc
        _ ≤ (1 * (A + 2)) * B := by gcongr
        _ = _ := by ring
  unfold pcjCr
  rw [abs_mul, abs_of_nonneg ht0]
  calc
    _ ≤ |Real.smoothTransition y - y * (1 + (a - 3 / 2) * y / 2) * stD y| :=
      mul_le_of_le_one_left (abs_nonneg _) ht1
    _ ≤ |Real.smoothTransition y| + |y * (1 + (a - 3 / 2) * y / 2) * stD y| := by
      simpa only [sub_zero, zero_sub, abs_neg] using
        (abs_sub_le (Real.smoothTransition y) 0 (y * (1 + (a - 3 / 2) * y / 2) * stD y))
    _ ≤ _ := add_le_add (by simpa only [abs_of_nonneg hs0] using hs1) hterm

def pcjModelD (a : ℝ) (j : Bool) (y t : ℝ) (v : ℂ × ℂ) : ℂ × ℂ :=
  (⟨jSide j * pcjSlope a (3 / 2) y * v.1.re + pcjCr a y t * v.1.im, v.1.im⟩,
    ⟨jSide j * v.2.re / 2, v.2.im⟩)

/-- Full four-real-coordinate paired coercivity of the two-parameter model. -/
theorem pcj_model_coercive {a y t C p : ℝ} (ha : 1 / 2 ≤ a) (hC : 1 ≤ C)
    (hp0 : 0 < p) (hp : p ≤ 1 / (2 * C ^ 2)) (hcr : |pcjCr a y t| ≤ C)
    (j : Bool) (v : ℂ × ℂ) : p / 4 * nsq v ≤ jPair p j (pcjModelD a j y t v) v := by
  have hsl := pcj_slope_le (a := a) (b := (3 : ℝ) / 2) (y := y) (by linarith)
  have ha' : 1 / 2 ≤ -pcjSlope a (3 / 2) y := by
    have hh : (1 : ℝ) / 2 ≤ min a (3 / 2) := le_min ha (by norm_num)
    linarith
  have hcr' : |-jSide j * pcjCr a y t| ≤ C := by
    simpa only [abs_mul, abs_neg, abs_jSide, one_mul] using hcr
  have h := model_pos hp0 hC hp ha' (le_refl (0 : ℝ)) hcr'
    (d₁ := v.1.re) (d₂ := v.1.im) (d₃ := v.2.re) (d₄ := v.2.im)
  convert h using 1
  · rfl
  · cases j <;> simp [jPair, pcjModelD, jSide] <;> ring

end Poincare4D.ParentCollarLead
