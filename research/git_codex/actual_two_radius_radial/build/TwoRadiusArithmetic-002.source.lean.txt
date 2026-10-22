import TwoRadiusTarget
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

noncomputable section
set_option autoImplicit false
namespace Poincare4D.TwoRadiusRadial

def scale (b B : ℝ) : ℝ := B / b

def slope (b a B A : ℝ) : ℝ := (A - B) / (scale b B * a - B)

theorem scale_pos {b B : ℝ} (hb : 0 < b) (hB : 0 < B) : 0 < scale b B :=
  div_pos hB hb

theorem scale_mul_base {b B : ℝ} (hb : 0 < b) : scale b B * b = B := by
  simp [scale, ne_of_gt hb]

theorem slope_denom {b a B : ℝ} (hb : 0 < b) :
    scale b B * a - B = scale b B * (a - b) := by
  rw [mul_sub, scale_mul_base hb]

theorem slope_pos {b a B A : ℝ} (hb : 0 < b) (hba : b < a)
    (hB : 0 < B) (hBA : B < A) : 0 < slope b a B A := by
  unfold slope
  rw [slope_denom hb]
  exact div_pos (sub_pos.mpr hBA) (mul_pos (scale_pos hb hB) (sub_pos.mpr hba))

theorem slope_mul_denom {b a B A : ℝ} (hb : 0 < b) (hba : b < a)
    (hB : 0 < B) : slope b a B A * (scale b B * a - B) = A - B := by
  unfold slope
  exact div_mul_cancel₀ _ (ne_of_gt (by rw [slope_denom hb]; exact mul_pos (scale_pos hb hB) (sub_pos.mpr hba)))

theorem scaled_le_base_iff {b B : ℝ} (hb : 0 < b) (hB : 0 < B) (t : ℝ) :
    scale b B * t ≤ B ↔ t ≤ b := by
  simpa only [scale_mul_base hb] using
    (mul_le_mul_iff_right₀ (scale_pos hb hB) :
      scale b B * t ≤ scale b B * b ↔ t ≤ b)

/-- Norm formula for a scaled threshold map; the actual homeomorphism is constructed separately. -/
def outputRadius (b a B A t : ℝ) : ℝ :=
  if scale b B * t ≤ B then scale b B * t
  else B + slope b a B A * (scale b B * t - B)

theorem outputRadius_le_inner_iff {b a B A : ℝ} (hb : 0 < b) (hba : b < a)
    (hB : 0 < B) (hBA : B < A) (t : ℝ) :
    outputRadius b a B A t ≤ B ↔ t ≤ b := by
  have hk := slope_pos hb hba hB hBA
  unfold outputRadius
  split_ifs with ht
  · exact scaled_le_base_iff hb hB t
  · have ht' : b < t := lt_of_not_ge ((scaled_le_base_iff hb hB t).not.mp ht)
    have hpos : 0 < slope b a B A * (scale b B * t - B) :=
      mul_pos hk (sub_pos.mpr (lt_of_not_ge ht))
    constructor <;> intro h <;> linarith

theorem outputRadius_le_outer_iff {b a B A : ℝ} (hb : 0 < b) (hba : b < a)
    (hB : 0 < B) (hBA : B < A) (t : ℝ) :
    outputRadius b a B A t ≤ A ↔ t ≤ a := by
  have hk := slope_pos hb hba hB hBA
  have hs := scale_pos hb hB
  have he := slope_mul_denom (A := A) hb hba hB
  unfold outputRadius
  split_ifs with ht
  · have htb := (scaled_le_base_iff hb hB t).mp ht
    constructor <;> intro h <;> linarith
  · constructor
    · intro h
      have h1 : scale b B * t - B ≤ scale b B * a - B := by nlinarith
      nlinarith
    · intro h
      have h1 : scale b B * t - B ≤ scale b B * a - B := by nlinarith
      nlinarith

end Poincare4D.TwoRadiusRadial
