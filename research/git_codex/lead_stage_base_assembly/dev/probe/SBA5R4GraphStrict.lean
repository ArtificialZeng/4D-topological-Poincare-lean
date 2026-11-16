import SBA5R4OpenModel
noncomputable section
set_option autoImplicit false
namespace Poincare4D.SBA5.R4
open ThreeStageSmoothAtlas

theorem sqrt_error_strict {a b d : ℝ} (ha : 0 ≤ a) (hab : a < b) (hd : 0 < d) :
    Real.sqrt (b^2+d^2)-b < Real.sqrt (a^2+d^2)-a := by
  have hb : 0 ≤ b := ha.trans hab.le
  have hs₁ : 0 < Real.sqrt (a^2+d^2) := Real.sqrt_pos.2 (by nlinarith)
  have hs₂ : 0 < Real.sqrt (b^2+d^2) := Real.sqrt_pos.2 (by nlinarith)
  have he₁ := Real.sq_sqrt (show 0 ≤ a^2+d^2 by positivity)
  have he₂ := Real.sq_sqrt (show 0 ≤ b^2+d^2 by positivity)
  have hmono : Real.sqrt (a^2+d^2) ≤ Real.sqrt (b^2+d^2) := Real.sqrt_le_sqrt (by nlinarith)
  have hid₁ : Real.sqrt (a^2+d^2)-a = d^2/(Real.sqrt (a^2+d^2)+a) := by
    apply (eq_div_iff (by positivity : Real.sqrt (a^2+d^2)+a ≠ 0)).mpr
    nlinarith
  have hid₂ : Real.sqrt (b^2+d^2)-b = d^2/(Real.sqrt (b^2+d^2)+b) := by
    apply (eq_div_iff (by positivity : Real.sqrt (b^2+d^2)+b ≠ 0)).mpr
    nlinarith
  rw [hid₁,hid₂]
  apply (div_lt_div_iff₀ (by positivity) (by positivity)).mpr
  nlinarith [sq_pos_of_pos hd]

theorem smoothGraph_zero_left (t : ℝ) (ht : t < Real.pi) :
    smoothGraph 0 t = max (Real.pi-t) t := by
  have hB : t-3*Real.pi/2 < 0 := by linarith [Real.pi_pos]
  unfold smoothGraph smoothMax
  simp only [zero_pow (by decide : 2 ≠ 0),add_zero,Real.sqrt_sq_eq_abs,abs_of_neg hB]
  rcases le_total t (Real.pi/2) with h|h
  · rw [abs_of_nonpos (by linarith),max_eq_left (by linarith)]
    ring
  · rw [abs_of_nonneg (by linarith),max_eq_right (by linarith)]
    ring

theorem smoothGraph_strict_left {d t : ℝ} (hd : 0 < d) (ht : t < Real.pi) :
    Real.pi-t < smoothGraph d t ∧ t < smoothGraph d t := by
  have hB : t-3*Real.pi/2 < 0 := by linarith [Real.pi_pos]
  have hab : |t-Real.pi/2| < |t-3*Real.pi/2| := by
    rw [abs_of_neg hB,abs_lt]
    constructor <;> linarith [Real.pi_pos]
  have he := sqrt_error_strict (abs_nonneg (t-Real.pi/2)) hab hd
  simp only [sq_abs] at he
  have hg : smoothGraph 0 t < smoothGraph d t := by
    unfold smoothGraph smoothMax
    simp only [zero_pow (by decide : 2 ≠ 0),add_zero,Real.sqrt_sq_eq_abs]
    linarith
  rw [smoothGraph_zero_left t ht] at hg
  exact ⟨(le_max_left _ _).trans_lt hg,(le_max_right _ _).trans_lt hg⟩

theorem smoothGraph_reflection (d t : ℝ) : smoothGraph d (2*Real.pi-t) = 2*Real.pi-smoothGraph d t := by
  have h₁ : (2*Real.pi-t-Real.pi/2)^2 = (t-3*Real.pi/2)^2 := by ring
  have h₂ : (2*Real.pi-t-3*Real.pi/2)^2 = (t-Real.pi/2)^2 := by ring
  unfold smoothGraph smoothMax
  rw [h₁,h₂]
  ring

theorem smoothGraph_strict_right {d t : ℝ} (hd : 0 < d) (ht : Real.pi < t) :
    smoothGraph d t < 3*Real.pi-t ∧ smoothGraph d t < t := by
  have he := smoothGraph_strict_left hd (show 2*Real.pi-t < Real.pi by linarith)
  rw [smoothGraph_reflection] at he
  constructor <;> linarith [he.1,he.2]
end Poincare4D.SBA5.R4
