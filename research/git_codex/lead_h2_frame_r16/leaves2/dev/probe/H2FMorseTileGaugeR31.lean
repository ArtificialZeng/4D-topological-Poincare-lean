import H2FStatementsR31

noncomputable section
set_option autoImplicit false
open Set Function Topology Metric

namespace Poincare4D.H2F

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- Precoordinates `(u,v)` for the quadratic Morse chart `(u,√2 v)`.
The two bounds are the height band and the invariant product radius. -/
def tileGaugeR31 (x : E × F) : ℝ := max |2*‖x.2‖^2 - ‖x.1‖^2| (‖x.1‖ * ‖x.2‖)

def tileRadiusR31 (x : E × F) : ℝ := Real.sqrt (tileGaugeR31 x)

theorem tileGauge_nonneg_R31 (x : E × F) : 0 ≤ tileGaugeR31 x :=
  (abs_nonneg _).trans (le_max_left _ _)

theorem tileGauge_smul_R31 {c : ℝ} (hc : 0 ≤ c) (x : E × F) :
    tileGaugeR31 (c • x) = c^2 * tileGaugeR31 x := by
  unfold tileGaugeR31
  change max |2*‖c • x.2‖^2-‖c • x.1‖^2| (‖c • x.1‖ * ‖c • x.2‖) = _
  simp only [norm_smul,Real.norm_of_nonneg hc]
  rw [show 2*(c*‖x.2‖)^2-(c*‖x.1‖)^2 = c^2*(2*‖x.2‖^2-‖x.1‖^2) by ring,
    show (c*‖x.1‖)*(c*‖x.2‖) = c^2*(‖x.1‖*‖x.2‖) by ring,
    abs_mul,abs_of_nonneg (sq_nonneg c),mul_max_of_nonneg _ _ (sq_nonneg c)]

theorem tileRadius_continuous_R31 : Continuous (tileRadiusR31 : E × F → ℝ) := by
  unfold tileRadiusR31 tileGaugeR31
  fun_prop

theorem tileRadius_nonneg_R31 (x : E × F) : 0 ≤ tileRadiusR31 x := Real.sqrt_nonneg _

theorem tileRadius_sq_R31 (x : E × F) : tileRadiusR31 x ^ 2 = tileGaugeR31 x :=
  Real.sq_sqrt (tileGauge_nonneg_R31 x)

theorem tileRadius_smul_R31 {c : ℝ} (hc : 0 ≤ c) (x : E × F) :
    tileRadiusR31 (c • x) = c * tileRadiusR31 x := by
  unfold tileRadiusR31
  rw [tileGauge_smul_R31 hc,Real.sqrt_mul (sq_nonneg c),Real.sqrt_sq hc]

theorem tileRadius_bounds_R31 (x : E × F) :
    ‖x‖ ≤ 2 * tileRadiusR31 x ∧ tileRadiusR31 x ≤ 2 * ‖x‖ := by
  have ha := norm_nonneg x.1
  have hb := norm_nonneg x.2
  have hd : |2*‖x.2‖^2-‖x.1‖^2| ≤ tileGaugeR31 x := le_max_left _ _
  have hp : ‖x.1‖*‖x.2‖ ≤ tileGaugeR31 x := le_max_right _ _
  have hs := tileRadius_sq_R31 x
  have hr := tileRadius_nonneg_R31 x
  have hn : ‖x‖^2 ≤ 2 * tileGaugeR31 x := by
    rw [Prod.norm_def]
    by_cases h : ‖x.1‖ ≤ ‖x.2‖
    · rw [max_eq_right h]
      have hd' := (le_abs_self (2*‖x.2‖^2-‖x.1‖^2)).trans hd
      have hsq := sq_le_sq' (by linarith : -‖x.2‖ ≤ ‖x.1‖) h
      nlinarith [sq_nonneg ‖x.2‖]
    · have hg := (lt_of_not_ge h).le
      rw [max_eq_left hg]
      by_cases hh : ‖x.1‖ ≤ 2*‖x.2‖
      · nlinarith [mul_nonneg ha (sub_nonneg.mpr hh)]
      · have hh' : 2*‖x.2‖ ≤ ‖x.1‖ := (lt_of_not_ge hh).le
        have hd' := (neg_le_abs (2*‖x.2‖^2-‖x.1‖^2)).trans hd
        have hsq := sq_le_sq' (by linarith : -‖x.1‖ ≤ 2*‖x.2‖) hh'
        nlinarith
  have hu : tileGaugeR31 x ≤ 2 * ‖x‖^2 := by
    have h1 : ‖x.1‖ ≤ ‖x‖ := by rw [Prod.norm_def]; exact le_max_left _ _
    have h2 : ‖x.2‖ ≤ ‖x‖ := by rw [Prod.norm_def]; exact le_max_right _ _
    have q1 := sq_le_sq' (by linarith [norm_nonneg x] : -‖x‖ ≤ ‖x.1‖) h1
    have q2 := sq_le_sq' (by linarith [norm_nonneg x] : -‖x‖ ≤ ‖x.2‖) h2
    apply max_le
    · apply abs_le.mpr
      constructor <;> nlinarith [sq_nonneg ‖x‖]
    · nlinarith [mul_le_mul h1 h2 hb (norm_nonneg x),sq_nonneg ‖x‖]
  constructor
  · by_contra h
    have hlt : 2 * tileRadiusR31 x < ‖x‖ := not_le.mp h
    have hk := sq_lt_sq' (by linarith [norm_nonneg x] : -‖x‖ < 2 * tileRadiusR31 x) hlt
    nlinarith [sq_nonneg (tileRadiusR31 x)]
  · by_contra h
    have hlt : 2 * ‖x‖ < tileRadiusR31 x := not_le.mp h
    have hk := sq_lt_sq' (by linarith [norm_nonneg x] : -tileRadiusR31 x < 2 * ‖x‖) hlt
    nlinarith [sq_nonneg ‖x‖]

theorem tileRadius_pos_R31 {x : E × F} (hx : x ≠ 0) : 0 < tileRadiusR31 x := by
  have h := (tileRadius_bounds_R31 x).1
  linarith [norm_pos_iff.mpr hx]

end Poincare4D.H2F
