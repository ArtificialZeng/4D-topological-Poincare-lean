import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.DiffTop.ManifoldNormalFramingAndGeneric4D

set_option maxSynthPendingDepth 3

noncomputable section


/-! # Four-dimensional radial squash for extending a local neck map

The radial squash used for disc coordinates in
`ManifoldNormalFramingAndGeneric4D` works unchanged in four dimensions,
where the smoothness of the squared norm follows from inner product calculus.
-/

set_option autoImplicit false

noncomputable section

namespace Poincare4DModern.Outer

open Set Metric Topology Function Filter
open Poincare4DModern.Core Poincare4DModern.DiffTop
open scoped Manifold ContDiff BigOperators RealInnerProductSpace

/-- Explicit globally `C^∞` radial squashing map `Euc 4 → Metric.ball 0 r₂` (`0 < r₁ < r₂`) that
equals the **IDENTITY** identically on `Metric.closedBall 0 r₁`! -/
def radialBallSquash4D (r₁ r₂ : ℝ) (x : Euc 4) : Euc 4 :=
  let a : ℝ := r₁ ^ 2
  let b : ℝ := (r₁ ^ 2 + r₂ ^ 2) / 2
  let t : ℝ := ‖x‖ ^ 2
  let φ : ℝ := Real.smoothTransition ((t - a) / (b - a))
  (1 / Real.sqrt (1 + φ * (t / b))) • x

lemma radialBallSquash4D_eq_self {r₁ r₂ : ℝ} (hr₁ : 0 < r₁) (hr : r₁ < r₂)
    {x : Euc 4} (hx : x ∈ Metric.closedBall (0 : Euc 4) r₁) :
    radialBallSquash4D r₁ r₂ x = x := by
  unfold radialBallSquash4D
  dsimp only
  have hsq_lt : r₁ ^ 2 < r₂ ^ 2 := by nlinarith
  have hb_sub : 0 < (r₁ ^ 2 + r₂ ^ 2) / 2 - r₁ ^ 2 := by linarith
  have hx_le : ‖x‖ ≤ r₁ := mem_closedBall_zero_iff.mp hx
  have ht_le : ‖x‖ ^ 2 ≤ r₁ ^ 2 := by nlinarith [norm_nonneg x]
  have harg : (‖x‖ ^ 2 - r₁ ^ 2) / ((r₁ ^ 2 + r₂ ^ 2) / 2 - r₁ ^ 2) ≤ 0 :=
    div_nonpos_of_nonpos_of_nonneg (by linarith) hb_sub.le
  rw [Real.smoothTransition.zero_of_nonpos harg, zero_mul, add_zero, Real.sqrt_one, div_one, one_smul]

lemma radialBallSquash4D_mem_ball {r₁ r₂ : ℝ} (hr₁ : 0 < r₁) (hr : r₁ < r₂) (x : Euc 4) :
    radialBallSquash4D r₁ r₂ x ∈ Metric.ball (0 : Euc 4) r₂ := by
  rw [mem_ball_zero_iff]
  unfold radialBallSquash4D
  dsimp only
  let a : ℝ := r₁ ^ 2
  let b : ℝ := (r₁ ^ 2 + r₂ ^ 2) / 2
  have hr₂ : 0 < r₂ := hr₁.trans hr
  have hsq_lt : a < r₂ ^ 2 := by dsimp [a]; nlinarith
  have ha_lt_b : a < b := by dsimp [a, b]; linarith
  have hb_lt_r2 : b < r₂ ^ 2 := by dsimp [b]; linarith
  have hb_pos : 0 < b := by dsimp [b]; positivity
  let t : ℝ := ‖x‖ ^ 2
  let φ : ℝ := Real.smoothTransition ((t - a) / (b - a))
  have hφ0 : 0 ≤ φ := Real.smoothTransition.nonneg _
  have hden_ge1 : 1 ≤ 1 + φ * (t / b) := by
    have : 0 ≤ φ * (t / b) := mul_nonneg hφ0 (div_nonneg (sq_nonneg _) hb_pos.le)
    linarith
  have hsq_pos : 0 < Real.sqrt (1 + φ * (t / b)) := Real.sqrt_pos.mpr (by linarith)
  have hnorm_sq : ‖(1 / Real.sqrt (1 + φ * (t / b))) • x‖ ^ 2 = t / (1 + φ * (t / b)) := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (one_div_pos.mpr hsq_pos), mul_pow,
      one_div, inv_pow, Real.sq_sqrt (by linarith : 0 ≤ 1 + φ * (t / b)), inv_mul_eq_div]
  have hlt_sq : ‖(1 / Real.sqrt (1 + φ * (t / b))) • x‖ ^ 2 < r₂ ^ 2 := by
    rw [hnorm_sq]
    by_cases htb : t ≤ b
    · calc t / (1 + φ * (t / b)) ≤ t / 1 :=
            div_le_div_of_nonneg_left (sq_nonneg _) zero_lt_one hden_ge1
        _ = t := div_one t
        _ ≤ b := htb
        _ < r₂ ^ 2 := hb_lt_r2
    · push Not at htb
      have harg : 1 ≤ (t - a) / (b - a) := (one_le_div (by linarith)).mpr (by linarith)
      have hφ1 : φ = 1 := Real.smoothTransition.one_of_one_le harg
      rw [hφ1, one_mul]
      have hden_pos : 0 < 1 + t / b := by positivity
      have hlt_b : t / (1 + t / b) < b := by
        rw [div_lt_iff₀ hden_pos]
        have heq : b * (1 + t / b) = b + t := by field_simp [hb_pos.ne']
        linarith
      exact hlt_b.trans hb_lt_r2
  change ‖(1 / Real.sqrt (1 + φ * (t / b))) • x‖ < r₂
  nlinarith [norm_nonneg ((1 / Real.sqrt (1 + φ * (t / b))) • x)]

lemma contDiff_radialBallSquash4D {r₁ r₂ : ℝ} (hr₁ : 0 < r₁) (_hr : r₁ < r₂) :
    ContDiff ℝ ∞ (radialBallSquash4D r₁ r₂) := by
  let a : ℝ := r₁ ^ 2
  let b : ℝ := (r₁ ^ 2 + r₂ ^ 2) / 2
  have hb_pos : 0 < b := by dsimp [b]; positivity
  have ht_sm : ContDiff ℝ ∞ (fun x : Euc 4 => ‖x‖ ^ 2) := contDiff_norm_sq ℝ
  have hφ_sm : ContDiff ℝ ∞ (fun x : Euc 4 => Real.smoothTransition ((‖x‖ ^ 2 - a) / (b - a))) :=
    Real.smoothTransition.contDiff.comp ((ht_sm.sub contDiff_const).div_const (b - a))
  have hden_sm : ContDiff ℝ ∞ (fun x : Euc 4 =>
      1 + Real.smoothTransition ((‖x‖ ^ 2 - a) / (b - a)) * (‖x‖ ^ 2 / b)) :=
    contDiff_const.add (hφ_sm.mul (ht_sm.div_const b))
  have hden_ne : ∀ x : Euc 4,
      1 + Real.smoothTransition ((‖x‖ ^ 2 - a) / (b - a)) * (‖x‖ ^ 2 / b) ≠ 0 := fun x => by
    have hnn : 0 ≤ Real.smoothTransition ((‖x‖ ^ 2 - a) / (b - a)) * (‖x‖ ^ 2 / b) :=
      mul_nonneg (Real.smoothTransition.nonneg _) (div_nonneg (sq_nonneg _) hb_pos.le)
    linarith
  have hsqrt_sm := hden_sm.sqrt hden_ne
  have hsqrt_ne : ∀ x : Euc 4,
      Real.sqrt (1 + Real.smoothTransition ((‖x‖ ^ 2 - a) / (b - a)) * (‖x‖ ^ 2 / b)) ≠ 0 := fun x => by
    have hnn : 0 ≤ Real.smoothTransition ((‖x‖ ^ 2 - a) / (b - a)) * (‖x‖ ^ 2 / b) :=
      mul_nonneg (Real.smoothTransition.nonneg _) (div_nonneg (sq_nonneg _) hb_pos.le)
    exact (Real.sqrt_pos.mpr (by linarith)).ne'
  exact (contDiff_const.div hsqrt_sm hsqrt_ne).smul contDiff_id

end Poincare4DModern.Outer

#print axioms Poincare4DModern.Outer.radialBallSquash4D_eq_self
#print axioms Poincare4DModern.Outer.radialBallSquash4D_mem_ball
#print axioms Poincare4DModern.Outer.contDiff_radialBallSquash4D
