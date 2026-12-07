import Poincare4DModern.Outer.BKKPR20_Step1_HandleTradingCancel5D

/-!
# Close6 Lv1 — the Euclidean nudge model at an index-three critical point

In an adapted chart of an index-three critical point the height is
`morseQuad 3 5 = -|D|² + |A|²` with descending block `D = (y₀, y₁, y₂)` and ascending block
`A = (y₃, y₄)`, and the field is the linear model `morseGrad2 3 = 2(-D, A)`.

The nudge adds `β(|A|²) χ(|D|²) • w` with `w` in the descending block, `β` a bump supported in
`(c₁, c₂)` and `χ` a bump equal to `1` near `0`.  This file proves, purely in `Euc 5`:

* the nudged field is still gradient-like for `morseQuad 3 5` away from the origin as soon as
  `‖w‖² < 4 c₁` (`close6Lv_nudged_inner_pos`);
* the local ascending circle of radius `√η` (`η ≤ c₁`) is carried by the explicit curve
  `(κ(t) w_D, √η e^{2t}(cos θ, sin θ))` (`close6Lv_nudgeCurve_hasDerivAt`), where `κ` solves
  `κ' = -2κ + β(η e^{4t})`, is `0` for `t ≤ 0` and lies in `[0, 1/2]`;
* beyond the shell the flow-invariant `√|A|² • D` of the curve is the constant `K • w_D`
  with `K > 0` independent of `θ` and of `w` (`close6Lv_nudgeCurve_invariant`).
-/

set_option autoImplicit false
noncomputable section
namespace Poincare4DModern.Outer
open Set Metric Topology Filter Function MeasureTheory
open Poincare4DModern.Core Poincare4DModern.DiffTop
open scoped NNReal Topology ContDiff

section Close6LvModel

/-- Squared norm of the ascending block of an index-three chart. -/
def close6LvA2 (y : Euc 5) : ℝ := y 3 ^ 2 + y 4 ^ 2

/-- Squared norm of the descending block of an index-three chart. -/
def close6LvD2 (y : Euc 5) : ℝ := y 0 ^ 2 + y 1 ^ 2 + y 2 ^ 2

lemma close6LvA2_nonneg (y : Euc 5) : 0 ≤ close6LvA2 y := by unfold close6LvA2; positivity

lemma close6LvD2_nonneg (y : Euc 5) : 0 ≤ close6LvD2 y := by unfold close6LvD2; positivity

lemma close6Lv_contDiff_A2 : ContDiff ℝ ∞ close6LvA2 := by
  unfold close6LvA2
  exact ((EuclideanSpace.proj (𝕜 := ℝ) (3 : Fin 5)).contDiff.pow 2).add
    ((EuclideanSpace.proj (𝕜 := ℝ) (4 : Fin 5)).contDiff.pow 2)

lemma close6Lv_contDiff_D2 : ContDiff ℝ ∞ close6LvD2 := by
  unfold close6LvD2
  exact (((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 5)).contDiff.pow 2).add
    ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 5)).contDiff.pow 2)).add
    ((EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 5)).contDiff.pow 2)

/-- The shell profile in the variable `|A|²`: equal to `1` near the midpoint of `(c₁, c₂)`
and vanishing outside `(c₁, c₂)`. -/
def close6LvShellBump {c₁ c₂ : ℝ} (h : c₁ < c₂) : ContDiffBump ((c₁ + c₂) / 2) where
  rIn := (c₂ - c₁) / 8
  rOut := (c₂ - c₁) / 4
  rIn_pos := by linarith
  rIn_lt_rOut := by linarith

/-- The core profile in the variable `|D|²`: equal to `1` on `[-σ²/4, σ²/4]`. -/
def close6LvCoreBump {σ : ℝ} (hσ : 0 < σ) : ContDiffBump (0 : ℝ) where
  rIn := σ ^ 2 / 4
  rOut := σ ^ 2 / 2
  rIn_pos := by positivity
  rIn_lt_rOut := by have : 0 < σ ^ 2 := by positivity
                    linarith

lemma close6LvShellBump_eq_zero_of_le {c₁ c₂ : ℝ} (h : c₁ < c₂) {s : ℝ} (hs : s ≤ c₁) :
    close6LvShellBump h s = 0 := by
  apply ContDiffBump.zero_of_le_dist
  change (c₂ - c₁) / 4 ≤ dist s ((c₁ + c₂) / 2)
  rw [Real.dist_eq, abs_of_neg (by linarith)]
  linarith

lemma close6LvShellBump_eq_zero_of_ge {c₁ c₂ : ℝ} (h : c₁ < c₂) {s : ℝ} (hs : c₂ ≤ s) :
    close6LvShellBump h s = 0 := by
  apply ContDiffBump.zero_of_le_dist
  change (c₂ - c₁) / 4 ≤ dist s ((c₁ + c₂) / 2)
  rw [Real.dist_eq, abs_of_pos (by linarith)]
  linarith

lemma close6LvShellBump_mid {c₁ c₂ : ℝ} (h : c₁ < c₂) :
    close6LvShellBump h ((c₁ + c₂) / 2) = 1 :=
  ContDiffBump.one_of_mem_closedBall _ (Metric.mem_closedBall_self (by
    change (0 : ℝ) ≤ (c₂ - c₁) / 8; linarith))

lemma close6LvShellBump_one_near {c₁ c₂ : ℝ} (h : c₁ < c₂) {s : ℝ}
    (hs : |s - (c₁ + c₂) / 2| ≤ (c₂ - c₁) / 8) : close6LvShellBump h s = 1 :=
  ContDiffBump.one_of_mem_closedBall _ (by
    rw [Metric.mem_closedBall, Real.dist_eq]; exact hs)

lemma close6LvCoreBump_one {σ : ℝ} (hσ : 0 < σ) {s : ℝ} (hs0 : 0 ≤ s) (hs : s ≤ σ ^ 2 / 4) :
    close6LvCoreBump hσ s = 1 :=
  ContDiffBump.one_of_mem_closedBall _ (by
    rw [Metric.mem_closedBall, Real.dist_eq, sub_zero, abs_of_nonneg hs0]; exact hs)

lemma close6LvCoreBump_eq_zero_of_ge {σ : ℝ} (hσ : 0 < σ) {s : ℝ} (hs : σ ^ 2 / 2 ≤ s) :
    close6LvCoreBump hσ s = 0 := by
  have hσ2 : 0 ≤ σ ^ 2 := by positivity
  have hs0 : 0 ≤ s := by linarith
  apply ContDiffBump.zero_of_le_dist
  change σ ^ 2 / 2 ≤ dist s 0
  rw [Real.dist_eq, sub_zero, abs_of_nonneg hs0]
  exact hs

/-- The Euclidean nudge field. -/
def close6LvNudge {c₁ c₂ σ : ℝ} (h : c₁ < c₂) (hσ : 0 < σ) (w : Euc 5) (y : Euc 5) : Euc 5 :=
  (close6LvShellBump h (close6LvA2 y) * close6LvCoreBump hσ (close6LvD2 y)) • w

lemma close6Lv_contDiff_nudge {c₁ c₂ σ : ℝ} (h : c₁ < c₂) (hσ : 0 < σ) (w : Euc 5) :
    ContDiff ℝ ∞ (close6LvNudge h hσ w) := by
  unfold close6LvNudge
  exact (((close6LvShellBump h).contDiff.comp close6Lv_contDiff_A2).mul
    ((close6LvCoreBump hσ).contDiff.comp close6Lv_contDiff_D2)).smul contDiff_const

lemma close6Lv_nudge_eq_zero_of_A2_le {c₁ c₂ σ : ℝ} (h : c₁ < c₂) (hσ : 0 < σ) (w : Euc 5)
    {y : Euc 5} (hy : close6LvA2 y ≤ c₁) : close6LvNudge h hσ w y = 0 := by
  unfold close6LvNudge
  rw [close6LvShellBump_eq_zero_of_le h hy, zero_mul, zero_smul]

lemma close6Lv_nudge_eq_zero_of_A2_ge {c₁ c₂ σ : ℝ} (h : c₁ < c₂) (hσ : 0 < σ) (w : Euc 5)
    {y : Euc 5} (hy : c₂ ≤ close6LvA2 y) : close6LvNudge h hσ w y = 0 := by
  unfold close6LvNudge
  rw [close6LvShellBump_eq_zero_of_ge h hy, zero_mul, zero_smul]

lemma close6Lv_nudge_eq_zero_of_D2_ge {c₁ c₂ σ : ℝ} (h : c₁ < c₂) (hσ : 0 < σ) (w : Euc 5)
    {y : Euc 5} (hy : σ ^ 2 / 2 ≤ close6LvD2 y) : close6LvNudge h hσ w y = 0 := by
  unfold close6LvNudge
  rw [close6LvCoreBump_eq_zero_of_ge hσ hy, mul_zero, zero_smul]

/-- Coordinates of the index-three linear model. -/
lemma close6Lv_morseGrad2_three_apply (y : Euc 5) :
    morseGrad2 3 y = mkEuc5 (-2 * y 0) (-2 * y 1) (-2 * y 2) (2 * y 3) (2 * y 4) := by
  apply euc5_ext <;> simp [morseGrad2, morseGradVec, PiLp.smul_apply, smul_eq_mul]

/-- The height of the index-three model in block form. -/
lemma close6Lv_morseQuad_three (y : Euc 5) :
    morseQuad 3 5 y = -close6LvD2 y + close6LvA2 y := by
  simp only [morseQuad, close6LvD2, close6LvA2, Finset.sum_filter, Fin.sum_univ_five]
  norm_num

/-- The pairing of the model gradient `morseGrad2 3 y` with the nudged field is positive away
from the origin once `‖w‖² < 4 c₁` and `w` has no ascending components. -/
theorem close6Lv_nudged_inner_pos {c₁ c₂ σ : ℝ} (h : c₁ < c₂) (hσ : 0 < σ)
    {w : Euc 5} (hw3 : w 3 = 0) (hw4 : w 4 = 0) (hw : ‖w‖ ^ 2 < 4 * c₁)
    {y : Euc 5} (hy : y ≠ 0) :
    0 < (-2 * y 0) * (-2 * y 0 + close6LvNudge h hσ w y 0) +
      (-2 * y 1) * (-2 * y 1 + close6LvNudge h hσ w y 1) +
      (-2 * y 2) * (-2 * y 2 + close6LvNudge h hσ w y 2) +
      (2 * y 3) * (2 * y 3 + close6LvNudge h hσ w y 3) +
      (2 * y 4) * (2 * y 4 + close6LvNudge h hσ w y 4) := by
  set β := close6LvShellBump h (close6LvA2 y) with hβ
  set χ := close6LvCoreBump hσ (close6LvD2 y) with hχ
  have hβ0 : 0 ≤ β := ContDiffBump.nonneg _
  have hβ1 : β ≤ 1 := ContDiffBump.le_one _
  have hχ0 : 0 ≤ χ := ContDiffBump.nonneg _
  have hχ1 : χ ≤ 1 := ContDiffBump.le_one _
  have hn : ∀ i : Fin 5, close6LvNudge h hσ w y i = β * χ * w i := fun i => by
    simp [close6LvNudge, hβ, hχ, PiLp.smul_apply, smul_eq_mul]
  rw [hn 0, hn 1, hn 2, hn 3, hn 4, hw3, hw4]
  have hwn : ‖w‖ ^ 2 = w 0 ^ 2 + w 1 ^ 2 + w 2 ^ 2 := by
    rw [norm_sq_euc5, hw3, hw4]; ring
  have hy2 : 0 < y 0 ^ 2 + y 1 ^ 2 + y 2 ^ 2 + y 3 ^ 2 + y 4 ^ 2 := by
    rw [← norm_sq_euc5]; exact pow_pos (norm_pos_iff.mpr hy) 2
  have hbc0 : 0 ≤ β * χ := mul_nonneg hβ0 hχ0
  have hbc1 : β * χ ≤ 1 := by nlinarith
  by_cases hsupp : β * χ = 0
  · rw [hsupp]; nlinarith
  · -- on the support of the shell bump, `|A|² > c₁`
    have hA : c₁ < y 3 ^ 2 + y 4 ^ 2 := by
      by_contra hle
      push Not at hle
      have : β = 0 := by rw [hβ]; exact close6LvShellBump_eq_zero_of_le h (by unfold close6LvA2; exact hle)
      exact hsupp (by rw [this, zero_mul])
    -- `2⟨D, w⟩ ≤ |D|² + |w|²`
    have hcs : 2 * (y 0 * w 0 + y 1 * w 1 + y 2 * w 2) ≤
        (y 0 ^ 2 + y 1 ^ 2 + y 2 ^ 2) + (w 0 ^ 2 + w 1 ^ 2 + w 2 ^ 2) := by
      nlinarith [sq_nonneg (y 0 - w 0), sq_nonneg (y 1 - w 1), sq_nonneg (y 2 - w 2)]
    have hkey : β * χ * (2 * (y 0 * w 0 + y 1 * w 1 + y 2 * w 2)) ≤
        β * χ * ((y 0 ^ 2 + y 1 ^ 2 + y 2 ^ 2) + (w 0 ^ 2 + w 1 ^ 2 + w 2 ^ 2)) :=
      mul_le_mul_of_nonneg_left hcs hbc0
    have hsum0 : 0 ≤ (y 0 ^ 2 + y 1 ^ 2 + y 2 ^ 2) + (w 0 ^ 2 + w 1 ^ 2 + w 2 ^ 2) := by positivity
    have hle1 : β * χ * ((y 0 ^ 2 + y 1 ^ 2 + y 2 ^ 2) + (w 0 ^ 2 + w 1 ^ 2 + w 2 ^ 2)) ≤
        (y 0 ^ 2 + y 1 ^ 2 + y 2 ^ 2) + (w 0 ^ 2 + w 1 ^ 2 + w 2 ^ 2) := by
      calc β * χ * ((y 0 ^ 2 + y 1 ^ 2 + y 2 ^ 2) + (w 0 ^ 2 + w 1 ^ 2 + w 2 ^ 2))
          ≤ 1 * ((y 0 ^ 2 + y 1 ^ 2 + y 2 ^ 2) + (w 0 ^ 2 + w 1 ^ 2 + w 2 ^ 2)) :=
            mul_le_mul_of_nonneg_right hbc1 hsum0
        _ = _ := one_mul _
    have hw' : w 0 ^ 2 + w 1 ^ 2 + w 2 ^ 2 < 4 * c₁ := by rw [← hwn]; exact hw
    have hD0 : 0 ≤ y 0 ^ 2 + y 1 ^ 2 + y 2 ^ 2 := by positivity
    have hexp : (-2 * y 0) * (-2 * y 0 + β * χ * w 0) + (-2 * y 1) * (-2 * y 1 + β * χ * w 1) +
        (-2 * y 2) * (-2 * y 2 + β * χ * w 2) + (2 * y 3) * (2 * y 3 + β * χ * 0) +
        (2 * y 4) * (2 * y 4 + β * χ * 0) =
        4 * (y 0 ^ 2 + y 1 ^ 2 + y 2 ^ 2) + 4 * (y 3 ^ 2 + y 4 ^ 2) -
          β * χ * (2 * (y 0 * w 0 + y 1 * w 1 + y 2 * w 2)) := by ring
    rw [hexp]
    linarith

end Close6LvModel

section Close6LvKappa

/-- The descending displacement of the nudged ascending circle:
`κ(t) = e^{-2t} ∫₀ᵗ e^{2s} β(η e^{4s}) ds`, the solution of `κ' = -2κ + β(η e^{4t})`, `κ 0 = 0`. -/
def close6LvKappa (β : ℝ → ℝ) (η t : ℝ) : ℝ :=
  Real.exp (-2 * t) * ∫ s in (0 : ℝ)..t, Real.exp (2 * s) * β (η * Real.exp (4 * s))

lemma close6Lv_continuous_kappaIntegrand {β : ℝ → ℝ} (hβ : Continuous β) (η : ℝ) :
    Continuous (fun s : ℝ => Real.exp (2 * s) * β (η * Real.exp (4 * s))) :=
  (Real.continuous_exp.comp (continuous_const.mul continuous_id)).mul
    (hβ.comp (continuous_const.mul (Real.continuous_exp.comp (continuous_const.mul continuous_id))))

theorem close6Lv_kappa_hasDerivAt {β : ℝ → ℝ} (hβ : Continuous β) (η t : ℝ) :
    HasDerivAt (close6LvKappa β η)
      (-2 * close6LvKappa β η t + β (η * Real.exp (4 * t))) t := by
  have hI : HasDerivAt (fun u : ℝ => ∫ s in (0 : ℝ)..u, Real.exp (2 * s) * β (η * Real.exp (4 * s)))
      (Real.exp (2 * t) * β (η * Real.exp (4 * t))) t :=
    ((close6Lv_continuous_kappaIntegrand hβ η).integral_hasStrictDerivAt 0 t).hasDerivAt
  have hE : HasDerivAt (fun u : ℝ => Real.exp (-2 * u)) (-2 * Real.exp (-2 * t)) t := by
    have hl : HasDerivAt (fun u : ℝ => -2 * u) (-2) t := by
      simpa using (hasDerivAt_id' t).const_mul (-2 : ℝ)
    have h2 : HasDerivAt (fun u : ℝ => Real.exp (-2 * u)) (Real.exp (-2 * t) * -2) t :=
      (Real.hasDerivAt_exp (-2 * t)).comp t hl
    convert h2 using 1
    ring
  have hprod := hE.mul hI
  unfold close6LvKappa
  convert hprod using 1
  have hcancel : Real.exp (-2 * t) * Real.exp (2 * t) = 1 := by
    rw [← Real.exp_add]; simp
  calc -2 * (Real.exp (-2 * t) * ∫ s in (0 : ℝ)..t, Real.exp (2 * s) * β (η * Real.exp (4 * s))) +
        β (η * Real.exp (4 * t))
      = -2 * (Real.exp (-2 * t) * ∫ s in (0 : ℝ)..t, Real.exp (2 * s) * β (η * Real.exp (4 * s))) +
        (Real.exp (-2 * t) * Real.exp (2 * t)) * β (η * Real.exp (4 * t)) := by rw [hcancel, one_mul]
    _ = _ := by ring

/-- `κ` vanishes for nonpositive times when the profile vanishes below `η`. -/
theorem close6Lv_kappa_eq_zero_of_nonpos {β : ℝ → ℝ} {η : ℝ} (hη : 0 < η)
    (hβz : ∀ s ≤ η, β s = 0) {t : ℝ} (ht : t ≤ 0) : close6LvKappa β η t = 0 := by
  unfold close6LvKappa
  have hzero : ∫ s in (0 : ℝ)..t, Real.exp (2 * s) * β (η * Real.exp (4 * s)) = 0 := by
    rw [intervalIntegral.integral_symm]
    have h0 : ∫ s in t..(0 : ℝ), Real.exp (2 * s) * β (η * Real.exp (4 * s)) = 0 := by
      have : ∀ s ∈ Set.uIcc t 0, Real.exp (2 * s) * β (η * Real.exp (4 * s)) = 0 := by
        intro s hs
        rw [Set.uIcc_of_le ht] at hs
        have hle : η * Real.exp (4 * s) ≤ η := by
          have : Real.exp (4 * s) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith [hs.2])
          nlinarith
        rw [hβz _ hle, mul_zero]
      rw [intervalIntegral.integral_congr this]
      simp
    rw [h0, neg_zero]
  rw [hzero, mul_zero]

/-- `0 ≤ κ ≤ 1/2`. -/
theorem close6Lv_kappa_mem {β : ℝ → ℝ} (hβc : Continuous β) {η : ℝ} (hη : 0 < η)
    (hβ0 : ∀ s, 0 ≤ β s) (hβ1 : ∀ s, β s ≤ 1) (hβz : ∀ s ≤ η, β s = 0) (t : ℝ) :
    0 ≤ close6LvKappa β η t ∧ close6LvKappa β η t ≤ 1 / 2 := by
  rcases le_or_gt t 0 with ht | ht
  · rw [close6Lv_kappa_eq_zero_of_nonpos hη hβz ht]; norm_num
  · have hint : IntervalIntegrable (fun s : ℝ => Real.exp (2 * s) * β (η * Real.exp (4 * s)))
        MeasureTheory.volume 0 t :=
      (close6Lv_continuous_kappaIntegrand hβc η).intervalIntegrable 0 t
    have hint2 : IntervalIntegrable (fun s : ℝ => Real.exp (2 * s)) MeasureTheory.volume 0 t :=
      (Real.continuous_exp.comp (continuous_const.mul continuous_id)).intervalIntegrable 0 t
    have hnn : 0 ≤ ∫ s in (0 : ℝ)..t, Real.exp (2 * s) * β (η * Real.exp (4 * s)) :=
      intervalIntegral.integral_nonneg ht.le (fun s _ => mul_nonneg (Real.exp_pos _).le (hβ0 _))
    have hle : ∫ s in (0 : ℝ)..t, Real.exp (2 * s) * β (η * Real.exp (4 * s)) ≤
        ∫ s in (0 : ℝ)..t, Real.exp (2 * s) :=
      intervalIntegral.integral_mono_on ht.le hint hint2 (fun s _ => by
        have := hβ1 (η * Real.exp (4 * s))
        nlinarith [Real.exp_pos (2 * s)])
    have hval : ∫ s in (0 : ℝ)..t, Real.exp (2 * s) = (Real.exp (2 * t) - 1) / 2 := by
      have hd : ∀ x ∈ Set.uIcc (0 : ℝ) t,
          HasDerivAt (fun s : ℝ => Real.exp (2 * s) / 2) (Real.exp (2 * x)) x := by
        intro x _
        have hl : HasDerivAt (fun s : ℝ => 2 * s) 2 x := by
          simpa using (hasDerivAt_id' x).const_mul (2 : ℝ)
        have h2 : HasDerivAt (fun s : ℝ => Real.exp (2 * s)) (Real.exp (2 * x) * 2) x :=
          (Real.hasDerivAt_exp (2 * x)).comp x hl
        have := h2.div_const 2
        convert this using 1
        ring
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd hint2]
      simp
      ring
    unfold close6LvKappa
    refine ⟨mul_nonneg (Real.exp_pos _).le hnn, ?_⟩
    have hprod : Real.exp (-2 * t) * Real.exp (2 * t) = 1 := by rw [← Real.exp_add]; simp
    calc Real.exp (-2 * t) * ∫ s in (0 : ℝ)..t, Real.exp (2 * s) * β (η * Real.exp (4 * s))
        ≤ Real.exp (-2 * t) * ((Real.exp (2 * t) - 1) / 2) := by
          rw [← hval]; exact mul_le_mul_of_nonneg_left hle (Real.exp_pos _).le
      _ = (1 - Real.exp (-2 * t)) / 2 := by
          have : Real.exp (-2 * t) * Real.exp (2 * t) = 1 := hprod
          linear_combination this / 2
      _ ≤ 1 / 2 := by linarith [Real.exp_pos (-2 * t)]

/-- Beyond the support of the profile, `κ` decays exactly like the linear model. -/
theorem close6Lv_kappa_after {β : ℝ → ℝ} (hβc : Continuous β) {η T : ℝ}
    (hβT : ∀ s ≥ T, β (η * Real.exp (4 * s)) = 0) {t : ℝ} (ht : T ≤ t) :
    close6LvKappa β η t = close6LvKappa β η T * Real.exp (-2 * (t - T)) := by
  unfold close6LvKappa
  have hsplit : ∫ s in (0 : ℝ)..t, Real.exp (2 * s) * β (η * Real.exp (4 * s)) =
      (∫ s in (0 : ℝ)..T, Real.exp (2 * s) * β (η * Real.exp (4 * s))) +
        ∫ s in T..t, Real.exp (2 * s) * β (η * Real.exp (4 * s)) :=
    (intervalIntegral.integral_add_adjacent_intervals
      ((close6Lv_continuous_kappaIntegrand hβc η).intervalIntegrable 0 T)
      ((close6Lv_continuous_kappaIntegrand hβc η).intervalIntegrable T t)).symm
  have htail : ∫ s in T..t, Real.exp (2 * s) * β (η * Real.exp (4 * s)) = 0 := by
    have : ∀ s ∈ Set.uIcc T t, Real.exp (2 * s) * β (η * Real.exp (4 * s)) = 0 := by
      intro s hs
      rw [Set.uIcc_of_le ht] at hs
      rw [hβT s hs.1, mul_zero]
    rw [intervalIntegral.integral_congr this]; simp
  rw [hsplit, htail, add_zero]
  have : Real.exp (-2 * t) = Real.exp (-2 * T) * Real.exp (-2 * (t - T)) := by
    rw [← Real.exp_add]; ring_nf
  rw [this]; ring

/-- Positivity of the displacement once the profile has been crossed. -/
theorem close6Lv_kappa_pos {β : ℝ → ℝ} (hβc : Continuous β) (hβ0 : ∀ s, 0 ≤ β s)
    {η a b T : ℝ} (ha : 0 ≤ a) (hab : a < b) (hbT : b ≤ T)
    (hβ1 : ∀ s ∈ Set.Icc a b, β (η * Real.exp (4 * s)) = 1) :
    0 < close6LvKappa β η T := by
  unfold close6LvKappa
  refine mul_pos (Real.exp_pos _) ?_
  have hcont := close6Lv_continuous_kappaIntegrand hβc η
  have h1 : ∫ s in (0 : ℝ)..T, Real.exp (2 * s) * β (η * Real.exp (4 * s)) =
      (∫ s in (0 : ℝ)..a, Real.exp (2 * s) * β (η * Real.exp (4 * s))) +
      ((∫ s in a..b, Real.exp (2 * s) * β (η * Real.exp (4 * s))) +
        ∫ s in b..T, Real.exp (2 * s) * β (η * Real.exp (4 * s))) := by
    rw [intervalIntegral.integral_add_adjacent_intervals (hcont.intervalIntegrable a b)
        (hcont.intervalIntegrable b T),
      intervalIntegral.integral_add_adjacent_intervals (hcont.intervalIntegrable 0 a)
        (hcont.intervalIntegrable a T)]
  have h0a : 0 ≤ ∫ s in (0 : ℝ)..a, Real.exp (2 * s) * β (η * Real.exp (4 * s)) :=
    intervalIntegral.integral_nonneg ha (fun s _ => mul_nonneg (Real.exp_pos _).le (hβ0 _))
  have hbT' : 0 ≤ ∫ s in b..T, Real.exp (2 * s) * β (η * Real.exp (4 * s)) :=
    intervalIntegral.integral_nonneg hbT (fun s _ => mul_nonneg (Real.exp_pos _).le (hβ0 _))
  have hab' : 0 < ∫ s in a..b, Real.exp (2 * s) * β (η * Real.exp (4 * s)) := by
    apply intervalIntegral.intervalIntegral_pos_of_pos_on (hcont.intervalIntegrable a b) _ hab
    intro s hs
    rw [hβ1 s ⟨hs.1.le, hs.2.le⟩, mul_one]
    exact Real.exp_pos _
  linarith

end Close6LvKappa

section Close6LvCurve

/-- The nudged local ascending circle in chart coordinates. -/
def close6LvNudgeCurve (κ : ℝ → ℝ) (η θ : ℝ) (w : Euc 5) (t : ℝ) : Euc 5 :=
  mkEuc5 (κ t * w 0) (κ t * w 1) (κ t * w 2)
    (Real.sqrt η * Real.exp (2 * t) * Real.cos θ) (Real.sqrt η * Real.exp (2 * t) * Real.sin θ)

private lemma close6Lv_hasDerivAt_mkEuc5 {f₀ f₁ f₂ f₃ f₄ : ℝ → ℝ} {d₀ d₁ d₂ d₃ d₄ t : ℝ}
    (h₀ : HasDerivAt f₀ d₀ t) (h₁ : HasDerivAt f₁ d₁ t) (h₂ : HasDerivAt f₂ d₂ t)
    (h₃ : HasDerivAt f₃ d₃ t) (h₄ : HasDerivAt f₄ d₄ t) :
    HasDerivAt (fun s => mkEuc5 (f₀ s) (f₁ s) (f₂ s) (f₃ s) (f₄ s)) (mkEuc5 d₀ d₁ d₂ d₃ d₄) t := by
  let toEuc : (Fin 5 → ℝ) ≃L[ℝ] Euc 5 :=
    (WithLp.linearEquiv 2 ℝ (Fin 5 → ℝ)).symm.toContinuousLinearEquiv
  have hpi : HasDerivAt (fun s => ![f₀ s, f₁ s, f₂ s, f₃ s, f₄ s]) ![d₀, d₁, d₂, d₃, d₄] t := by
    rw [hasDerivAt_pi]; intro i; fin_cases i
    · exact h₀
    · exact h₁
    · exact h₂
    · exact h₃
    · exact h₄
  exact toEuc.hasFDerivAt.comp_hasDerivAt t hpi

lemma close6Lv_nudgeCurve_A2 (κ : ℝ → ℝ) {η : ℝ} (hη : 0 ≤ η) (θ : ℝ) (w : Euc 5) (t : ℝ) :
    close6LvA2 (close6LvNudgeCurve κ η θ w t) = η * Real.exp (4 * t) := by
  unfold close6LvA2 close6LvNudgeCurve
  simp only [mkEuc5_three, mkEuc5_four]
  have hs : Real.sqrt η ^ 2 = η := Real.sq_sqrt hη
  have he : Real.exp (2 * t) ^ 2 = Real.exp (4 * t) := by
    rw [← Real.exp_nat_mul]; ring_nf
  have hcs := Real.cos_sq_add_sin_sq θ
  calc (Real.sqrt η * Real.exp (2 * t) * Real.cos θ) ^ 2 + (Real.sqrt η * Real.exp (2 * t) * Real.sin θ) ^ 2
      = Real.sqrt η ^ 2 * Real.exp (2 * t) ^ 2 * (Real.cos θ ^ 2 + Real.sin θ ^ 2) := by ring
    _ = η * Real.exp (4 * t) := by rw [hs, he, hcs, mul_one]

lemma close6Lv_nudgeCurve_D2 (κ : ℝ → ℝ) (η θ : ℝ) {w : Euc 5} (hw3 : w 3 = 0) (hw4 : w 4 = 0)
    (t : ℝ) : close6LvD2 (close6LvNudgeCurve κ η θ w t) = κ t ^ 2 * ‖w‖ ^ 2 := by
  unfold close6LvD2 close6LvNudgeCurve
  simp only [mkEuc5_zero, mkEuc5_one, mkEuc5_two]
  rw [norm_sq_euc5, hw3, hw4]; ring

/-- **The nudged ascending circle solves the nudged model ODE.** -/
theorem close6Lv_nudgeCurve_hasDerivAt {c₁ c₂ σ : ℝ} (h : c₁ < c₂) (hσ : 0 < σ)
    {η : ℝ} (hη : 0 < η) (hηc : η ≤ c₁) {w : Euc 5} (hw3 : w 3 = 0) (hw4 : w 4 = 0)
    (hwσ : ‖w‖ ≤ σ) (θ t : ℝ) :
    HasDerivAt (close6LvNudgeCurve (close6LvKappa (close6LvShellBump h) η) η θ w)
      (morseGrad2 3 (close6LvNudgeCurve (close6LvKappa (close6LvShellBump h) η) η θ w t) +
        close6LvNudge h hσ w (close6LvNudgeCurve (close6LvKappa (close6LvShellBump h) η) η θ w t)) t := by
  have hβc : Continuous (⇑(close6LvShellBump h)) := (close6LvShellBump h).continuous
  have hβz : ∀ s ≤ η, (⇑(close6LvShellBump h)) s = 0 := fun s hs =>
    close6LvShellBump_eq_zero_of_le h (hs.trans hηc)
  have hκ := close6Lv_kappa_mem hβc hη (fun s => (close6LvShellBump h).nonneg)
    (fun s => (close6LvShellBump h).le_one) hβz t
  have hdκ := close6Lv_kappa_hasDerivAt hβc η t
  set K := close6LvKappa (⇑(close6LvShellBump h)) η with hK
  set γ := close6LvNudgeCurve K η θ w with hγ
  have hcore : close6LvCoreBump hσ (close6LvD2 (γ t)) = 1 := by
    rw [hγ, close6Lv_nudgeCurve_D2 K η θ hw3 hw4 t]
    apply close6LvCoreBump_one hσ (by positivity)
    have hk2 : K t ^ 2 ≤ 1 / 4 := by nlinarith [hκ.1, hκ.2]
    have hw2 : ‖w‖ ^ 2 ≤ σ ^ 2 := by
      have := norm_nonneg w
      nlinarith
    nlinarith [sq_nonneg ‖w‖]
  have hshell : close6LvShellBump h (close6LvA2 (γ t)) =
      close6LvShellBump h (η * Real.exp (4 * t)) := by
    rw [hγ, close6Lv_nudgeCurve_A2 K hη.le θ w t]
  have hnudge : close6LvNudge h hσ w (γ t) = (close6LvShellBump h (η * Real.exp (4 * t))) • w := by
    unfold close6LvNudge
    rw [hshell, hcore, mul_one]
  have hgrad : morseGrad2 3 (γ t) = mkEuc5 (-2 * (K t * w 0)) (-2 * (K t * w 1)) (-2 * (K t * w 2))
      (2 * (Real.sqrt η * Real.exp (2 * t) * Real.cos θ))
      (2 * (Real.sqrt η * Real.exp (2 * t) * Real.sin θ)) := by
    rw [close6Lv_morseGrad2_three_apply]; rfl
  have hexpd : HasDerivAt (fun s : ℝ => Real.exp (2 * s)) (2 * Real.exp (2 * t)) t := by
    have hl : HasDerivAt (fun s : ℝ => 2 * s) 2 t := by
      simpa using (hasDerivAt_id' t).const_mul (2 : ℝ)
    have h2 : HasDerivAt (fun s : ℝ => Real.exp (2 * s)) (Real.exp (2 * t) * 2) t :=
      (Real.hasDerivAt_exp (2 * t)).comp t hl
    convert h2 using 1
    ring
  have hA3 : HasDerivAt (fun s => Real.sqrt η * Real.exp (2 * s) * Real.cos θ)
      (2 * (Real.sqrt η * Real.exp (2 * t) * Real.cos θ)) t := by
    have := (hexpd.const_mul (Real.sqrt η)).mul_const (Real.cos θ)
    convert this using 1; ring
  have hA4 : HasDerivAt (fun s => Real.sqrt η * Real.exp (2 * s) * Real.sin θ)
      (2 * (Real.sqrt η * Real.exp (2 * t) * Real.sin θ)) t := by
    have := (hexpd.const_mul (Real.sqrt η)).mul_const (Real.sin θ)
    convert this using 1; ring
  have htot := close6Lv_hasDerivAt_mkEuc5 (hdκ.mul_const (w 0)) (hdκ.mul_const (w 1))
    (hdκ.mul_const (w 2)) hA3 hA4
  rw [hnudge, hgrad]
  convert htot using 1
  · funext s; rfl
  apply euc5_ext <;>
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, mkEuc5_zero, mkEuc5_one, mkEuc5_two,
      mkEuc5_three, mkEuc5_four, hw3, hw4] <;> ring

end Close6LvCurve


section Close6LvInvariant

/-- The descending block as a point of `Euc 3`. -/
def close6LvDvec (y : Euc 5) : Euc 3 := WithLp.toLp 2 ![y 0, y 1, y 2]

/-- The flow invariant `√|A|² • D` of the index-three linear model. -/
def close6LvPi (y : Euc 5) : Euc 3 := Real.sqrt (close6LvA2 y) • close6LvDvec y

lemma close6LvDvec_apply (y : Euc 5) (i : Fin 3) : close6LvDvec y i = ![y 0, y 1, y 2] i := rfl

lemma close6Lv_contDiff_Dvec : ContDiff ℝ ∞ close6LvDvec := by
  let L : Euc 5 →ₗ[ℝ] Euc 3 :=
    { toFun := close6LvDvec
      map_add' := fun u v => by ext i; fin_cases i <;> rfl
      map_smul' := fun c u => by ext i; fin_cases i <;> rfl }
  exact (LinearMap.toContinuousLinearMap L).contDiff

lemma close6Lv_contDiffOn_Pi :
    ContDiffOn ℝ ∞ close6LvPi {y : Euc 5 | 0 < close6LvA2 y} := by
  intro y hy
  refine ContDiffAt.contDiffWithinAt ?_
  have hsq : ContDiffAt ℝ ∞ (fun z : Euc 5 => Real.sqrt (close6LvA2 z)) y :=
    (Real.contDiffAt_sqrt (ne_of_gt hy)).comp y close6Lv_contDiff_A2.contDiffAt
  exact hsq.smul close6Lv_contDiff_Dvec.contDiffAt

/-- Along the index-three linear model, `√|A|² • D` is constant. -/
theorem close6Lv_Pi_const_of_linear {g : ℝ → Euc 5} {a b : ℝ} (hab : a ≤ b)
    (hd : ∀ t ∈ Set.Icc a b, HasDerivAt g (morseGrad2 3 (g t)) t) :
    close6LvPi (g b) = close6LvPi (g a) := by
  -- each coordinate times the matching exponential is constant
  have hcoord : ∀ i : Fin 5, ∀ c : ℝ, (∀ t ∈ Set.Icc a b, HasDerivAt (fun s => g s i) (c * g t i) t) →
      g b i * Real.exp (-c * b) = g a i * Real.exp (-c * a) := by
    intro i c hdi
    let h : ℝ → ℝ := fun t => g t i * Real.exp (-c * t)
    have hderiv : ∀ t ∈ Set.Icc a b, HasDerivAt h 0 t := by
      intro t ht
      have he : HasDerivAt (fun s : ℝ => Real.exp (-c * s)) (Real.exp (-c * t) * -c) t := by
        have hl : HasDerivAt (fun s : ℝ => -c * s) (-c) t := by
          simpa using (hasDerivAt_id' t).const_mul (-c)
        exact (Real.hasDerivAt_exp (-c * t)).comp t hl
      have := (hdi t ht).mul he
      convert this using 1
      ring
    have hcont : ContinuousOn h (Set.Icc a b) := fun t ht => (hderiv t ht).continuousAt.continuousWithinAt
    have := constant_of_has_deriv_right_zero hcont (fun t ht =>
      (hderiv t (Set.Ico_subset_Icc_self ht)).hasDerivWithinAt) b ⟨hab, le_rfl⟩
    exact this
  have hgi : ∀ i : Fin 5, ∀ t ∈ Set.Icc a b,
      HasDerivAt (fun s => g s i) (morseGrad2 3 (g t) i) t := fun i t ht =>
    ((EuclideanSpace.proj (𝕜 := ℝ) i : Euc 5 →L[ℝ] ℝ).hasFDerivAt.comp_hasDerivAt t (hd t ht))
  have hneg : ∀ i : Fin 5, i.1 < 3 → g b i * Real.exp (2 * b) = g a i * Real.exp (2 * a) := by
    intro i hi
    have := hcoord i (-2) (fun t ht => by
      have h1 := hgi i t ht
      have hm : morseGrad2 3 (g t) i = -2 * g t i := by
        simp [morseGrad2, morseGradVec, hi, PiLp.smul_apply, smul_eq_mul]
      rwa [hm] at h1)
    simpa using this
  have hpos : ∀ i : Fin 5, 3 ≤ i.1 → g b i * Real.exp (-2 * b) = g a i * Real.exp (-2 * a) := by
    intro i hi
    have := hcoord i 2 (fun t ht => by
      have h1 := hgi i t ht
      have hm : morseGrad2 3 (g t) i = 2 * g t i := by
        simp [morseGrad2, morseGradVec, not_lt.mpr hi, PiLp.smul_apply, smul_eq_mul]
      rwa [hm] at h1)
    simpa using this
  set E := Real.exp (2 * (b - a)) with hE
  have hEpos : 0 < E := Real.exp_pos _
  have hexp1 : Real.exp (2 * b) = Real.exp (2 * a) * E := by rw [hE, ← Real.exp_add]; ring_nf
  have hexp2 : Real.exp (-2 * a) = Real.exp (-2 * b) * E := by rw [hE, ← Real.exp_add]; ring_nf
  have hD : ∀ i : Fin 5, i.1 < 3 → g b i * E = g a i := by
    intro i hi
    have h1 := hneg i hi
    rw [hexp1] at h1
    have h2 : Real.exp (2 * a) ≠ 0 := (Real.exp_pos _).ne'
    have : (g b i * E - g a i) * Real.exp (2 * a) = 0 := by linear_combination h1
    rcases mul_eq_zero.mp this with h | h
    · linarith
    · exact absurd h h2
  have hA : ∀ i : Fin 5, 3 ≤ i.1 → g b i = g a i * E := by
    intro i hi
    have h1 := hpos i hi
    rw [hexp2] at h1
    have h2 : Real.exp (-2 * b) ≠ 0 := (Real.exp_pos _).ne'
    have : (g b i - g a i * E) * Real.exp (-2 * b) = 0 := by linear_combination h1
    rcases mul_eq_zero.mp this with h | h
    · linarith
    · exact absurd h h2
  have hA2 : close6LvA2 (g b) = close6LvA2 (g a) * E ^ 2 := by
    unfold close6LvA2
    rw [hA 3 (by norm_num), hA 4 (by norm_num)]; ring
  have hsqrt : Real.sqrt (close6LvA2 (g b)) = Real.sqrt (close6LvA2 (g a)) * E := by
    rw [hA2, Real.sqrt_mul (close6LvA2_nonneg _), Real.sqrt_sq hEpos.le]
  unfold close6LvPi
  rw [hsqrt]
  ext i
  fin_cases i
  · simp [close6LvDvec, PiLp.smul_apply, smul_eq_mul, ← hD 0 (by norm_num)]; ring
  · simp [close6LvDvec, PiLp.smul_apply, smul_eq_mul, ← hD 1 (by norm_num)]; ring
  · simp [close6LvDvec, PiLp.smul_apply, smul_eq_mul, ← hD 2 (by norm_num)]; ring

/-- On the nudged circle beyond the shell the invariant is `K • w_D`, with `K` independent of
`θ` and of `t`. -/
theorem close6Lv_nudgeCurve_Pi {c₁ c₂ : ℝ} (h : c₁ < c₂) {η : ℝ} (hη : 0 < η)
    {w : Euc 5} {T t : ℝ} (hT : ∀ s ≥ T, close6LvShellBump h (η * Real.exp (4 * s)) = 0)
    (hTt : T ≤ t) (θ : ℝ) :
    close6LvPi (close6LvNudgeCurve (close6LvKappa (close6LvShellBump h) η) η θ w t) =
      (Real.sqrt η * Real.exp (2 * T) * close6LvKappa (close6LvShellBump h) η T) •
        close6LvDvec w := by
  have hκt := close6Lv_kappa_after (close6LvShellBump h).continuous hT hTt
  unfold close6LvPi
  rw [close6Lv_nudgeCurve_A2 _ hη.le θ w t]
  have hs : Real.sqrt (η * Real.exp (4 * t)) = Real.sqrt η * Real.exp (2 * t) := by
    rw [Real.sqrt_mul hη.le, show Real.exp (4 * t) = Real.exp (2 * t) ^ 2 by
      rw [← Real.exp_nat_mul]; ring_nf, Real.sqrt_sq (Real.exp_pos _).le]
  rw [hs]
  have hexp : Real.exp (2 * t) * Real.exp (-2 * (t - T)) = Real.exp (2 * T) := by
    rw [← Real.exp_add]; ring_nf
  have heq : Real.exp (-(2 * (t - T))) = Real.exp (-2 * (t - T)) := by ring_nf
  ext i
  fin_cases i
  · simp [close6LvDvec, close6LvNudgeCurve, PiLp.smul_apply, smul_eq_mul, hκt]
    rw [heq]
    linear_combination (Real.sqrt η * close6LvKappa (close6LvShellBump h) η T * w 0) * hexp
  · simp [close6LvDvec, close6LvNudgeCurve, PiLp.smul_apply, smul_eq_mul, hκt]
    rw [heq]
    linear_combination (Real.sqrt η * close6LvKappa (close6LvShellBump h) η T * w 1) * hexp
  · simp [close6LvDvec, close6LvNudgeCurve, PiLp.smul_apply, smul_eq_mul, hκt]
    rw [heq]
    linear_combination (Real.sqrt η * close6LvKappa (close6LvShellBump h) η T * w 2) * hexp

end Close6LvInvariant

end Poincare4DModern.Outer

#print axioms Poincare4DModern.Outer.close6Lv_nudged_inner_pos
#print axioms Poincare4DModern.Outer.close6Lv_nudgeCurve_hasDerivAt
#print axioms Poincare4DModern.Outer.close6Lv_kappa_pos
#print axioms Poincare4DModern.Outer.close6Lv_Pi_const_of_linear
#print axioms Poincare4DModern.Outer.close6Lv_nudgeCurve_Pi
