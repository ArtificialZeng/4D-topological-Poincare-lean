/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Poincare4DModern.Core.SmoothGropeSurgeryAndKirby13_2

/-!
# Path Alpha `V3B` Explicit 1D Bump & U-Turn Wall Profiles (`SwFPatch_01B1a`)
(`BKKPR15_16Stage4_SwarmP1AF3_SwFPatch_01B1a_BumpAndProfiles1D`)

Compact (`<25 KB`), pure-`SmoothGropeSurgeryAndKirby13_2` 1D building blocks for the zero-ODE
4D 2-wall finger replacement (`SwFPatch_01B1b` / `SwFPatch_01B1c`):
- `swFPatchBump1D`: even `C^∞` plateau bump (`1` on `|x| ≤ a`, `0` on `|x| ≥ b`).
- `swFPatchHPos` & `swFPatchH`: even `C^∞` radial push profile (`4 δ` on plateau, exact linear
  `2 δ ∓ 8 s₀ (t ∓ 1/8)` on `[±1/8 - Δ, ±1/8 + Δ]`, `0` outside `1/8 + 3 Δ / 2`).
- `swFPatchPsiFlat` & `swFPatchG`: odd monotone `C^∞` `n₁`-profile (`±s₀` on `[±1/8 - Δ, ±1/8 + Δ]`,
  `8 s₀ t` outside `[±1/8 - 2 Δ, ±1/8 + 2 Δ]`, strictly positive derivative outside the two walls).

All declarations depend strictly on `[propext, Classical.choice, Quot.sound]`.
-/

set_option autoImplicit false
set_option linter.unusedVariables true
set_option maxHeartbeats 1200000
set_option maxRecDepth 4096

noncomputable section

namespace Poincare4DModern.Core

open Set Metric Topology Function Filter
open Poincare4DModern.DiffTop
open scoped Manifold ContDiff Classical

section Profiles1D

lemma swFPatch_contDiff_deriv {f : ℝ → ℝ} (hf : ContDiff ℝ ∞ f) : ContDiff ℝ ∞ (deriv f) := by
  rw [contDiff_infty]; intro n
  have h1 : ContDiff ℝ ((n : ℕ∞) + 1) f := hf.of_le (WithTop.coe_le_coe.mpr le_top)
  exact (contDiff_succ_iff_deriv.mp h1).2.2

/-- Smooth 1D even bump equal to `1` for `|x| ≤ a` and `0` for `|x| ≥ b` (`0 < a < b`). -/
def swFPatchBump1D (a b x : ℝ) : ℝ :=
  1 - Real.smoothTransition ((x ^ 2 - a ^ 2) / (b ^ 2 - a ^ 2))

lemma swFPatchBump1D_contDiff (a b : ℝ) : ContDiff ℝ ∞ (swFPatchBump1D a b) :=
  contDiff_const.sub (Real.smoothTransition.contDiff.comp
    (((contDiff_id.pow 2).sub contDiff_const).div_const _))

lemma swFPatchBump1D_bounds (a b x : ℝ) : 0 ≤ swFPatchBump1D a b x ∧ swFPatchBump1D a b x ≤ 1 := by
  unfold swFPatchBump1D
  exact ⟨by linarith [Real.smoothTransition.le_one ((x ^ 2 - a ^ 2) / (b ^ 2 - a ^ 2))],
    by linarith [Real.smoothTransition.nonneg ((x ^ 2 - a ^ 2) / (b ^ 2 - a ^ 2))]⟩

lemma swFPatchBump1D_one {a b x : ℝ} (ha : 0 ≤ a) (hab : a < b) (hx : |x| ≤ a) :
    swFPatchBump1D a b x = 1 := by
  unfold swFPatchBump1D
  have hden : 0 < b ^ 2 - a ^ 2 := by nlinarith
  have hle : (x ^ 2 - a ^ 2) / (b ^ 2 - a ^ 2) ≤ 0 :=
    div_nonpos_of_nonpos_of_nonneg (by rw [← sq_abs]; nlinarith [abs_nonneg x]) hden.le
  rw [Real.smoothTransition.zero_of_nonpos hle, sub_zero]

lemma swFPatchBump1D_zero {a b x : ℝ} (ha : 0 ≤ a) (hab : a < b) (hx : b ≤ |x|) :
    swFPatchBump1D a b x = 0 := by
  unfold swFPatchBump1D
  have hden : 0 < b ^ 2 - a ^ 2 := by nlinarith
  have hx2 : b ^ 2 ≤ x ^ 2 := by rw [← sq_abs x]; nlinarith [abs_nonneg x]
  have hge : 1 ≤ (x ^ 2 - a ^ 2) / (b ^ 2 - a ^ 2) := (one_le_div hden).mpr (by linarith)
  rw [Real.smoothTransition.one_of_one_le hge, sub_self]

/-- Smooth 1D positive-side radial bump `h_pos(t)` transitioning from `4 δ` (`t ≤ 1/8 - 3Δ/2`)
through exact linear wall `2 δ - 8 s_0 (t - 1/8)` (`t ∈ [1/8 - Δ, 1/8 + Δ]`) to `0` (`t ≥ 1/8 + 3Δ/2`). -/
def swFPatchHPos (s₀ δ t : ℝ) : ℝ :=
  let Δ := δ / (8 * s₀)
  let φL := Real.smoothTransition ((t - (1 / 8 - 3 * Δ / 2)) / (Δ / 2))
  let φR := Real.smoothTransition (((1 / 8 + 3 * Δ / 2) - t) / (Δ / 2))
  (1 - φL) * (4 * δ) + φL * (φR * (2 * δ - 8 * s₀ * (t - 1 / 8)))

/-- Even globally `C^∞` radial push height `h(t) = h_pos(t) + h_pos(-t) - 4 δ`. -/
def swFPatchH (s₀ δ t : ℝ) : ℝ :=
  swFPatchHPos s₀ δ t + swFPatchHPos s₀ δ (-t) - 4 * δ

/-- Smooth 1D flat-top bump around `t = 1/8`: `1` on `[1/8 - Δ, 1/8 + Δ]`, `0` outside `(1/8 - 2Δ, 1/8 + 2Δ)`. -/
def swFPatchPsiFlat (s₀ δ t : ℝ) : ℝ :=
  let Δ := δ / (8 * s₀)
  Real.smoothTransition ((t - (1 / 8 - 2 * Δ)) / Δ) *
    Real.smoothTransition (((1 / 8 + 2 * Δ) - t) / Δ)

/-- Odd globally `C^∞` non-decreasing `n₁`-profile: `g(t) = ±s₀` on `[±1/8 - Δ, ±1/8 + Δ]`,
`g(t) = 8 s₀ t` outside `[±1/8 - 2Δ, ±1/8 + 2Δ]`, and `deriv g t > 0` strictly outside `[±1/8 - Δ, ±1/8 + Δ]`! -/
def swFPatchG (s₀ δ t : ℝ) : ℝ :=
  8 * s₀ * t - 8 * s₀ * swFPatchPsiFlat s₀ δ t * (t - 1 / 8) -
    8 * s₀ * swFPatchPsiFlat s₀ δ (-t) * (t + 1 / 8)

lemma swFPatchHPos_contDiff (s₀ δ : ℝ) : ContDiff ℝ ∞ (swFPatchHPos s₀ δ) := by
  unfold swFPatchHPos
  have hL : ContDiff ℝ ∞ (fun t : ℝ => Real.smoothTransition ((t - (1 / 8 - 3 * (δ / (8 * s₀)) / 2)) / (δ / (8 * s₀) / 2))) :=
    Real.smoothTransition.contDiff.comp ((contDiff_id.sub contDiff_const).div_const _)
  have hR : ContDiff ℝ ∞ (fun t : ℝ => Real.smoothTransition (((1 / 8 + 3 * (δ / (8 * s₀)) / 2) - t) / (δ / (8 * s₀) / 2))) :=
    Real.smoothTransition.contDiff.comp ((contDiff_const.sub contDiff_id).div_const _)
  have hLin : ContDiff ℝ ∞ (fun t : ℝ => 2 * δ - 8 * s₀ * (t - 1 / 8)) :=
    contDiff_const.sub (contDiff_const.mul (contDiff_id.sub contDiff_const))
  exact ((contDiff_const.sub hL).mul contDiff_const).add (hL.mul (hR.mul hLin))

lemma swFPatchH_contDiff (s₀ δ : ℝ) : ContDiff ℝ ∞ (swFPatchH s₀ δ) :=
  ((swFPatchHPos_contDiff s₀ δ).add ((swFPatchHPos_contDiff s₀ δ).comp contDiff_neg)).sub contDiff_const

lemma swFPatchPsiFlat_contDiff (s₀ δ : ℝ) : ContDiff ℝ ∞ (swFPatchPsiFlat s₀ δ) := by
  unfold swFPatchPsiFlat
  exact (Real.smoothTransition.contDiff.comp ((contDiff_id.sub contDiff_const).div_const _)).mul
    (Real.smoothTransition.contDiff.comp ((contDiff_const.sub contDiff_id).div_const _))

lemma swFPatchG_contDiff (s₀ δ : ℝ) : ContDiff ℝ ∞ (swFPatchG s₀ δ) := by
  unfold swFPatchG
  exact ((contDiff_const.mul contDiff_id).sub
    ((contDiff_const.mul (swFPatchPsiFlat_contDiff s₀ δ)).mul (contDiff_id.sub contDiff_const))).sub
    ((contDiff_const.mul ((swFPatchPsiFlat_contDiff s₀ δ).comp contDiff_neg)).mul (contDiff_id.add contDiff_const))

lemma swFPatchHPos_le_left {s₀ δ t : ℝ} (hs : 0 < s₀) (hδ : 0 < δ)
    (ht : t ≤ 1 / 8 - 3 * (δ / (8 * s₀)) / 2) :
    swFPatchHPos s₀ δ t = 4 * δ := by
  dsimp only [swFPatchHPos]
  have hΔ : 0 < δ / (8 * s₀) := div_pos hδ (by linarith)
  have hle : (t - (1 / 8 - 3 * (δ / (8 * s₀)) / 2)) / (δ / (8 * s₀) / 2) ≤ 0 :=
    div_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith)
  rw [Real.smoothTransition.zero_of_nonpos hle]; ring

lemma swFPatchHPos_ge_right {s₀ δ t : ℝ} (hs : 0 < s₀) (hδ : 0 < δ)
    (ht : 1 / 8 + 3 * (δ / (8 * s₀)) / 2 ≤ t) :
    swFPatchHPos s₀ δ t = 0 := by
  dsimp only [swFPatchHPos]
  have hΔ : 0 < δ / (8 * s₀) := div_pos hδ (by linarith)
  have hL : 1 ≤ (t - (1 / 8 - 3 * (δ / (8 * s₀)) / 2)) / (δ / (8 * s₀) / 2) :=
    (one_le_div (by linarith)).mpr (by linarith)
  have hR : ((1 / 8 + 3 * (δ / (8 * s₀)) / 2) - t) / (δ / (8 * s₀) / 2) ≤ 0 :=
    div_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith)
  rw [Real.smoothTransition.one_of_one_le hL, Real.smoothTransition.zero_of_nonpos hR]; ring

lemma swFPatchHPos_wall {s₀ δ t : ℝ} (hs : 0 < s₀) (hδ : 0 < δ)
    (h1 : 1 / 8 - δ / (8 * s₀) ≤ t) (h2 : t ≤ 1 / 8 + δ / (8 * s₀)) :
    swFPatchHPos s₀ δ t = 2 * δ - 8 * s₀ * (t - 1 / 8) := by
  dsimp only [swFPatchHPos]
  have hΔ : 0 < δ / (8 * s₀) := div_pos hδ (by linarith)
  have hL : 1 ≤ (t - (1 / 8 - 3 * (δ / (8 * s₀)) / 2)) / (δ / (8 * s₀) / 2) :=
    (one_le_div (by linarith)).mpr (by linarith)
  have hR : 1 ≤ ((1 / 8 + 3 * (δ / (8 * s₀)) / 2) - t) / (δ / (8 * s₀) / 2) :=
    (one_le_div (by linarith)).mpr (by linarith)
  rw [Real.smoothTransition.one_of_one_le hL, Real.smoothTransition.one_of_one_le hR]; ring

lemma swFPatchH_properties {s₀ δ : ℝ} (hs : 0 < s₀) (hδ : 0 < δ) (hδs : δ < s₀ / 64) :
    let Δ := δ / (8 * s₀)
    (∀ t, 0 ≤ swFPatchH s₀ δ t ∧ swFPatchH s₀ δ t ≤ 4 * δ) ∧
    (∀ t, |t| ≤ 1 / 8 - 3 * Δ / 2 → swFPatchH s₀ δ t = 4 * δ) ∧
    (∀ t, 1 / 8 + 3 * Δ / 2 ≤ |t| → swFPatchH s₀ δ t = 0) ∧
    (∀ t, |t - 1 / 8| ≤ Δ → swFPatchH s₀ δ t = 2 * δ - 8 * s₀ * (t - 1 / 8)) ∧
    (∀ t, |t + 1 / 8| ≤ Δ → swFPatchH s₀ δ t = 2 * δ + 8 * s₀ * (t + 1 / 8)) ∧
    (∀ t, |t| ≤ 1 / 8 - Δ → 3 * δ ≤ swFPatchH s₀ δ t) ∧
    (∀ t, 1 / 8 + Δ ≤ |t| → swFPatchH s₀ δ t ≤ δ) := by
  intro Δ
  have hΔ0 : 0 < Δ := div_pos hδ (by linarith)
  have hΔ_small : 2 * Δ < 1 / 256 := by
    dsimp only [Δ]; rw [show 2 * (δ / (8 * s₀)) = δ / (4 * s₀) by ring, div_lt_iff₀ (by linarith)]
    linarith
  have hH_nonneg (t : ℝ) (ht : 0 ≤ t) : swFPatchH s₀ δ t = swFPatchHPos s₀ δ t := by
    unfold swFPatchH
    rw [swFPatchHPos_le_left hs hδ (by linarith : -t ≤ 1 / 8 - 3 * Δ / 2)]
    ring
  have hH_even (t : ℝ) : swFPatchH s₀ δ (-t) = swFPatchH s₀ δ t := by
    unfold swFPatchH; rw [neg_neg]; ring
  have hHPos_bounds (t : ℝ) : 0 ≤ swFPatchHPos s₀ δ t ∧ swFPatchHPos s₀ δ t ≤ 4 * δ := by
    by_cases h1 : t ≤ 1 / 8 - 3 * Δ / 2
    · rw [swFPatchHPos_le_left hs hδ h1]; exact ⟨by linarith, le_rfl⟩
    · by_cases h2 : 1 / 8 + 3 * Δ / 2 ≤ t
      · rw [swFPatchHPos_ge_right hs hδ h2]; exact ⟨le_rfl, by linarith⟩
      · push Not at h1 h2
        change 0 ≤ (1 - Real.smoothTransition ((t - (1 / 8 - 3 * Δ / 2)) / (Δ / 2))) * (4 * δ) +
            Real.smoothTransition ((t - (1 / 8 - 3 * Δ / 2)) / (Δ / 2)) *
              (Real.smoothTransition (((1 / 8 + 3 * Δ / 2) - t) / (Δ / 2)) * (2 * δ - 8 * s₀ * (t - 1 / 8))) ∧
          (1 - Real.smoothTransition ((t - (1 / 8 - 3 * Δ / 2)) / (Δ / 2))) * (4 * δ) +
            Real.smoothTransition ((t - (1 / 8 - 3 * Δ / 2)) / (Δ / 2)) *
              (Real.smoothTransition (((1 / 8 + 3 * Δ / 2) - t) / (Δ / 2)) * (2 * δ - 8 * s₀ * (t - 1 / 8))) ≤ 4 * δ
        have hLin_bounds : (1 / 2 : ℝ) * δ ≤ 2 * δ - 8 * s₀ * (t - 1 / 8) ∧
            2 * δ - 8 * s₀ * (t - 1 / 8) ≤ (7 / 2 : ℝ) * δ := by
          have h8Δ : 8 * s₀ * Δ = δ := mul_div_cancel₀ δ (by linarith)
          constructor <;> nlinarith
        have hL0 := Real.smoothTransition.nonneg ((t - (1 / 8 - 3 * Δ / 2)) / (Δ / 2))
        have hL1 := Real.smoothTransition.le_one ((t - (1 / 8 - 3 * Δ / 2)) / (Δ / 2))
        have hR0 := Real.smoothTransition.nonneg (((1 / 8 + 3 * Δ / 2) - t) / (Δ / 2))
        have hR1 := Real.smoothTransition.le_one (((1 / 8 + 3 * Δ / 2) - t) / (Δ / 2))
        have hprod : 0 ≤ Real.smoothTransition (((1 / 8 + 3 * Δ / 2) - t) / (Δ / 2)) *
              (2 * δ - 8 * s₀ * (t - 1 / 8)) ∧
            Real.smoothTransition (((1 / 8 + 3 * Δ / 2) - t) / (Δ / 2)) *
              (2 * δ - 8 * s₀ * (t - 1 / 8)) ≤ 4 * δ := ⟨by nlinarith, by nlinarith⟩
        exact ⟨by nlinarith, by nlinarith⟩
  have hPos_ge3 (t : ℝ) (_ht0 : 0 ≤ t) (ht1 : t ≤ 1 / 8 - Δ) : 3 * δ ≤ swFPatchHPos s₀ δ t := by
    by_cases h1 : t ≤ 1 / 8 - 3 * Δ / 2
    · rw [swFPatchHPos_le_left hs hδ h1]; linarith
    · push Not at h1
      change 3 * δ ≤ (1 - Real.smoothTransition ((t - (1 / 8 - 3 * Δ / 2)) / (Δ / 2))) * (4 * δ) +
        Real.smoothTransition ((t - (1 / 8 - 3 * Δ / 2)) / (Δ / 2)) *
          (Real.smoothTransition (((1 / 8 + 3 * Δ / 2) - t) / (Δ / 2)) * (2 * δ - 8 * s₀ * (t - 1 / 8)))
      have hR1 : 1 ≤ ((1 / 8 + 3 * Δ / 2) - t) / (Δ / 2) := (one_le_div (by linarith)).mpr (by linarith)
      rw [Real.smoothTransition.one_of_one_le hR1, one_mul]
      have h8Δ : 8 * s₀ * Δ = δ := mul_div_cancel₀ δ (by linarith)
      have hLin : 3 * δ ≤ 2 * δ - 8 * s₀ * (t - 1 / 8) := by nlinarith
      have hL0 := Real.smoothTransition.nonneg ((t - (1 / 8 - 3 * Δ / 2)) / (Δ / 2))
      have hL1 := Real.smoothTransition.le_one ((t - (1 / 8 - 3 * Δ / 2)) / (Δ / 2))
      nlinarith
  have hPos_le1 (t : ℝ) (ht1 : 1 / 8 + Δ ≤ t) : swFPatchHPos s₀ δ t ≤ δ := by
    by_cases h2 : 1 / 8 + 3 * Δ / 2 ≤ t
    · rw [swFPatchHPos_ge_right hs hδ h2]; linarith
    · push Not at h2
      change (1 - Real.smoothTransition ((t - (1 / 8 - 3 * Δ / 2)) / (Δ / 2))) * (4 * δ) +
        Real.smoothTransition ((t - (1 / 8 - 3 * Δ / 2)) / (Δ / 2)) *
          (Real.smoothTransition (((1 / 8 + 3 * Δ / 2) - t) / (Δ / 2)) * (2 * δ - 8 * s₀ * (t - 1 / 8))) ≤ δ
      have hL1 : 1 ≤ (t - (1 / 8 - 3 * Δ / 2)) / (Δ / 2) := (one_le_div (by linarith)).mpr (by linarith)
      rw [Real.smoothTransition.one_of_one_le hL1]
      have h8Δ : 8 * s₀ * Δ = δ := mul_div_cancel₀ δ (by linarith)
      have hLin_hi : 2 * δ - 8 * s₀ * (t - 1 / 8) ≤ δ := by nlinarith
      have hLin_lo : 0 ≤ 2 * δ - 8 * s₀ * (t - 1 / 8) := by nlinarith
      have hR0 := Real.smoothTransition.nonneg (((1 / 8 + 3 * Δ / 2) - t) / (Δ / 2))
      have hR1 := Real.smoothTransition.le_one (((1 / 8 + 3 * Δ / 2) - t) / (Δ / 2))
      nlinarith
  refine ⟨fun t => ?_, fun t ht => ?_, fun t ht => ?_, fun t ht => ?_, fun t ht => ?_, fun t ht => ?_, fun t ht => ?_⟩
  · by_cases ht : 0 ≤ t
    · rw [hH_nonneg t ht]; exact hHPos_bounds t
    · rw [← hH_even t, hH_nonneg (-t) (by linarith)]; exact hHPos_bounds (-t)
  · rcases abs_le.mp ht with ⟨hlo, hhi⟩
    unfold swFPatchH
    rw [swFPatchHPos_le_left hs hδ hhi, swFPatchHPos_le_left hs hδ (by linarith)]; ring
  · by_cases ht0 : 0 ≤ t
    · rw [hH_nonneg t ht0, swFPatchHPos_ge_right hs hδ (by rwa [abs_of_nonneg ht0] at ht)]
    · rw [← hH_even t, hH_nonneg (-t) (by linarith),
        swFPatchHPos_ge_right hs hδ (by rwa [abs_of_neg (lt_of_not_ge ht0)] at ht)]
  · rcases abs_le.mp ht with ⟨hlo, hhi⟩
    rw [hH_nonneg t (by linarith), swFPatchHPos_wall hs hδ (by linarith) (by linarith)]
  · rcases abs_le.mp ht with ⟨hlo, hhi⟩
    rw [← hH_even t, hH_nonneg (-t) (by linarith), swFPatchHPos_wall hs hδ (by linarith) (by linarith)]
    ring
  · by_cases ht0 : 0 ≤ t
    · rw [hH_nonneg t ht0]; exact hPos_ge3 t ht0 (by rwa [abs_of_nonneg ht0] at ht)
    · rw [← hH_even t, hH_nonneg (-t) (by linarith)]
      exact hPos_ge3 (-t) (by linarith) (by rwa [abs_of_neg (lt_of_not_ge ht0)] at ht)
  · by_cases ht0 : 0 ≤ t
    · rw [hH_nonneg t ht0]; exact hPos_le1 t (by rwa [abs_of_nonneg ht0] at ht)
    · rw [← hH_even t, hH_nonneg (-t) (by linarith)]
      exact hPos_le1 (-t) (by rwa [abs_of_neg (lt_of_not_ge ht0)] at ht)

lemma swFPatchG_properties {s₀ δ : ℝ} (hs : 0 < s₀) (hδ : 0 < δ) (hδs : δ < s₀ / 64) :
    let Δ := δ / (8 * s₀)
    (∀ t, |t - 1 / 8| ≤ Δ → swFPatchG s₀ δ t = s₀) ∧
    (∀ t, |t + 1 / 8| ≤ Δ → swFPatchG s₀ δ t = -s₀) ∧
    (∀ t, |t - 1 / 8| ≥ 2 * Δ → |t + 1 / 8| ≥ 2 * Δ → swFPatchG s₀ δ t = 8 * s₀ * t) ∧
    (∀ t, 0 ≤ deriv (swFPatchG s₀ δ) t) ∧
    (∀ t, Δ < |t - 1 / 8| → Δ < |t + 1 / 8| → 0 < deriv (swFPatchG s₀ δ) t) ∧
    (∀ t, swFPatchG s₀ δ t = 0 ↔ t = 0) ∧
    (∀ t, |t| ≤ 1 / 4 → |swFPatchG s₀ δ t| ≤ 2 * s₀) := by
  intro Δ
  have hΔ0 : 0 < Δ := div_pos hδ (by linarith)
  have hΔ_small : 2 * Δ < 1 / 256 := by
    dsimp only [Δ]; rw [show 2 * (δ / (8 * s₀)) = δ / (4 * s₀) by ring, div_lt_iff₀ (by linarith)]
    linarith
  have hPsi_bounds (x : ℝ) : 0 ≤ swFPatchPsiFlat s₀ δ x ∧ swFPatchPsiFlat s₀ δ x ≤ 1 := by
    change 0 ≤ Real.smoothTransition ((x - (1 / 8 - 2 * Δ)) / Δ) *
        Real.smoothTransition (((1 / 8 + 2 * Δ) - x) / Δ) ∧
      Real.smoothTransition ((x - (1 / 8 - 2 * Δ)) / Δ) *
        Real.smoothTransition (((1 / 8 + 2 * Δ) - x) / Δ) ≤ 1
    have h1 := Real.smoothTransition.nonneg ((x - (1 / 8 - 2 * Δ)) / Δ)
    have h2 := Real.smoothTransition.le_one ((x - (1 / 8 - 2 * Δ)) / Δ)
    have h3 := Real.smoothTransition.nonneg (((1 / 8 + 2 * Δ) - x) / Δ)
    have h4 := Real.smoothTransition.le_one (((1 / 8 + 2 * Δ) - x) / Δ)
    exact ⟨mul_nonneg h1 h3, by nlinarith⟩
  have hPsi_one {x : ℝ} (hx : |x - 1 / 8| ≤ Δ) : swFPatchPsiFlat s₀ δ x = 1 := by
    rcases abs_le.mp hx with ⟨hlo, hhi⟩
    change Real.smoothTransition ((x - (1 / 8 - 2 * Δ)) / Δ) *
      Real.smoothTransition (((1 / 8 + 2 * Δ) - x) / Δ) = 1
    rw [Real.smoothTransition.one_of_one_le ((one_le_div hΔ0).mpr (by linarith)),
      Real.smoothTransition.one_of_one_le ((one_le_div hΔ0).mpr (by linarith)), mul_one]
  have hPsi_zero {x : ℝ} (hx : 2 * Δ ≤ |x - 1 / 8|) : swFPatchPsiFlat s₀ δ x = 0 := by
    change Real.smoothTransition ((x - (1 / 8 - 2 * Δ)) / Δ) *
      Real.smoothTransition (((1 / 8 + 2 * Δ) - x) / Δ) = 0
    rcases le_or_gt (1 / 8 : ℝ) x with hge | hlt
    · rw [abs_of_nonneg (by linarith)] at hx
      have hR : Real.smoothTransition (((1 / 8 + 2 * Δ) - x) / Δ) = 0 :=
        Real.smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg (by linarith) hΔ0.le)
      rw [hR, mul_zero]
    · rw [abs_of_neg (by linarith)] at hx
      have hL : Real.smoothTransition ((x - (1 / 8 - 2 * Δ)) / Δ) = 0 :=
        Real.smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg (by linarith) hΔ0.le)
      rw [hL, zero_mul]
  have hPsi_lt_one {x : ℝ} (hx : Δ < |x - 1 / 8|) : swFPatchPsiFlat s₀ δ x < 1 := by
    change Real.smoothTransition ((x - (1 / 8 - 2 * Δ)) / Δ) *
      Real.smoothTransition (((1 / 8 + 2 * Δ) - x) / Δ) < 1
    have h1 := Real.smoothTransition.nonneg ((x - (1 / 8 - 2 * Δ)) / Δ)
    have h2 := Real.smoothTransition.le_one ((x - (1 / 8 - 2 * Δ)) / Δ)
    have h3 := Real.smoothTransition.nonneg (((1 / 8 + 2 * Δ) - x) / Δ)
    have h4 := Real.smoothTransition.le_one (((1 / 8 + 2 * Δ) - x) / Δ)
    rcases le_or_gt (1 / 8 : ℝ) x with hge | hlt
    · rw [abs_of_nonneg (by linarith)] at hx
      have hlt1 : ((1 / 8 + 2 * Δ) - x) / Δ < 1 := (div_lt_one hΔ0).mpr (by linarith)
      have hst : Real.smoothTransition (((1 / 8 + 2 * Δ) - x) / Δ) < 1 :=
        Real.smoothTransition.lt_one_of_lt_one hlt1
      nlinarith
    · rw [abs_of_neg (by linarith)] at hx
      have hlt1 : (x - (1 / 8 - 2 * Δ)) / Δ < 1 := (div_lt_one hΔ0).mpr (by linarith)
      have hst : Real.smoothTransition ((x - (1 / 8 - 2 * Δ)) / Δ) < 1 :=
        Real.smoothTransition.lt_one_of_lt_one hlt1
      nlinarith
  have hPsi_deriv_sign (x : ℝ) : 0 ≤ -(deriv (swFPatchPsiFlat s₀ δ) x * (x - 1 / 8)) := by
    by_cases hfar : 2 * Δ ≤ |x - 1 / 8|
    · have hmin : IsMinOn (swFPatchPsiFlat s₀ δ) Set.univ x := fun y _ => by
        rw [hPsi_zero hfar]; exact (hPsi_bounds y).1
      rw [(hmin.isLocalMin Filter.univ_mem).deriv_eq_zero, zero_mul, neg_zero]
    · push Not at hfar
      rcases le_or_gt (1 / 8 : ℝ) x with hge | hlt
      · have hev : swFPatchPsiFlat s₀ δ =ᶠ[𝓝 x] fun y =>
            Real.smoothTransition (((1 / 8 + 2 * Δ) - y) / Δ) := by
          have hopen : IsOpen {y : ℝ | 1 / 8 - Δ < y} := isOpen_lt continuous_const continuous_id
          filter_upwards [hopen.mem_nhds (by linarith : 1 / 8 - Δ < x)] with y hy
          change Real.smoothTransition ((y - (1 / 8 - 2 * Δ)) / Δ) *
            Real.smoothTransition (((1 / 8 + 2 * Δ) - y) / Δ) = _
          have hL : Real.smoothTransition ((y - (1 / 8 - 2 * Δ)) / Δ) = 1 :=
            Real.smoothTransition.one_of_one_le ((one_le_div hΔ0).mpr (by linarith))
          rw [hL, one_mul]
        rw [hev.deriv_eq]
        have hmono : Antitone (fun y : ℝ => Real.smoothTransition (((1 / 8 + 2 * Δ) - y) / Δ)) :=
          fun a b hab => Real.smoothTransition.monotone (div_le_div_of_nonneg_right (by linarith) hΔ0.le)
        have hle0 : deriv (fun y : ℝ => Real.smoothTransition (((1 / 8 + 2 * Δ) - y) / Δ)) x ≤ 0 := by
          have hcd : ContDiff ℝ (1 : ℕ∞) (fun y : ℝ => Real.smoothTransition (((1 / 8 + 2 * Δ) - y) / Δ)) :=
            (Real.smoothTransition.contDiff (n := (1 : ℕ∞))).comp ((contDiff_const.sub contDiff_id).div_const Δ)
          have hd := (hcd.differentiable (by simp) x).hasDerivAt
          have hlim := (hasDerivAt_iff_tendsto_slope_zero.mp hd).mono_left
            (nhdsWithin_mono (0 : ℝ) (show Set.Ioi (0 : ℝ) ⊆ ({0} : Set ℝ)ᶜ from fun a ha => ne_of_gt ha))
          exact le_of_tendsto hlim (Filter.eventually_of_mem self_mem_nhdsWithin fun h (hh : 0 < h) => by
            simpa [smul_eq_mul, div_eq_inv_mul] using
              div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr (hmono (by linarith : x ≤ x + h))) hh.le)
        nlinarith
      · have hev : swFPatchPsiFlat s₀ δ =ᶠ[𝓝 x] fun y =>
            Real.smoothTransition ((y - (1 / 8 - 2 * Δ)) / Δ) := by
          have hopen : IsOpen {y : ℝ | y < 1 / 8 + Δ} := isOpen_lt continuous_id continuous_const
          filter_upwards [hopen.mem_nhds (by linarith : x < 1 / 8 + Δ)] with y hy
          change Real.smoothTransition ((y - (1 / 8 - 2 * Δ)) / Δ) *
            Real.smoothTransition (((1 / 8 + 2 * Δ) - y) / Δ) = _
          have hR : Real.smoothTransition (((1 / 8 + 2 * Δ) - y) / Δ) = 1 :=
            Real.smoothTransition.one_of_one_le ((one_le_div hΔ0).mpr (by linarith))
          rw [hR, mul_one]
        rw [hev.deriv_eq]
        have hmono : Monotone (fun y : ℝ => Real.smoothTransition ((y - (1 / 8 - 2 * Δ)) / Δ)) :=
          fun a b hab => Real.smoothTransition.monotone (div_le_div_of_nonneg_right (by linarith) hΔ0.le)
        have hge0 : 0 ≤ deriv (fun y : ℝ => Real.smoothTransition ((y - (1 / 8 - 2 * Δ)) / Δ)) x := by
          have hcd : ContDiff ℝ (1 : ℕ∞) (fun y : ℝ => Real.smoothTransition ((y - (1 / 8 - 2 * Δ)) / Δ)) :=
            (Real.smoothTransition.contDiff (n := (1 : ℕ∞))).comp ((contDiff_id.sub contDiff_const).div_const Δ)
          have hd := (hcd.differentiable (by simp) x).hasDerivAt
          have hlim := (hasDerivAt_iff_tendsto_slope_zero.mp hd).mono_left
            (nhdsWithin_mono (0 : ℝ) (show Set.Ioi (0 : ℝ) ⊆ ({0} : Set ℝ)ᶜ from fun a ha => ne_of_gt ha))
          exact ge_of_tendsto hlim (Filter.eventually_of_mem self_mem_nhdsWithin fun h (hh : 0 < h) => by
            simpa [smul_eq_mul, div_eq_inv_mul] using
              div_nonneg (sub_nonneg.mpr (hmono (by linarith : x ≤ x + h))) hh.le)
        nlinarith
  have hG_deriv (t : ℝ) :
      deriv (swFPatchG s₀ δ) t =
        8 * s₀ * (1 - swFPatchPsiFlat s₀ δ t - swFPatchPsiFlat s₀ δ (-t)) -
        8 * s₀ * deriv (swFPatchPsiFlat s₀ δ) t * (t - 1 / 8) +
        8 * s₀ * deriv (swFPatchPsiFlat s₀ δ) (-t) * (t + 1 / 8) := by
    have hp1 : HasDerivAt (swFPatchPsiFlat s₀ δ) (deriv (swFPatchPsiFlat s₀ δ) t) t :=
      ((swFPatchPsiFlat_contDiff s₀ δ).differentiable (by simp) t).hasDerivAt
    have hp2 : HasDerivAt (fun x => swFPatchPsiFlat s₀ δ (-x)) (-(deriv (swFPatchPsiFlat s₀ δ) (-t))) t := by
      have h := (((swFPatchPsiFlat_contDiff s₀ δ).differentiable (by simp) (-t)).hasDerivAt).comp t (hasDerivAt_neg t)
      rw [show deriv (swFPatchPsiFlat s₀ δ) (-t) * (-1) = -(deriv (swFPatchPsiFlat s₀ δ) (-t)) by ring] at h
      exact h
    have hd1 : HasDerivAt (fun x => 8 * s₀ * x) (8 * s₀) t := by
      have h := (hasDerivAt_id t).const_mul (8 * s₀)
      rwa [mul_one] at h
    have hd2 : HasDerivAt (fun x => 8 * s₀ * swFPatchPsiFlat s₀ δ x * (x - 1 / 8))
        (8 * s₀ * deriv (swFPatchPsiFlat s₀ δ) t * (t - 1 / 8) + 8 * s₀ * swFPatchPsiFlat s₀ δ t) t := by
      have h := (hp1.const_mul (8 * s₀)).mul ((hasDerivAt_id t).sub_const (1 / 8 : ℝ))
      dsimp only [id_eq] at h
      rw [show 8 * s₀ * deriv (swFPatchPsiFlat s₀ δ) t * (t - 1 / 8) + 8 * s₀ * swFPatchPsiFlat s₀ δ t * 1 =
          8 * s₀ * deriv (swFPatchPsiFlat s₀ δ) t * (t - 1 / 8) + 8 * s₀ * swFPatchPsiFlat s₀ δ t by ring] at h
      exact h
    have hd3 : HasDerivAt (fun x => 8 * s₀ * swFPatchPsiFlat s₀ δ (-x) * (x + 1 / 8))
        (-(8 * s₀ * deriv (swFPatchPsiFlat s₀ δ) (-t) * (t + 1 / 8)) + 8 * s₀ * swFPatchPsiFlat s₀ δ (-t)) t := by
      have h := (hp2.const_mul (8 * s₀)).mul ((hasDerivAt_id t).add_const (1 / 8 : ℝ))
      dsimp only [id_eq] at h
      rw [show 8 * s₀ * -(deriv (swFPatchPsiFlat s₀ δ) (-t)) * (t + 1 / 8) +
          8 * s₀ * swFPatchPsiFlat s₀ δ (-t) * 1 =
          -(8 * s₀ * deriv (swFPatchPsiFlat s₀ δ) (-t) * (t + 1 / 8)) + 8 * s₀ * swFPatchPsiFlat s₀ δ (-t) by ring] at h
      exact h
    have hall : HasDerivAt (swFPatchG s₀ δ)
        (8 * s₀ - (8 * s₀ * deriv (swFPatchPsiFlat s₀ δ) t * (t - 1 / 8) + 8 * s₀ * swFPatchPsiFlat s₀ δ t) -
          (-(8 * s₀ * deriv (swFPatchPsiFlat s₀ δ) (-t) * (t + 1 / 8)) + 8 * s₀ * swFPatchPsiFlat s₀ δ (-t))) t :=
      (hd1.sub hd2).sub hd3
    rw [hall.deriv]; ring
  have hPsi_disj (t : ℝ) : swFPatchPsiFlat s₀ δ t = 0 ∨ swFPatchPsiFlat s₀ δ (-t) = 0 := by
    rcases le_or_gt 0 t with ht | ht
    · right; apply hPsi_zero
      rw [show -t - 1 / 8 = -(t + 1 / 8) by ring, abs_neg, abs_of_pos (by linarith)]; linarith
    · left; apply hPsi_zero
      rw [show t - 1 / 8 = -(1 / 8 - t) by ring, abs_neg, abs_of_pos (by linarith)]; linarith
  have hDeriv_nn (t : ℝ) : 0 ≤ deriv (swFPatchG s₀ δ) t := by
    rw [hG_deriv t]
    have h1 := hPsi_deriv_sign t
    have h2 := hPsi_deriv_sign (-t)
    have h2' : 0 ≤ deriv (swFPatchPsiFlat s₀ δ) (-t) * (t + 1 / 8) := by
      have hEq : -((deriv (swFPatchPsiFlat s₀ δ) (-t)) * (-t - 1 / 8)) =
          deriv (swFPatchPsiFlat s₀ δ) (-t) * (t + 1 / 8) := by ring
      linarith
    have hsum_le1 : swFPatchPsiFlat s₀ δ t + swFPatchPsiFlat s₀ δ (-t) ≤ 1 := by
      rcases hPsi_disj t with h | h
      · rw [h, zero_add]; exact (hPsi_bounds (-t)).2
      · rw [h, add_zero]; exact (hPsi_bounds t).2
    nlinarith
  have hDeriv_pos (t : ℝ) (h1 : Δ < |t - 1 / 8|) (h2 : Δ < |t + 1 / 8|) : 0 < deriv (swFPatchG s₀ δ) t := by
    rw [hG_deriv t]
    have hs1 := hPsi_deriv_sign t
    have hs2 := hPsi_deriv_sign (-t)
    have hs2' : 0 ≤ deriv (swFPatchPsiFlat s₀ δ) (-t) * (t + 1 / 8) := by
      have hEq : -((deriv (swFPatchPsiFlat s₀ δ) (-t)) * (-t - 1 / 8)) =
          deriv (swFPatchPsiFlat s₀ δ) (-t) * (t + 1 / 8) := by ring
      linarith
    have hsum_lt1 : swFPatchPsiFlat s₀ δ t + swFPatchPsiFlat s₀ δ (-t) < 1 := by
      rcases hPsi_disj t with h | h
      · rw [h, zero_add]
        exact hPsi_lt_one (by rw [show -t - 1 / 8 = -(t + 1 / 8) by ring, abs_neg]; exact h2)
      · rw [h, add_zero]; exact hPsi_lt_one h1
    nlinarith
  have hG_mono : Monotone (swFPatchG s₀ δ) :=
    monotone_of_deriv_nonneg ((swFPatchG_contDiff s₀ δ).differentiable (by simp)) hDeriv_nn
  have hG_zero : swFPatchG s₀ δ 0 = 0 := by
    unfold swFPatchG
    rw [neg_zero, hPsi_zero (by rw [zero_sub, abs_neg, abs_of_pos (by norm_num)]; linarith)]
    ring
  have hG_eq_zero (t : ℝ) : swFPatchG s₀ δ t = 0 ↔ t = 0 := by
    constructor
    · intro h0
      by_contra hne
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · let c := max t (-(1 / 16 : ℝ))
        have hcle : swFPatchG s₀ δ c = 8 * s₀ * c := by
          have hc0 : c < 0 := max_lt hlt (by norm_num)
          have hc_ge : -(1 / 16 : ℝ) ≤ c := le_max_right _ _
          unfold swFPatchG
          rw [hPsi_zero (by rw [abs_of_neg (by linarith)]; linarith),
            hPsi_zero (by rw [show -c - 1 / 8 = -(c + 1 / 8) by ring, abs_neg, abs_of_pos (by linarith)]; linarith)]
          ring
        have hmon := hG_mono (le_max_left t (-(1 / 16 : ℝ)))
        rw [h0, hcle] at hmon
        have hc0 : c < 0 := max_lt hlt (by norm_num)
        nlinarith
      · let c := min t (1 / 16 : ℝ)
        have hcle : swFPatchG s₀ δ c = 8 * s₀ * c := by
          have hc0 : 0 < c := lt_min hgt (by norm_num)
          have hc_le : c ≤ 1 / 16 := min_le_right _ _
          unfold swFPatchG
          rw [hPsi_zero (by rw [abs_of_neg (by linarith)]; linarith),
            hPsi_zero (by rw [show -c - 1 / 8 = -(c + 1 / 8) by ring, abs_neg, abs_of_pos (by linarith)]; linarith)]
          ring
        have hmon := hG_mono (min_le_left t (1 / 16 : ℝ))
        rw [h0, hcle] at hmon
        have hc0 : 0 < c := lt_min hgt (by norm_num)
        nlinarith
    · rintro rfl; exact hG_zero
  refine ⟨?_, ?_, ?_, hDeriv_nn, hDeriv_pos, hG_eq_zero, ?_⟩
  · intro t ht
    unfold swFPatchG
    rw [hPsi_one ht, hPsi_zero (by
      have h1 := (abs_le.mp ht).1
      rw [show -t - 1 / 8 = -(t + 1 / 8) by ring, abs_neg, abs_of_pos (by linarith)]; linarith)]
    ring
  · intro t ht
    unfold swFPatchG
    have ht' : |-t - 1 / 8| ≤ Δ := by rw [show -t - 1 / 8 = -(t + 1 / 8) by ring, abs_neg]; exact ht
    rw [hPsi_one ht', hPsi_zero (by
      have h2 := (abs_le.mp ht).2
      rw [abs_of_neg (by linarith)]; linarith)]
    ring
  · intro t h1 h2
    unfold swFPatchG
    rw [hPsi_zero h1, hPsi_zero (by rw [show -t - 1 / 8 = -(t + 1 / 8) by ring, abs_neg]; exact h2)]
    ring
  · intro t ht
    have hq_pos : swFPatchG s₀ δ (1 / 4) = 2 * s₀ := by
      unfold swFPatchG
      rw [hPsi_zero (by rw [abs_of_pos (by norm_num)]; linarith),
        hPsi_zero (by rw [show -(1 / 4 : ℝ) - 1 / 8 = -(3 / 8) by ring, abs_neg, abs_of_pos (by norm_num)]; linarith)]
      ring
    have hq_neg : swFPatchG s₀ δ (-(1 / 4)) = -(2 * s₀) := by
      unfold swFPatchG
      rw [hPsi_zero (by rw [show -(1 / 4 : ℝ) - 1 / 8 = -(3 / 8) by ring, abs_neg, abs_of_pos (by norm_num)]; linarith),
        hPsi_zero (by rw [show -(-(1 / 4 : ℝ)) - 1 / 8 = 1 / 8 by ring, abs_of_pos (by norm_num)]; linarith)]
      ring
    rcases abs_le.mp ht with ⟨hlo, hhi⟩
    exact abs_le.mpr ⟨hq_neg ▸ hG_mono hlo, hq_pos ▸ hG_mono hhi⟩

/-- Closed-interval derivative of `swFPatchH` on the positive wall `[1/8 - Δ, 1/8 + Δ]`. -/
lemma swFPatch_deriv_H_posWall {s₀ δ : ℝ} (hs : 0 < s₀) (hδ : 0 < δ) (hδs : δ < s₀ / 64) :
    ∀ t, |t - 1 / 8| ≤ δ / (8 * s₀) → deriv (swFPatchH s₀ δ) t = -(8 * s₀) := by
  set Δ := δ / (8 * s₀)
  have hΔ0 : 0 < Δ := div_pos hδ (by linarith)
  have hH := swFPatchH_properties hs hδ hδs
  have hcl : IsClosed {t : ℝ | deriv (swFPatchH s₀ δ) t = -(8 * s₀)} :=
    isClosed_eq (swFPatch_contDiff_deriv (swFPatchH_contDiff s₀ δ)).continuous continuous_const
  have hsub : Set.Ioo (1 / 8 - Δ) (1 / 8 + Δ) ⊆ {t : ℝ | deriv (swFPatchH s₀ δ) t = -(8 * s₀)} := by
    intro t ht
    change deriv (swFPatchH s₀ δ) t = -(8 * s₀)
    have hev : swFPatchH s₀ δ =ᶠ[𝓝 t] fun x => 2 * δ - 8 * s₀ * (x - 1 / 8) :=
      Filter.eventually_of_mem (isOpen_Ioo.mem_nhds ht) fun x hx =>
        hH.2.2.2.1 x (abs_le.mpr ⟨by linarith [hx.1], by linarith [hx.2]⟩)
    rw [hev.deriv_eq]
    have hd : HasDerivAt (fun x : ℝ => 2 * δ - 8 * s₀ * (x - 1 / 8)) (-(8 * s₀)) t := by
      have h := (hasDerivAt_const t (2 * δ)).sub (((hasDerivAt_id t).sub_const (1 / 8 : ℝ)).const_mul (8 * s₀))
      rw [show (0 : ℝ) - 8 * s₀ * 1 = -(8 * s₀) by ring] at h; exact h
    exact hd.deriv
  intro t ht
  have hmem : t ∈ closure (Set.Ioo (1 / 8 - Δ) (1 / 8 + Δ)) := by
    rw [closure_Ioo (by linarith)]; exact ⟨by linarith [(abs_le.mp ht).1], by linarith [(abs_le.mp ht).2]⟩
  exact hcl.closure_subset_iff.mpr hsub hmem

/-- Closed-interval derivative of `swFPatchH` on the negative wall `[-1/8 - Δ, -1/8 + Δ]`. -/
lemma swFPatch_deriv_H_negWall {s₀ δ : ℝ} (hs : 0 < s₀) (hδ : 0 < δ) (hδs : δ < s₀ / 64) :
    ∀ t, |t + 1 / 8| ≤ δ / (8 * s₀) → deriv (swFPatchH s₀ δ) t = 8 * s₀ := by
  set Δ := δ / (8 * s₀)
  have hΔ0 : 0 < Δ := div_pos hδ (by linarith)
  have hH := swFPatchH_properties hs hδ hδs
  have hcl : IsClosed {t : ℝ | deriv (swFPatchH s₀ δ) t = 8 * s₀} :=
    isClosed_eq (swFPatch_contDiff_deriv (swFPatchH_contDiff s₀ δ)).continuous continuous_const
  have hsub : Set.Ioo (-(1 / 8) - Δ) (-(1 / 8) + Δ) ⊆ {t : ℝ | deriv (swFPatchH s₀ δ) t = 8 * s₀} := by
    intro t ht
    change deriv (swFPatchH s₀ δ) t = 8 * s₀
    have hev : swFPatchH s₀ δ =ᶠ[𝓝 t] fun x => 2 * δ + 8 * s₀ * (x + 1 / 8) :=
      Filter.eventually_of_mem (isOpen_Ioo.mem_nhds ht) fun x hx =>
        hH.2.2.2.2.1 x (abs_le.mpr ⟨by linarith [hx.1], by linarith [hx.2]⟩)
    rw [hev.deriv_eq]
    have hd : HasDerivAt (fun x : ℝ => 2 * δ + 8 * s₀ * (x + 1 / 8)) (8 * s₀) t := by
      have h := (hasDerivAt_const t (2 * δ)).add (((hasDerivAt_id t).add_const (1 / 8 : ℝ)).const_mul (8 * s₀))
      rw [show (0 : ℝ) + 8 * s₀ * 1 = 8 * s₀ by ring] at h; exact h
    exact hd.deriv
  intro t ht
  have hmem : t ∈ closure (Set.Ioo (-(1 / 8) - Δ) (-(1 / 8) + Δ)) := by
    rw [closure_Ioo (by linarith)]; exact ⟨by linarith [(abs_le.mp ht).1], by linarith [(abs_le.mp ht).2]⟩
  exact hcl.closure_subset_iff.mpr hsub hmem

/-- Closed-interval derivative of `swFPatchG` on the positive wall `[1/8 - Δ, 1/8 + Δ]`. -/
lemma swFPatch_deriv_G_posWall {s₀ δ : ℝ} (hs : 0 < s₀) (hδ : 0 < δ) (hδs : δ < s₀ / 64) :
    ∀ t, |t - 1 / 8| ≤ δ / (8 * s₀) → deriv (swFPatchG s₀ δ) t = 0 := by
  set Δ := δ / (8 * s₀)
  have hΔ0 : 0 < Δ := div_pos hδ (by linarith)
  have hG := swFPatchG_properties hs hδ hδs
  have hcl : IsClosed {t : ℝ | deriv (swFPatchG s₀ δ) t = 0} :=
    isClosed_eq (swFPatch_contDiff_deriv (swFPatchG_contDiff s₀ δ)).continuous continuous_const
  have hsub : Set.Ioo (1 / 8 - Δ) (1 / 8 + Δ) ⊆ {t : ℝ | deriv (swFPatchG s₀ δ) t = 0} := by
    intro t ht
    change deriv (swFPatchG s₀ δ) t = 0
    have hev : swFPatchG s₀ δ =ᶠ[𝓝 t] fun _ => s₀ :=
      Filter.eventually_of_mem (isOpen_Ioo.mem_nhds ht) fun x hx =>
        hG.1 x (abs_le.mpr ⟨by linarith [hx.1], by linarith [hx.2]⟩)
    rw [hev.deriv_eq, deriv_const]
  intro t ht
  have hmem : t ∈ closure (Set.Ioo (1 / 8 - Δ) (1 / 8 + Δ)) := by
    rw [closure_Ioo (by linarith)]; exact ⟨by linarith [(abs_le.mp ht).1], by linarith [(abs_le.mp ht).2]⟩
  exact hcl.closure_subset_iff.mpr hsub hmem

/-- Closed-interval derivative of `swFPatchG` on the negative wall `[-1/8 - Δ, -1/8 + Δ]`. -/
lemma swFPatch_deriv_G_negWall {s₀ δ : ℝ} (hs : 0 < s₀) (hδ : 0 < δ) (hδs : δ < s₀ / 64) :
    ∀ t, |t + 1 / 8| ≤ δ / (8 * s₀) → deriv (swFPatchG s₀ δ) t = 0 := by
  set Δ := δ / (8 * s₀)
  have hΔ0 : 0 < Δ := div_pos hδ (by linarith)
  have hG := swFPatchG_properties hs hδ hδs
  have hcl : IsClosed {t : ℝ | deriv (swFPatchG s₀ δ) t = 0} :=
    isClosed_eq (swFPatch_contDiff_deriv (swFPatchG_contDiff s₀ δ)).continuous continuous_const
  have hsub : Set.Ioo (-(1 / 8) - Δ) (-(1 / 8) + Δ) ⊆ {t : ℝ | deriv (swFPatchG s₀ δ) t = 0} := by
    intro t ht
    change deriv (swFPatchG s₀ δ) t = 0
    have hev : swFPatchG s₀ δ =ᶠ[𝓝 t] fun _ => -s₀ :=
      Filter.eventually_of_mem (isOpen_Ioo.mem_nhds ht) fun x hx =>
        hG.2.1 x (abs_le.mpr ⟨by linarith [hx.1], by linarith [hx.2]⟩)
    rw [hev.deriv_eq, deriv_const]
  intro t ht
  have hmem : t ∈ closure (Set.Ioo (-(1 / 8) - Δ) (-(1 / 8) + Δ)) := by
    rw [closure_Ioo (by linarith)]; exact ⟨by linarith [(abs_le.mp ht).1], by linarith [(abs_le.mp ht).2]⟩
  exact hcl.closure_subset_iff.mpr hsub hmem

end Profiles1D

#print axioms swFPatchBump1D_contDiff
#print axioms swFPatchH_properties
#print axioms swFPatchG_properties
#print axioms swFPatch_deriv_H_posWall
#print axioms swFPatch_deriv_G_negWall

end Poincare4DModern.Core
