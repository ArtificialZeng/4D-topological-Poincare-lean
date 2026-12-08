/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_SwFPatch_01B1b_StretchAndPush4D

/-!
# Path Alpha `V3B` Explicit Zero-ODE 4D 2-Wall Finger Replacement (`SwFPatch_01B1c`)
(`BKKPR15_16Stage4_SwarmP1AF3_SwFPatch_01B1c_TwoWallFingerMap4D`)

Compact modular Euclidean 4D finger engine built on `SwFPatch_01B1a` + `SwFPatch_01B1b`:
Given an axis-aligned pre-wall affine saucer
`S_0(ξ, v) = ![1 - 4 * δ + ε_v * v 1, a_w * ξ 0, σ_0 * ε_v * v 0, a_n * ξ 1]`
on `ClosedD2 × ClosedD2`, constructs a globally `C^∞` map `S_finger : Euc4 → Euc4` that is
everywhere regular on `ClosedD2 × ClosedD2`, agrees identically with `S_0` on `{3/4 ≤ ‖ξ‖ ∧ ‖v‖ ≤ 5/4}`,
deletes the crossing against `{z 0 ≤ 1 ∧ z 1 = 0 ∧ z 3 = 0}`, stays inside the strict 4D box,
realizes the EXACT real-chart signed wall formulas on two disjoint balls `P_± = closedBall (0, ±1/8) r_patch`
for EVERY `v : ClosedD2`, guarantees `1 < |z 1|` wherever `z 0 = 1` outside `P_+ ∪ P_-`,
and maintains a full `r ≥ 1 + δ / 2` plateau on `{|ξ 0| ≤ r_patch ∧ |ξ 1| ≤ 1/16}` hosting two
disjoint flank-clear excised discs!

All declarations depend strictly on `[propext, Classical.choice, Quot.sound]`.
-/

set_option autoImplicit false
set_option linter.unusedVariables true
set_option maxHeartbeats 1600000
set_option maxRecDepth 4096

noncomputable section

namespace Poincare4DModern.Core

open Set Metric Topology Function Filter
open Poincare4DModern.DiffTop
open scoped Manifold ContDiff Classical

section TwoWallFingerMap

/-- Piecewise glued inner finger map `S_push` inside `Q`, `Stretch ∘ S0` outside `Q`. -/
def swFPatchFingerRaw (s₀ δ a_w a_n σ₀ ε_v : ℝ) (z : Euc4) : Euc4 :=
  if |z 0| < δ / (16 * s₀) ∧ |z 1| < 1 / 4 then
    swFPatchPushQ s₀ δ σ₀ ε_v z
  else
    swFPatchStretch4D s₀ δ a_w a_n (swFPatchS0 δ a_w a_n σ₀ ε_v z)

/-- Globally `C^∞` 4D finger map matching `swFPatchFingerRaw` on `{|z 3| ≤ 5/4}` and `Stretch ∘ S0`
on `{3/2 ≤ |z 3|}`. -/
def swFPatchFingerGlob (s₀ δ a_w a_n σ₀ ε_v : ℝ) (z : Euc4) : Euc4 :=
  swFPatchStretch4D s₀ δ a_w a_n (swFPatchS0 δ a_w a_n σ₀ ε_v z) +
    swFPatchBump1D (5 / 4) (3 / 2) (z 3) •
      (if |z 0| < δ / (16 * s₀) ∧ |z 1| < 1 / 4 then
        swFPatchPushQ s₀ δ σ₀ ε_v z - swFPatchStretch4D s₀ δ a_w a_n (swFPatchS0 δ a_w a_n σ₀ ε_v z)
      else 0)

private lemma swFPatchFingerGlob_eq_raw (s₀ δ a_w a_n σ₀ ε_v : ℝ) {z : Euc4} (hz3 : |z 3| ≤ 5 / 4) :
    swFPatchFingerGlob s₀ δ a_w a_n σ₀ ε_v z = swFPatchFingerRaw s₀ δ a_w a_n σ₀ ε_v z := by
  have hb1 : swFPatchBump1D (5 / 4) (3 / 2) (z 3) = 1 :=
    swFPatchBump1D_one (by norm_num) (by norm_num) hz3
  unfold swFPatchFingerGlob swFPatchFingerRaw
  rw [hb1, one_smul]; split_ifs <;> abel

private lemma swFPatchFingerGlob_contDiff {s₀ δ a_w a_n σ₀ ε_v : ℝ}
    (hs : 0 < s₀) (hδ : 0 < δ) (hδs : δ < s₀ / 64)
    (haw0 : 0 < a_w) (haw1 : a_w < 1) (han0 : 0 < a_n) (hans : a_n < s₀)
    (hεv0 : 0 < ε_v) (hεv_δ4 : ε_v ≤ δ / 4) :
    ContDiff ℝ ∞ (swFPatchFingerGlob s₀ δ a_w a_n σ₀ ε_v) := by
  set r₀ := δ / (16 * s₀)
  have hr₀_pos : 0 < r₀ := div_pos hδ (by linarith)
  let S1 : Euc4 → Euc4 := swFPatchStretch4D s₀ δ a_w a_n ∘ swFPatchS0 δ a_w a_n σ₀ ε_v
  have hS1_cd : ContDiff ℝ ∞ S1 :=
    (swFPatchStretch4D_diffeo hs hδ hδs haw0 haw1 han0 hans).1.comp (swFPatchS0_contDiff δ a_w a_n σ₀ ε_v)
  rw [contDiff_iff_contDiffAt]; intro z
  by_cases h3 : |z 3| < 7 / 4
  · by_cases hQ : |z 0| < r₀ ∧ |z 1| < 1 / 4
    · have hO : IsOpen {w : Euc4 | |w 0| < r₀ ∧ |w 1| < 1 / 4} :=
        (isOpen_lt (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 4)).continuous.abs continuous_const).inter
          (isOpen_lt (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 4)).continuous.abs continuous_const)
      have hev : swFPatchFingerGlob s₀ δ a_w a_n σ₀ ε_v =ᶠ[𝓝 z]
          fun w => S1 w + swFPatchBump1D (5 / 4) (3 / 2) (w 3) • (swFPatchPushQ s₀ δ σ₀ ε_v w - S1 w) :=
        Filter.eventually_of_mem (hO.mem_nhds hQ) fun w hw => by
          have hw0 : |w 0| < δ / (16 * s₀) := hw.1
          have hw1 : |w 1| < 1 / 4 := hw.2
          change S1 w + swFPatchBump1D (5 / 4) (3 / 2) (w 3) •
            (if |w 0| < δ / (16 * s₀) ∧ |w 1| < 1 / 4 then swFPatchPushQ s₀ δ σ₀ ε_v w - S1 w else 0) = _
          simp only [hw0, hw1, and_self, ↓reduceIte]
      have hcd_loc : ContDiff ℝ ∞
          (fun w : Euc4 => S1 w + swFPatchBump1D (5 / 4) (3 / 2) (w 3) • (swFPatchPushQ s₀ δ σ₀ ε_v w - S1 w)) :=
        hS1_cd.add (((swFPatchBump1D_contDiff (5 / 4) (3 / 2)).comp
          (EuclideanSpace.proj (𝕜 := ℝ) (3 : Fin 4)).contDiff).smul
          ((swFPatchPushQ_contDiff s₀ δ σ₀ ε_v).sub hS1_cd))
      exact hcd_loc.contDiffAt.congr_of_eventuallyEq hev
    · have hbdy : 7 * r₀ / 8 < |z 0| ∨ 7 / 32 < |z 1| := by
        by_contra hnot; push Not at hnot; exact hQ ⟨by linarith, by linarith⟩
      have hO : IsOpen {w : Euc4 | |w 3| < 7 / 4 ∧ (7 * r₀ / 8 < |w 0| ∨ 7 / 32 < |w 1|)} :=
        (isOpen_lt (EuclideanSpace.proj (𝕜 := ℝ) (3 : Fin 4)).continuous.abs continuous_const).inter
          ((isOpen_lt continuous_const (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 4)).continuous.abs).union
            (isOpen_lt continuous_const (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 4)).continuous.abs))
      have hev : swFPatchFingerGlob s₀ δ a_w a_n σ₀ ε_v =ᶠ[𝓝 z] S1 :=
        Filter.eventually_of_mem (hO.mem_nhds ⟨h3, hbdy⟩) fun w hw => by
          unfold swFPatchFingerGlob; split_ifs with hQw
          · rw [swFPatchPushQ_eq_S1_bdy hs hδ hδs haw0 han0 hεv0 hεv_δ4 hQw.1.le hQw.2.le (by linarith [hw.1])
              (hw.2.elim (fun h => Or.inl h.le) (fun h => Or.inr h.le)), sub_self, smul_zero, add_zero]; rfl
          · simp [S1]
      exact hS1_cd.contDiffAt.congr_of_eventuallyEq hev
  · have hO : IsOpen {w : Euc4 | 3 / 2 < |w 3|} :=
      isOpen_lt continuous_const (EuclideanSpace.proj (𝕜 := ℝ) (3 : Fin 4)).continuous.abs
    have hz_mem : z ∈ {w : Euc4 | 3 / 2 < |w 3|} := by
      change 3 / 2 < |z 3|; linarith [not_lt.mp h3]
    have hev : swFPatchFingerGlob s₀ δ a_w a_n σ₀ ε_v =ᶠ[𝓝 z] S1 :=
      Filter.eventually_of_mem (hO.mem_nhds hz_mem) fun w hw => by
        unfold swFPatchFingerGlob
        rw [swFPatchBump1D_zero (by norm_num) (by norm_num) hw.le, zero_smul, add_zero]; rfl
    exact hS1_cd.contDiffAt.congr_of_eventuallyEq hev

private lemma swFPatchFingerGlob_bdy {s₀ δ a_w a_n σ₀ ε_v : ℝ}
    (hs : 0 < s₀) (hδ : 0 < δ) (hδs : δ < s₀ / 64)
    (haw0 : 0 < a_w) (han0 : 0 < a_n) (hεv0 : 0 < ε_v) (hεv_δ4 : ε_v ≤ δ / 4)
    (ξ v : Euc 2) (hξ34 : (3 / 4 : ℝ) ≤ ‖ξ‖) (hv54 : ‖v‖ ≤ 5 / 4) :
    swFPatchFingerGlob s₀ δ a_w a_n σ₀ ε_v (euc2ProdToEuc4 (ξ, v)) =
      WithLp.toLp 2 ![1 - 4 * δ + ε_v * v 1, a_w * ξ 0, σ₀ * ε_v * v 0, a_n * ξ 1] := by
  set r₀ := δ / (16 * s₀)
  have hr₀_pos : 0 < r₀ := div_pos hδ (by linarith)
  have hr₀_lt : r₀ < 1 / 512 := by dsimp only [r₀]; rw [div_lt_iff₀ (by linarith)]; linarith
  have hv3 : |v 1| ≤ 5 / 4 := (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le v 1).trans hv54
  let z := euc2ProdToEuc4 (ξ, v)
  have hnotQ : ¬ (|z 0| < δ / (16 * s₀) ∧ |z 1| < 1 / 4) := by
    rintro ⟨h0, h1⟩
    have hsq : ‖ξ‖ ^ 2 = (z 0) ^ 2 + (z 1) ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; simp [z, euc2ProdToEuc4, Real.norm_eq_abs, sq_abs]
    have hz0_sq : (z 0) ^ 2 < (1 / 4 : ℝ) ^ 2 := by rw [← sq_abs]; nlinarith [abs_nonneg (z 0)]
    have hz1_sq : (z 1) ^ 2 < (1 / 4 : ℝ) ^ 2 := by rw [← sq_abs]; nlinarith [abs_nonneg (z 1)]
    nlinarith
  rw [swFPatchFingerGlob_eq_raw _ _ _ _ _ _ (by change |v 1| ≤ 5 / 4; exact hv3)]
  have hraw : swFPatchFingerRaw s₀ δ a_w a_n σ₀ ε_v z =
      swFPatchStretch4D s₀ δ a_w a_n (swFPatchS0 δ a_w a_n σ₀ ε_v z) := by
    unfold swFPatchFingerRaw; simp only [hnotQ, ↓reduceIte]
  rw [hraw]
  have hβ_zero : swFPatchBump1D (a_w * r₀) (5 * a_w * r₀ / 4) (a_w * ξ 0) *
      swFPatchBump1D (a_n / 4) (5 * a_n / 16) (a_n * ξ 1) = 0 := by
    by_cases h0 : 5 * r₀ / 4 ≤ |ξ 0|
    · have hb : swFPatchBump1D (a_w * r₀) (5 * a_w * r₀ / 4) (a_w * ξ 0) = 0 :=
        swFPatchBump1D_zero (by positivity) (by nlinarith) (by rw [abs_mul, abs_of_pos haw0]; nlinarith)
      rw [hb, zero_mul]
    · have h1 : 5 / 16 ≤ |ξ 1| := by
        push Not at h0
        have hsq : ‖ξ‖ ^ 2 = |ξ 0| ^ 2 + |ξ 1| ^ 2 := by
          rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; simp [Real.norm_eq_abs]
        have h0' : |ξ 0| < 1 / 64 := by linarith
        nlinarith [abs_nonneg (ξ 0), abs_nonneg (ξ 1)]
      have hb : swFPatchBump1D (a_n / 4) (5 * a_n / 16) (a_n * ξ 1) = 0 :=
        swFPatchBump1D_zero (by positivity) (by nlinarith) (by rw [abs_mul, abs_of_pos han0]; nlinarith)
      rw [hb, mul_zero]
  have hη_zero : swFPatchBump1D (δ / 2) δ (1 - 4 * δ + ε_v * v 1 + 2 * δ * 0 - (1 - 2 * δ)) = 0 :=
    swFPatchBump1D_zero (by linarith) (by linarith) (by
      have hEq : 1 - 4 * δ + ε_v * v 1 + 2 * δ * 0 - (1 - 2 * δ) = -(2 * δ - ε_v * v 1) := by ring
      rw [hEq, abs_neg, abs_of_pos (by nlinarith [(abs_le.mp hv3).2])]
      nlinarith [(abs_le.mp hv3).2])
  ext i; fin_cases i
  · change (1 - 4 * δ + ε_v * v 1) + 2 * δ * swFPatchBump1D (a_w * r₀) (5 * a_w * r₀ / 4) (a_w * ξ 0) *
      swFPatchBump1D (a_n / 4) (5 * a_n / 16) (a_n * ξ 1) = 1 - 4 * δ + ε_v * v 1
    rw [mul_assoc, hβ_zero]; ring
  · change (1 + (3 / (2 * a_w * r₀) - 1) * swFPatchBump1D (δ / 2) δ
      (1 - 4 * δ + ε_v * v 1 + 2 * δ * swFPatchBump1D (a_w * r₀) (5 * a_w * r₀ / 4) (a_w * ξ 0) *
        swFPatchBump1D (a_n / 4) (5 * a_n / 16) (a_n * ξ 1) - (1 - 2 * δ))) * (a_w * ξ 0) = a_w * ξ 0
    rw [mul_assoc (2 * δ), hβ_zero, hη_zero]; ring
  · rfl
  · change (1 + (8 * s₀ / a_n - 1) * swFPatchBump1D (δ / 2) δ
      (1 - 4 * δ + ε_v * v 1 + 2 * δ * swFPatchBump1D (a_w * r₀) (5 * a_w * r₀ / 4) (a_w * ξ 0) *
        swFPatchBump1D (a_n / 4) (5 * a_n / 16) (a_n * ξ 1) - (1 - 2 * δ))) * (a_n * ξ 1) = a_n * ξ 1
    rw [mul_assoc (2 * δ), hβ_zero, hη_zero]; ring

private lemma swFPatchFingerGlob_nohit {s₀ δ a_w a_n σ₀ ε_v : ℝ}
    (hs : 0 < s₀) (hδ : 0 < δ) (hδs : δ < s₀ / 64)
    (haw0 : 0 < a_w) (haw1 : a_w < 1) (han0 : 0 < a_n) (hans : a_n < s₀)
    (ξ : ClosedD2) :
    ¬ (swFPatchFingerGlob s₀ δ a_w a_n σ₀ ε_v (euc2ProdToEuc4 (ξ.1, 0)) 0 ≤ 1 ∧
       swFPatchFingerGlob s₀ δ a_w a_n σ₀ ε_v (euc2ProdToEuc4 (ξ.1, 0)) 1 = 0 ∧
       swFPatchFingerGlob s₀ δ a_w a_n σ₀ ε_v (euc2ProdToEuc4 (ξ.1, 0)) 3 = 0) := by
  set r₀ := δ / (16 * s₀)
  have hr₀_pos : 0 < r₀ := div_pos hδ (by linarith)
  have hr₀_lt : r₀ < 1 / 512 := by dsimp only [r₀]; rw [div_lt_iff₀ (by linarith)]; linarith
  have hH := swFPatchH_properties hs hδ hδs
  have hG := swFPatchG_properties hs hδ hδs
  rintro ⟨hr1, hw0, hn0⟩
  have hraw : swFPatchFingerGlob s₀ δ a_w a_n σ₀ ε_v (euc2ProdToEuc4 (ξ.1, 0)) =
      swFPatchFingerRaw s₀ δ a_w a_n σ₀ ε_v (euc2ProdToEuc4 (ξ.1, 0)) :=
    swFPatchFingerGlob_eq_raw _ _ _ _ _ _ (by change |(0 : ℝ)| ≤ 5 / 4; norm_num)
  rw [hraw] at hr1 hw0 hn0
  unfold swFPatchFingerRaw at hr1 hw0 hn0
  split_ifs at hr1 hw0 hn0 with hQ
  · have hξ0 : ξ.1 0 = 0 := (mul_eq_zero.mp hw0).resolve_left (by positivity)
    have hμ1 : swFPatchBump1D (3 * r₀ / 4) (7 * r₀ / 8) (ξ.1 0) = 1 :=
      swFPatchBump1D_one (by linarith) (by linarith) (by rw [hξ0, abs_zero]; linarith)
    change (1 - swFPatchBump1D (3 * r₀ / 4) (7 * r₀ / 8) (ξ.1 0)) * (8 * s₀ * ξ.1 1) +
        swFPatchBump1D (3 * r₀ / 4) (7 * r₀ / 8) (ξ.1 0) * swFPatchG s₀ δ (ξ.1 1) + _ * 0 = 0 at hn0
    rw [hμ1, sub_self, zero_mul, zero_add, one_mul, mul_zero, add_zero] at hn0
    have hξ1 : ξ.1 1 = 0 := (hG.2.2.2.2.2.1 (ξ.1 1)).mp hn0
    change 1 - 2 * δ + swFPatchBump1D (3 * r₀ / 4) (7 * r₀ / 8) (ξ.1 0) * swFPatchH s₀ δ (ξ.1 1) + _ * 0 ≤ 1 at hr1
    have hΔ_lt : δ / (8 * s₀) < 1 / 512 := by rw [div_lt_iff₀ (by linarith)]; linarith
    rw [hμ1, one_mul, hξ1, hH.2.1 0 (by rw [abs_zero]; linarith), mul_zero, add_zero] at hr1
    linarith
  · have hlamw : 1 < 3 / (2 * a_w * r₀) := by rw [one_lt_div (by positivity)]; nlinarith
    have hlamn : 1 < 8 * s₀ / a_n := by rw [one_lt_div han0]; linarith
    let tη := 1 - 4 * δ + ε_v * 0 + 2 * δ *
      swFPatchBump1D (a_w * r₀) (5 * a_w * r₀ / 4) (a_w * ξ.1 0) *
      swFPatchBump1D (a_n / 4) (5 * a_n / 16) (a_n * ξ.1 1) - (1 - 2 * δ)
    have hcw_pos : 0 < 1 + (3 / (2 * a_w * r₀) - 1) * swFPatchBump1D (δ / 2) δ tη := by
      have := (swFPatchBump1D_bounds (δ / 2) δ tη).1; nlinarith
    have hcn_pos : 0 < 1 + (8 * s₀ / a_n - 1) * swFPatchBump1D (δ / 2) δ tη := by
      have := (swFPatchBump1D_bounds (δ / 2) δ tη).1; nlinarith
    change (1 + (3 / (2 * a_w * r₀) - 1) * swFPatchBump1D (δ / 2) δ tη) * (a_w * ξ.1 0) = 0 at hw0
    change (1 + (8 * s₀ / a_n - 1) * swFPatchBump1D (δ / 2) δ tη) * (a_n * ξ.1 1) = 0 at hn0
    have hξ0 : ξ.1 0 = 0 := (mul_eq_zero.mp ((mul_eq_zero.mp hw0).resolve_left hcw_pos.ne')).resolve_left haw0.ne'
    have hξ1 : ξ.1 1 = 0 := (mul_eq_zero.mp ((mul_eq_zero.mp hn0).resolve_left hcn_pos.ne')).resolve_left han0.ne'
    exact hQ ⟨by change |ξ.1 0| < r₀; rw [hξ0, abs_zero]; exact hr₀_pos,
      by change |ξ.1 1| < 1 / 4; rw [hξ1, abs_zero]; norm_num⟩

private lemma swFPatchFingerGlob_posWall {s₀ δ a_w a_n σ₀ ε_v : ℝ}
    (hs : 0 < s₀) (hδ : 0 < δ) (hδs : δ < s₀ / 64)
    (ξ : Euc 2) (hξ : ξ ∈ Metric.closedBall (WithLp.toLp 2 ![(0 : ℝ), 1 / 8]) (3 * (δ / (16 * s₀)) / 4))
    (v : ClosedD2) :
    swFPatchFingerGlob s₀ δ a_w a_n σ₀ ε_v (euc2ProdToEuc4 (ξ, v.1)) =
      WithLp.toLp 2 ![1 - 8 * s₀ * (ξ 1 - 1 / 8), (3 / (2 * (δ / (16 * s₀)))) * ξ 0,
        σ₀ * ε_v * v.1 0, s₀ + ε_v * v.1 1] := by
  set r₀ := δ / (16 * s₀)
  set Δ := δ / (8 * s₀)
  have hr₀_pos : 0 < r₀ := div_pos hδ (by linarith)
  have hr₀_eq : r₀ = Δ / 2 := by dsimp only [r₀, Δ]; ring
  have hΔ_small : 2 * Δ < 1 / 256 := by
    dsimp only [Δ]; rw [show 2 * (δ / (8 * s₀)) = δ / (4 * s₀) by ring, div_lt_iff₀ (by linarith)]; linarith
  have hv1 : |v.1 1| ≤ 1 := (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le v.1 1).trans (mem_closedBall_zero_iff.mp v.2)
  have hnorm : ‖ξ - WithLp.toLp 2 ![(0 : ℝ), 1 / 8]‖ ≤ 3 * r₀ / 4 := by
    simpa [Metric.mem_closedBall, dist_eq_norm] using hξ
  have h0 : |ξ 0| ≤ 3 * r₀ / 4 := by
    simpa [Real.norm_eq_abs] using (PiLp.norm_apply_le (ξ - WithLp.toLp 2 ![(0 : ℝ), 1 / 8]) 0).trans hnorm
  have h1 : |ξ 1 - 1 / 8| ≤ 3 * r₀ / 4 := by
    simpa [Real.norm_eq_abs] using (PiLp.norm_apply_le (ξ - WithLp.toLp 2 ![(0 : ℝ), 1 / 8]) 1).trans hnorm
  have h1Δ : |ξ 1 - 1 / 8| ≤ Δ := h1.trans (by linarith)
  have hQ : |euc2ProdToEuc4 (ξ, v.1) 0| < δ / (16 * s₀) ∧ |euc2ProdToEuc4 (ξ, v.1) 1| < 1 / 4 :=
    ⟨by change |ξ 0| < r₀; exact h0.trans_lt (by linarith),
     by change |ξ 1| < 1 / 4; exact abs_lt.mpr ⟨by linarith [(abs_le.mp h1Δ).1], by linarith [(abs_le.mp h1Δ).2]⟩⟩
  have hμ1 : swFPatchBump1D (3 * r₀ / 4) (7 * r₀ / 8) (ξ 0) = 1 :=
    swFPatchBump1D_one (by linarith) (by linarith) h0
  have hH1 := (swFPatchH_properties hs hδ hδs).2.2.2.1 (ξ 1) h1Δ
  have hG1 := (swFPatchG_properties hs hδ hδs).1 (ξ 1) h1Δ
  have hdH1 := swFPatch_deriv_H_posWall hs hδ hδs (ξ 1) h1Δ
  have hdG1 := swFPatch_deriv_G_posWall hs hδ hδs (ξ 1) h1Δ
  rw [swFPatchFingerGlob_eq_raw _ _ _ _ _ _ (by change |v.1 1| ≤ 5 / 4; linarith)]
  have hraw : swFPatchFingerRaw s₀ δ a_w a_n σ₀ ε_v (euc2ProdToEuc4 (ξ, v.1)) =
      swFPatchPushQ s₀ δ σ₀ ε_v (euc2ProdToEuc4 (ξ, v.1)) := by
    unfold swFPatchFingerRaw; simp only [hQ.1, hQ.2, and_self, ↓reduceIte]
  rw [hraw]
  ext i; fin_cases i
  · change 1 - 2 * δ + swFPatchBump1D (3 * r₀ / 4) (7 * r₀ / 8) (ξ 0) * swFPatchH s₀ δ (ξ 1) +
        ε_v * ((1 - swFPatchBump1D (3 * r₀ / 4) (7 * r₀ / 8) (ξ 0)) +
          swFPatchBump1D (3 * r₀ / 4) (7 * r₀ / 8) (ξ 0) * (deriv (swFPatchG s₀ δ) (ξ 1) / (8 * s₀))) * v.1 1 =
      1 - 8 * s₀ * (ξ 1 - 1 / 8)
    rw [hμ1, hH1, hdG1]; ring
  · rfl
  · rfl
  · change (1 - swFPatchBump1D (3 * r₀ / 4) (7 * r₀ / 8) (ξ 0)) * (8 * s₀ * ξ 1) +
        swFPatchBump1D (3 * r₀ / 4) (7 * r₀ / 8) (ξ 0) * swFPatchG s₀ δ (ξ 1) +
        ε_v * (-(swFPatchBump1D (3 * r₀ / 4) (7 * r₀ / 8) (ξ 0) * (deriv (swFPatchH s₀ δ) (ξ 1) / (8 * s₀)))) * v.1 1 =
      s₀ + ε_v * v.1 1
    rw [hμ1, hG1, hdH1]; field_simp [(by linarith : 8 * s₀ ≠ 0)]; ring

private lemma swFPatchFingerGlob_negWall {s₀ δ a_w a_n σ₀ ε_v : ℝ}
    (hs : 0 < s₀) (hδ : 0 < δ) (hδs : δ < s₀ / 64)
    (ξ : Euc 2) (hξ : ξ ∈ Metric.closedBall (WithLp.toLp 2 ![(0 : ℝ), -(1 / 8)]) (3 * (δ / (16 * s₀)) / 4))
    (v : ClosedD2) :
    swFPatchFingerGlob s₀ δ a_w a_n σ₀ ε_v (euc2ProdToEuc4 (ξ, v.1)) =
      WithLp.toLp 2 ![1 + 8 * s₀ * (ξ 1 + 1 / 8), (3 / (2 * (δ / (16 * s₀)))) * ξ 0,
        σ₀ * ε_v * v.1 0, -s₀ - ε_v * v.1 1] := by
  set r₀ := δ / (16 * s₀)
  set Δ := δ / (8 * s₀)
  have hr₀_pos : 0 < r₀ := div_pos hδ (by linarith)
  have hr₀_eq : r₀ = Δ / 2 := by dsimp only [r₀, Δ]; ring
  have hΔ_small : 2 * Δ < 1 / 256 := by
    dsimp only [Δ]; rw [show 2 * (δ / (8 * s₀)) = δ / (4 * s₀) by ring, div_lt_iff₀ (by linarith)]; linarith
  have hv1 : |v.1 1| ≤ 1 := (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le v.1 1).trans (mem_closedBall_zero_iff.mp v.2)
  have hnorm : ‖ξ - WithLp.toLp 2 ![(0 : ℝ), -(1 / 8)]‖ ≤ 3 * r₀ / 4 := by
    simpa [Metric.mem_closedBall, dist_eq_norm] using hξ
  have h0 : |ξ 0| ≤ 3 * r₀ / 4 := by
    simpa [Real.norm_eq_abs] using (PiLp.norm_apply_le (ξ - WithLp.toLp 2 ![(0 : ℝ), -(1 / 8)]) 0).trans hnorm
  have h1 : |ξ 1 + 1 / 8| ≤ 3 * r₀ / 4 := by
    simpa [Real.norm_eq_abs, sub_neg_eq_add] using
      (PiLp.norm_apply_le (ξ - WithLp.toLp 2 ![(0 : ℝ), -(1 / 8)]) 1).trans hnorm
  have h1Δ : |ξ 1 + 1 / 8| ≤ Δ := h1.trans (by linarith)
  have hQ : |euc2ProdToEuc4 (ξ, v.1) 0| < δ / (16 * s₀) ∧ |euc2ProdToEuc4 (ξ, v.1) 1| < 1 / 4 :=
    ⟨by change |ξ 0| < r₀; exact h0.trans_lt (by linarith),
     by change |ξ 1| < 1 / 4; exact abs_lt.mpr ⟨by linarith [(abs_le.mp h1Δ).1], by linarith [(abs_le.mp h1Δ).2]⟩⟩
  have hμ1 : swFPatchBump1D (3 * r₀ / 4) (7 * r₀ / 8) (ξ 0) = 1 :=
    swFPatchBump1D_one (by linarith) (by linarith) h0
  have hH1 := (swFPatchH_properties hs hδ hδs).2.2.2.2.1 (ξ 1) h1Δ
  have hG1 := (swFPatchG_properties hs hδ hδs).2.1 (ξ 1) h1Δ
  have hdH1 := swFPatch_deriv_H_negWall hs hδ hδs (ξ 1) h1Δ
  have hdG1 := swFPatch_deriv_G_negWall hs hδ hδs (ξ 1) h1Δ
  rw [swFPatchFingerGlob_eq_raw _ _ _ _ _ _ (by change |v.1 1| ≤ 5 / 4; linarith)]
  have hraw : swFPatchFingerRaw s₀ δ a_w a_n σ₀ ε_v (euc2ProdToEuc4 (ξ, v.1)) =
      swFPatchPushQ s₀ δ σ₀ ε_v (euc2ProdToEuc4 (ξ, v.1)) := by
    unfold swFPatchFingerRaw; simp only [hQ.1, hQ.2, and_self, ↓reduceIte]
  rw [hraw]
  ext i; fin_cases i
  · change 1 - 2 * δ + swFPatchBump1D (3 * r₀ / 4) (7 * r₀ / 8) (ξ 0) * swFPatchH s₀ δ (ξ 1) +
        ε_v * ((1 - swFPatchBump1D (3 * r₀ / 4) (7 * r₀ / 8) (ξ 0)) +
          swFPatchBump1D (3 * r₀ / 4) (7 * r₀ / 8) (ξ 0) * (deriv (swFPatchG s₀ δ) (ξ 1) / (8 * s₀))) * v.1 1 =
      1 + 8 * s₀ * (ξ 1 + 1 / 8)
    rw [hμ1, hH1, hdG1]; ring
  · rfl
  · rfl
  · change (1 - swFPatchBump1D (3 * r₀ / 4) (7 * r₀ / 8) (ξ 0)) * (8 * s₀ * ξ 1) +
        swFPatchBump1D (3 * r₀ / 4) (7 * r₀ / 8) (ξ 0) * swFPatchG s₀ δ (ξ 1) +
        ε_v * (-(swFPatchBump1D (3 * r₀ / 4) (7 * r₀ / 8) (ξ 0) * (deriv (swFPatchH s₀ δ) (ξ 1) / (8 * s₀)))) * v.1 1 =
      -s₀ - ε_v * v.1 1
    rw [hμ1, hG1, hdH1]; field_simp [(by linarith : 8 * s₀ ≠ 0)]; ring

private lemma swFPatchFingerGlob_outWall {s₀ δ a_w a_n σ₀ ε_v : ℝ}
    (hs : 0 < s₀) (hδ : 0 < δ) (hδs : δ < s₀ / 64)
    (hεv0 : 0 < ε_v) (hεv_δ4 : ε_v ≤ δ / 4)
    (hνr_bd : ∀ ξ : Euc 2, |ξ 0| ≤ δ / (16 * s₀) → |ξ 1| ≤ 1 / 4 → ∀ v3 : ℝ, |v3| ≤ 1 →
      |ε_v * ((1 - swFPatchBump1D (3 * (δ / (16 * s₀)) / 4) (7 * (δ / (16 * s₀)) / 8) (ξ 0)) +
        swFPatchBump1D (3 * (δ / (16 * s₀)) / 4) (7 * (δ / (16 * s₀)) / 8) (ξ 0) *
          (deriv (swFPatchG s₀ δ) (ξ 1) / (8 * s₀))) * v3| ≤ δ / 2)
    (ξ : ClosedD2)
    (hnotPos : ξ.1 ∉ Metric.closedBall (WithLp.toLp 2 ![(0 : ℝ), 1 / 8]) (3 * (δ / (16 * s₀)) / 4))
    (hnotNeg : ξ.1 ∉ Metric.closedBall (WithLp.toLp 2 ![(0 : ℝ), -(1 / 8)]) (3 * (δ / (16 * s₀)) / 4))
    (v : ClosedD2)
    (hR1 : swFPatchFingerGlob s₀ δ a_w a_n σ₀ ε_v (handleToEuc4 (ξ, v)) 0 = 1) :
    1 < |swFPatchFingerGlob s₀ δ a_w a_n σ₀ ε_v (handleToEuc4 (ξ, v)) 1| := by
  set r₀ := δ / (16 * s₀)
  set Δ := δ / (8 * s₀)
  set r_patch := 3 * r₀ / 4
  have hr₀_pos : 0 < r₀ := div_pos hδ (by linarith)
  have hH := swFPatchH_properties hs hδ hδs
  have hv1 : |v.1 1| ≤ 1 := (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le v.1 1).trans (mem_closedBall_zero_iff.mp v.2)
  rw [swFPatchFingerGlob_eq_raw _ _ _ _ _ _ (by change |v.1 1| ≤ 5 / 4; linarith)] at hR1 ⊢
  unfold swFPatchFingerRaw at hR1 ⊢
  split_ifs at hR1 ⊢ with hQ
  · by_cases h0 : r_patch < |ξ.1 0|
    · change 1 < |(3 / (2 * r₀)) * ξ.1 0|
      rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 3 / (2 * r₀))]
      have h1 : (3 / (2 * r₀)) * r_patch < (3 / (2 * r₀)) * |ξ.1 0| :=
        mul_lt_mul_of_pos_left h0 (by positivity)
      have h98 : (3 / (2 * r₀)) * r_patch = 9 / 8 := by dsimp only [r_patch]; field_simp [hr₀_pos.ne']; ring
      linarith
    · exfalso
      have h0_le : |ξ.1 0| ≤ r_patch := not_lt.mp h0
      have hμ1 : swFPatchBump1D (3 * r₀ / 4) (7 * r₀ / 8) (ξ.1 0) = 1 :=
        swFPatchBump1D_one (by linarith) (by linarith) h0_le
      have hν := hνr_bd ξ.1 hQ.1.le hQ.2.le (v.1 1) hv1
      change 1 - 2 * δ + swFPatchBump1D (3 * r₀ / 4) (7 * r₀ / 8) (ξ.1 0) * swFPatchH s₀ δ (ξ.1 1) +
          ε_v * ((1 - swFPatchBump1D (3 * r₀ / 4) (7 * r₀ / 8) (ξ.1 0)) +
            swFPatchBump1D (3 * r₀ / 4) (7 * r₀ / 8) (ξ.1 0) * (deriv (swFPatchG s₀ δ) (ξ.1 1) / (8 * s₀))) * v.1 1 = 1 at hR1
      by_cases hwP : |ξ.1 1 - 1 / 8| ≤ Δ
      · rw [hμ1, hH.2.2.2.1 (ξ.1 1) hwP, swFPatch_deriv_G_posWall hs hδ hδs (ξ.1 1) hwP] at hR1
        simp only [sub_self, zero_div, mul_zero, add_zero, one_mul] at hR1
        have hξ1_eq : ξ.1 1 = 1 / 8 := by
          have hm : 8 * s₀ * (ξ.1 1 - 1 / 8) = 0 := by linarith
          linarith [(mul_eq_zero.mp hm).resolve_left (by linarith : (8 * s₀ : ℝ) ≠ 0)]
        apply hnotPos; rw [Metric.mem_closedBall, dist_eq_norm]
        have hsq : ‖ξ.1 - WithLp.toLp 2 ![(0 : ℝ), 1 / 8]‖ ^ 2 = |ξ.1 0| ^ 2 := by
          rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; simp [hξ1_eq, Real.norm_eq_abs, sq_abs]
        nlinarith [norm_nonneg (ξ.1 - WithLp.toLp 2 ![(0 : ℝ), 1 / 8]), abs_nonneg (ξ.1 0)]
      · by_cases hwN : |ξ.1 1 + 1 / 8| ≤ Δ
        · rw [hμ1, hH.2.2.2.2.1 (ξ.1 1) hwN, swFPatch_deriv_G_negWall hs hδ hδs (ξ.1 1) hwN] at hR1
          simp only [sub_self, zero_div, mul_zero, add_zero, one_mul] at hR1
          have hξ1_eq : ξ.1 1 = -(1 / 8) := by
            have hm : 8 * s₀ * (ξ.1 1 + 1 / 8) = 0 := by linarith
            linarith [(mul_eq_zero.mp hm).resolve_left (by linarith : (8 * s₀ : ℝ) ≠ 0)]
          apply hnotNeg; rw [Metric.mem_closedBall, dist_eq_norm]
          have hsq : ‖ξ.1 - WithLp.toLp 2 ![(0 : ℝ), -(1 / 8)]‖ ^ 2 = |ξ.1 0| ^ 2 := by
            rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; simp [hξ1_eq, Real.norm_eq_abs, sq_abs]
          nlinarith [norm_nonneg (ξ.1 - WithLp.toLp 2 ![(0 : ℝ), -(1 / 8)]), abs_nonneg (ξ.1 0)]
        · push Not at hwP hwN
          rcases le_or_gt |ξ.1 1| (1 / 8) with hle | hgt
          · have hin : |ξ.1 1| ≤ 1 / 8 - Δ := by
              rcases le_or_gt 0 (ξ.1 1) with hnn | hneg
              · rw [abs_of_nonneg hnn] at hle ⊢; rw [abs_of_nonpos (by linarith)] at hwP; linarith
              · rw [abs_of_neg hneg] at hle ⊢; rw [abs_of_nonneg (by linarith)] at hwN; linarith
            have hHge := hH.2.2.2.2.2.1 (ξ.1 1) hin
            rw [hμ1] at hR1 hν; linarith [(abs_le.mp hν).1]
          · have hout : 1 / 8 + Δ ≤ |ξ.1 1| := by
              rcases le_or_gt 0 (ξ.1 1) with hnn | hneg
              · rw [abs_of_nonneg hnn] at hgt ⊢; rw [abs_of_pos (by linarith)] at hwP; linarith
              · rw [abs_of_neg hneg] at hgt ⊢; rw [abs_of_neg (by linarith)] at hwN; linarith
            have hHle := hH.2.2.2.2.2.2 (ξ.1 1) hout
            rw [hμ1] at hR1 hν; linarith [(abs_le.mp hν).2]
  · exfalso
    have hbw_b := swFPatchBump1D_bounds (a_w * r₀) (5 * a_w * r₀ / 4) (a_w * ξ.1 0)
    have hbn_b := swFPatchBump1D_bounds (a_n / 4) (5 * a_n / 16) (a_n * ξ.1 1)
    change (1 - 4 * δ + ε_v * v.1 1) + 2 * δ *
        swFPatchBump1D (a_w * r₀) (5 * a_w * r₀ / 4) (a_w * ξ.1 0) *
        swFPatchBump1D (a_n / 4) (5 * a_n / 16) (a_n * ξ.1 1) = 1 at hR1
    have hprod1 : swFPatchBump1D (a_w * r₀) (5 * a_w * r₀ / 4) (a_w * ξ.1 0) *
        swFPatchBump1D (a_n / 4) (5 * a_n / 16) (a_n * ξ.1 1) ≤ 1 := by nlinarith
    nlinarith [(abs_le.mp hv1).2, hprod1]

private lemma swFPatchFingerGlob_box {s₀ δ a_w a_n σ₀ ε_v : ℝ}
    (hs : 0 < s₀) (hδ : 0 < δ) (hδs : δ < s₀ / 64)
    (haw0 : 0 < a_w) (haw1 : a_w < 1) (han0 : 0 < a_n) (hans : a_n < s₀)
    (hσ : σ₀ = 1 ∨ σ₀ = -1) (hεv0 : 0 < ε_v) (hεv_δ4 : ε_v ≤ δ / 4)
    (hν_bd54 : ∀ ξ : Euc 2, |ξ 0| ≤ δ / (16 * s₀) → |ξ 1| ≤ 1 / 4 → ∀ v3 : ℝ, |v3| ≤ 5 / 4 →
      |ε_v * ((1 - swFPatchBump1D (3 * (δ / (16 * s₀)) / 4) (7 * (δ / (16 * s₀)) / 8) (ξ 0)) +
        swFPatchBump1D (3 * (δ / (16 * s₀)) / 4) (7 * (δ / (16 * s₀)) / 8) (ξ 0) *
          (deriv (swFPatchG s₀ δ) (ξ 1) / (8 * s₀))) * v3| ≤ 5 * δ / 8 ∧
      |ε_v * (-(swFPatchBump1D (3 * (δ / (16 * s₀)) / 4) (7 * (δ / (16 * s₀)) / 8) (ξ 0) *
        (deriv (swFPatchH s₀ δ) (ξ 1) / (8 * s₀)))) * v3| ≤ 5 * s₀ / 8)
    (ξ : ClosedD2) (v : Euc 2) (hv54 : ‖v‖ ≤ 5 / 4) :
    1 - 5 * δ ≤ swFPatchFingerGlob s₀ δ a_w a_n σ₀ ε_v (euc2ProdToEuc4 (ξ.1, v)) 0 ∧
    swFPatchFingerGlob s₀ δ a_w a_n σ₀ ε_v (euc2ProdToEuc4 (ξ.1, v)) 0 ≤ 1 + 3 * δ ∧
    |swFPatchFingerGlob s₀ δ a_w a_n σ₀ ε_v (euc2ProdToEuc4 (ξ.1, v)) 1| < 2 ∧
    |swFPatchFingerGlob s₀ δ a_w a_n σ₀ ε_v (euc2ProdToEuc4 (ξ.1, v)) 2| ≤ ε_v * ‖v‖ ∧
    |swFPatchFingerGlob s₀ δ a_w a_n σ₀ ε_v (euc2ProdToEuc4 (ξ.1, v)) 3| ≤ 3 * s₀ := by
  set r₀ := δ / (16 * s₀)
  have hr₀_pos : 0 < r₀ := div_pos hδ (by linarith)
  have hr₀_lt : r₀ < 1 / 512 := by dsimp only [r₀]; rw [div_lt_iff₀ (by linarith)]; linarith
  have hv0 : |v 0| ≤ ‖v‖ := Real.norm_eq_abs _ ▸ PiLp.norm_apply_le v 0
  have hv1 : |v 1| ≤ 5 / 4 := (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le v 1).trans hv54
  have hξ0 : |ξ.1 0| ≤ 1 := (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le ξ.1 0).trans (mem_closedBall_zero_iff.mp ξ.2)
  have hξ1 : |ξ.1 1| ≤ 1 := (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le ξ.1 1).trans (mem_closedBall_zero_iff.mp ξ.2)
  have hσ1 : |σ₀| = 1 := by rcases hσ with rfl | rfl <;> norm_num
  rw [swFPatchFingerGlob_eq_raw _ _ _ _ _ _ (by change |v 1| ≤ 5 / 4; exact hv1)]
  unfold swFPatchFingerRaw
  split_ifs with hQ
  · have hQ0 : |ξ.1 0| < r₀ := hQ.1
    have hQ1 : |ξ.1 1| < 1 / 4 := hQ.2
    have hν := hν_bd54 ξ.1 hQ0.le hQ1.le (v 1) hv1
    have hμb := swFPatchBump1D_bounds (3 * r₀ / 4) (7 * r₀ / 8) (ξ.1 0)
    have hHb := (swFPatchH_properties hs hδ hδs).1 (ξ.1 1)
    have hGb := (swFPatchG_properties hs hδ hδs).2.2.2.2.2.2 (ξ.1 1) hQ1.le
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · change 1 - 5 * δ ≤ 1 - 2 * δ + swFPatchBump1D (3 * r₀ / 4) (7 * r₀ / 8) (ξ.1 0) * swFPatchH s₀ δ (ξ.1 1) +
        ε_v * ((1 - swFPatchBump1D (3 * r₀ / 4) (7 * r₀ / 8) (ξ.1 0)) +
          swFPatchBump1D (3 * r₀ / 4) (7 * r₀ / 8) (ξ.1 0) * (deriv (swFPatchG s₀ δ) (ξ.1 1) / (8 * s₀))) * v 1
      nlinarith [(abs_le.mp hν.1).1]
    · change 1 - 2 * δ + swFPatchBump1D (3 * r₀ / 4) (7 * r₀ / 8) (ξ.1 0) * swFPatchH s₀ δ (ξ.1 1) +
        ε_v * ((1 - swFPatchBump1D (3 * r₀ / 4) (7 * r₀ / 8) (ξ.1 0)) +
          swFPatchBump1D (3 * r₀ / 4) (7 * r₀ / 8) (ξ.1 0) * (deriv (swFPatchG s₀ δ) (ξ.1 1) / (8 * s₀))) * v 1 ≤ 1 + 3 * δ
      nlinarith [(abs_le.mp hν.1).2]
    · change |(3 / (2 * r₀)) * ξ.1 0| < 2
      rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 3 / (2 * r₀))]
      have hlt : (3 / (2 * r₀)) * |ξ.1 0| < (3 / (2 * r₀)) * r₀ := mul_lt_mul_of_pos_left hQ0 (by positivity)
      have h32 : (3 / (2 * r₀)) * r₀ = 3 / 2 := by field_simp [hr₀_pos.ne']
      linarith
    · change |σ₀ * ε_v * v 0| ≤ ε_v * ‖v‖
      rw [abs_mul, abs_mul, hσ1, one_mul, abs_of_pos hεv0]; exact mul_le_mul_of_nonneg_left hv0 hεv0.le
    · change |(1 - swFPatchBump1D (3 * r₀ / 4) (7 * r₀ / 8) (ξ.1 0)) * (8 * s₀ * ξ.1 1) +
          swFPatchBump1D (3 * r₀ / 4) (7 * r₀ / 8) (ξ.1 0) * swFPatchG s₀ δ (ξ.1 1) + _| ≤ 3 * s₀
      have hlin : |8 * s₀ * ξ.1 1| ≤ 2 * s₀ := by
        rw [abs_mul, abs_of_pos (by linarith : (0 : ℝ) < 8 * s₀)]; nlinarith
      have h1 : |(1 - swFPatchBump1D (3 * r₀ / 4) (7 * r₀ / 8) (ξ.1 0)) * (8 * s₀ * ξ.1 1) +
          swFPatchBump1D (3 * r₀ / 4) (7 * r₀ / 8) (ξ.1 0) * swFPatchG s₀ δ (ξ.1 1)| ≤ 2 * s₀ :=
        abs_le.mpr ⟨by nlinarith [(abs_le.mp hlin).1, (abs_le.mp hGb).1],
          by nlinarith [(abs_le.mp hlin).2, (abs_le.mp hGb).2]⟩
      calc _ ≤ |(1 - swFPatchBump1D (3 * r₀ / 4) (7 * r₀ / 8) (ξ.1 0)) * (8 * s₀ * ξ.1 1) +
            swFPatchBump1D (3 * r₀ / 4) (7 * r₀ / 8) (ξ.1 0) * swFPatchG s₀ δ (ξ.1 1)| +
            |ε_v * (-(swFPatchBump1D (3 * r₀ / 4) (7 * r₀ / 8) (ξ.1 0) * (deriv (swFPatchH s₀ δ) (ξ.1 1) / (8 * s₀)))) * v 1| := abs_add_le _ _
        _ ≤ 2 * s₀ + 5 * s₀ / 8 := add_le_add h1 hν.2
        _ ≤ 3 * s₀ := by linarith
  · set βw := swFPatchBump1D (a_w * r₀) (5 * a_w * r₀ / 4) (a_w * ξ.1 0)
    set βn := swFPatchBump1D (a_n / 4) (5 * a_n / 16) (a_n * ξ.1 1)
    set r' := 1 - 4 * δ + ε_v * v 1 + 2 * δ * βw * βn
    set ηr := swFPatchBump1D (δ / 2) δ (r' - (1 - 2 * δ))
    have hbw_b := swFPatchBump1D_bounds (a_w * r₀) (5 * a_w * r₀ / 4) (a_w * ξ.1 0)
    have hbn_b := swFPatchBump1D_bounds (a_n / 4) (5 * a_n / 16) (a_n * ξ.1 1)
    have hη_b := swFPatchBump1D_bounds (δ / 2) δ (r' - (1 - 2 * δ))
    have hlamw : 1 < 3 / (2 * a_w * r₀) := by rw [one_lt_div (by positivity)]; nlinarith
    have hlamn : 1 < 8 * s₀ / a_n := by rw [one_lt_div han0]; linarith
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · change 1 - 5 * δ ≤ r'; dsimp only [r']; nlinarith [(abs_le.mp hv1).1, mul_nonneg hbw_b.1 hbn_b.1]
    · change r' ≤ 1 + 3 * δ; dsimp only [r']
      have hprod1 : βw * βn ≤ 1 := by nlinarith
      nlinarith [(abs_le.mp hv1).2, hprod1]
    · change |(1 + (3 / (2 * a_w * r₀) - 1) * ηr) * (a_w * ξ.1 0)| < 2
      by_cases hη0 : ηr = 0
      · rw [hη0, mul_zero, add_zero, one_mul, abs_mul, abs_of_pos haw0]; nlinarith
      · have hbw_pos : 0 < βw := by
          by_contra h0; have h0' : βw = 0 := le_antisymm (not_lt.mp h0) hbw_b.1
          apply hη0; apply swFPatchBump1D_zero (by linarith) (by linarith)
          have hEq : r' - (1 - 2 * δ) = -(2 * δ - ε_v * v 1) := by dsimp [r']; rw [h0']; ring
          rw [hEq, abs_neg, abs_of_pos (by nlinarith [(abs_le.mp hv1).2])]; nlinarith [(abs_le.mp hv1).2]
        have hξ0_lt : |a_w * ξ.1 0| < 5 * a_w * r₀ / 4 := by
          by_contra hge; exact hbw_pos.ne' (swFPatchBump1D_zero (by positivity) (by nlinarith) (not_lt.mp hge))
        have hcw_le : 1 + (3 / (2 * a_w * r₀) - 1) * ηr ≤ 3 / (2 * a_w * r₀) := by nlinarith
        have hcw_pos : 0 < 1 + (3 / (2 * a_w * r₀) - 1) * ηr := by nlinarith
        rw [abs_mul, abs_of_pos hcw_pos]
        have h1 : (1 + (3 / (2 * a_w * r₀) - 1) * ηr) * |a_w * ξ.1 0| < (3 / (2 * a_w * r₀)) * (5 * a_w * r₀ / 4) :=
          (mul_le_mul_of_nonneg_right hcw_le (abs_nonneg _)).trans_lt (mul_lt_mul_of_pos_left hξ0_lt (by positivity))
        have h2 : (3 / (2 * a_w * r₀)) * (5 * a_w * r₀ / 4) = 15 / 8 := by field_simp [haw0.ne', hr₀_pos.ne']; ring
        linarith
    · change |σ₀ * ε_v * v 0| ≤ ε_v * ‖v‖
      rw [abs_mul, abs_mul, hσ1, one_mul, abs_of_pos hεv0]; exact mul_le_mul_of_nonneg_left hv0 hεv0.le
    · change |(1 + (8 * s₀ / a_n - 1) * ηr) * (a_n * ξ.1 1)| ≤ 3 * s₀
      by_cases hη0 : ηr = 0
      · rw [hη0, mul_zero, add_zero, one_mul, abs_mul, abs_of_pos han0]; nlinarith
      · have hbn_pos : 0 < βn := by
          by_contra h0; have h0' : βn = 0 := le_antisymm (not_lt.mp h0) hbn_b.1
          apply hη0; apply swFPatchBump1D_zero (by linarith) (by linarith)
          have hEq : r' - (1 - 2 * δ) = -(2 * δ - ε_v * v 1) := by dsimp [r']; rw [h0']; ring
          rw [hEq, abs_neg, abs_of_pos (by nlinarith [(abs_le.mp hv1).2])]; nlinarith [(abs_le.mp hv1).2]
        have hξ1_lt : |a_n * ξ.1 1| < 5 * a_n / 16 := by
          by_contra hge; exact hbn_pos.ne' (swFPatchBump1D_zero (by positivity) (by nlinarith) (not_lt.mp hge))
        have hcn_le : 1 + (8 * s₀ / a_n - 1) * ηr ≤ 8 * s₀ / a_n := by nlinarith
        have hcn_pos : 0 < 1 + (8 * s₀ / a_n - 1) * ηr := by nlinarith
        rw [abs_mul, abs_of_pos hcn_pos]
        have h1 : (1 + (8 * s₀ / a_n - 1) * ηr) * |a_n * ξ.1 1| ≤ (8 * s₀ / a_n) * (5 * a_n / 16) :=
          (mul_le_mul_of_nonneg_right hcn_le (abs_nonneg _)).trans (mul_le_mul_of_nonneg_left hξ1_lt.le (by positivity))
        have h2 : (8 * s₀ / a_n) * (5 * a_n / 16) = 5 * s₀ / 2 := by field_simp [han0.ne']; ring
        linarith

/-- **Main Explicit 2-Wall 4D Finger Replacement (`swFPatch_euc4_2wall_finger_replace`)**:
Produces a positive normal-width threshold `ε_max > 0` such that for EVERY `ε_v ∈ (0, ε_max]`,
the explicit `C^∞` map `S_finger : Euc4 → Euc4` satisfies all regularity, boundary-agreement,
crossing-deletion, exact 2-wall real-chart patch, exterior-flank clearance, and `r > 1`
plateau properties simultaneously! -/
theorem swFPatch_euc4_2wall_finger_replace
    {s₀ δ a_w a_n σ₀ : ℝ}
    (hs : 0 < s₀) (hδ : 0 < δ) (hδs : δ < s₀ / 64)
    (haw0 : 0 < a_w) (haw1 : a_w < 1) (han0 : 0 < a_n) (hans : a_n < s₀)
    (hσ : σ₀ = 1 ∨ σ₀ = -1) :
    let r₀ := δ / (16 * s₀)
    let r_patch := 3 * r₀ / 4
    ∃ ε_max : ℝ, 0 < ε_max ∧ ε_max ≤ δ / 4 ∧
      ∀ ε_v : ℝ, 0 < ε_v → ε_v ≤ ε_max →
        ∃ S_finger : Euc4 → Euc4,
          ContDiff ℝ ∞ S_finger ∧
          (∀ ξ : ClosedD2, ∀ v : ClosedD2,
            Function.Bijective (fderiv ℝ S_finger (handleToEuc4 (ξ, v)))) ∧
          (∀ (ξ v : Euc 2), (3 / 4 : ℝ) ≤ ‖ξ‖ → ‖v‖ ≤ 5 / 4 →
            S_finger (euc2ProdToEuc4 (ξ, v)) =
              WithLp.toLp 2 ![1 - 4 * δ + ε_v * v 1, a_w * ξ 0, σ₀ * ε_v * v 0, a_n * ξ 1]) ∧
          (∀ ξ : ClosedD2, ∀ v : Euc 2, ‖v‖ ≤ 5 / 4 →
            1 - 5 * δ ≤ S_finger (euc2ProdToEuc4 (ξ.1, v)) 0 ∧
            S_finger (euc2ProdToEuc4 (ξ.1, v)) 0 ≤ 1 + 3 * δ ∧
            |S_finger (euc2ProdToEuc4 (ξ.1, v)) 1| < 2 ∧
            |S_finger (euc2ProdToEuc4 (ξ.1, v)) 2| ≤ ε_v * ‖v‖ ∧
            |S_finger (euc2ProdToEuc4 (ξ.1, v)) 3| ≤ 3 * s₀) ∧
          (∀ ξ : ClosedD2,
            ¬ (S_finger (euc2ProdToEuc4 (ξ.1, 0)) 0 ≤ 1 ∧
               S_finger (euc2ProdToEuc4 (ξ.1, 0)) 1 = 0 ∧
               S_finger (euc2ProdToEuc4 (ξ.1, 0)) 3 = 0)) ∧
          (∀ ξ : Euc 2, ξ ∈ Metric.closedBall (WithLp.toLp 2 ![(0 : ℝ), 1 / 8]) r_patch →
            ∀ v : ClosedD2,
              S_finger (euc2ProdToEuc4 (ξ, v.1)) =
                WithLp.toLp 2 ![1 - 8 * s₀ * (ξ 1 - 1 / 8), (3 / (2 * r₀)) * ξ 0,
                  σ₀ * ε_v * v.1 0, s₀ + ε_v * v.1 1]) ∧
          (∀ ξ : Euc 2, ξ ∈ Metric.closedBall (WithLp.toLp 2 ![(0 : ℝ), -(1 / 8)]) r_patch →
            ∀ v : ClosedD2,
              S_finger (euc2ProdToEuc4 (ξ, v.1)) =
                WithLp.toLp 2 ![1 + 8 * s₀ * (ξ 1 + 1 / 8), (3 / (2 * r₀)) * ξ 0,
                  σ₀ * ε_v * v.1 0, -s₀ - ε_v * v.1 1]) ∧
          (∀ ξ : ClosedD2,
            ξ.1 ∉ Metric.closedBall (WithLp.toLp 2 ![(0 : ℝ), 1 / 8]) r_patch →
            ξ.1 ∉ Metric.closedBall (WithLp.toLp 2 ![(0 : ℝ), -(1 / 8)]) r_patch →
            ∀ v : ClosedD2,
              S_finger (handleToEuc4 (ξ, v)) 0 = 1 → 1 < |S_finger (handleToEuc4 (ξ, v)) 1|) ∧
          (∀ ξ : Euc 2, |ξ 0| ≤ r_patch → |ξ 1| ≤ 1 / 16 →
            S_finger (euc2ProdToEuc4 (ξ, 0)) =
              WithLp.toLp 2 ![1 + 2 * δ, (3 / (2 * r₀)) * ξ 0, 0, 8 * s₀ * ξ 1] ∧
            ∀ v : ClosedD2, 1 + δ / 2 ≤ S_finger (euc2ProdToEuc4 (ξ, v.1)) 0) := by
  intro r₀ r_patch
  set Δ := δ / (8 * s₀)
  have hr₀_pos : 0 < r₀ := div_pos hδ (by linarith)
  have hΔ_small : 2 * Δ < 1 / 256 := by
    dsimp only [Δ]; rw [show 2 * (δ / (8 * s₀)) = δ / (4 * s₀) by ring, div_lt_iff₀ (by linarith)]; linarith
  have hH := swFPatchH_properties hs hδ hδs
  have hG := swFPatchG_properties hs hδ hδs
  have hdH_cd := swFPatch_contDiff_deriv (swFPatchH_contDiff s₀ δ)
  have hdG_cd := swFPatch_contDiff_deriv (swFPatchG_contDiff s₀ δ)
  have hddH_cd := swFPatch_contDiff_deriv hdH_cd
  have hddG_cd := swFPatch_contDiff_deriv hdG_cd
  let μ : ℝ → ℝ := swFPatchBump1D (3 * r₀ / 4) (7 * r₀ / 8)
  let νr : Euc 2 → ℝ := fun ξ => (1 - μ (ξ 0)) + μ (ξ 0) * (deriv (swFPatchG s₀ δ) (ξ 1) / (8 * s₀))
  let νn : Euc 2 → ℝ := fun ξ => -(μ (ξ 0) * (deriv (swFPatchH s₀ δ) (ξ 1) / (8 * s₀)))
  let dνr : Euc 2 → ℝ := fun ξ => μ (ξ 0) * (deriv (deriv (swFPatchG s₀ δ)) (ξ 1) / (8 * s₀))
  let dνn : Euc 2 → ℝ := fun ξ => -(μ (ξ 0) * (deriv (deriv (swFPatchH s₀ δ)) (ξ 1) / (8 * s₀)))
  let D0 : Euc 2 → ℝ := fun ξ =>
    (μ (ξ 0) * deriv (swFPatchH s₀ δ) (ξ 1)) ^ 2 +
      ((1 - μ (ξ 0)) * (8 * s₀) + μ (ξ 0) * deriv (swFPatchG s₀ δ) (ξ 1)) ^ 2
  let E_err : Euc 2 → ℝ := fun ξ => dνr ξ * νn ξ - dνn ξ * νr ξ
  let K_Q : Set (Euc 2) := {ξ : Euc 2 | |ξ 0| ≤ r₀ ∧ |ξ 1| ≤ 1 / 4}
  have hKQ_cpt : IsCompact K_Q := by
    have hEq : K_Q = (EuclideanSpace.equiv (Fin 2) ℝ).symm ''
        Set.pi Set.univ (fun i : Fin 2 => match i with | 0 => Set.Icc (-r₀) r₀ | 1 => Set.Icc (-(1 / 4 : ℝ)) (1 / 4)) := by
      ext ξ; constructor
      · intro h; refine ⟨fun i => ξ i, fun i _ => ?_, by ext i; rfl⟩
        fin_cases i; exact abs_le.mp h.1; exact abs_le.mp h.2
      · rintro ⟨f, hf, rfl⟩; exact ⟨abs_le.mpr (hf 0 trivial), abs_le.mpr (hf 1 trivial)⟩
    rw [hEq]
    exact (isCompact_univ_pi fun i => by fin_cases i <;> exact isCompact_Icc).image
      (EuclideanSpace.equiv (Fin 2) ℝ).symm.continuous
  have hKQ_ne : K_Q.Nonempty := ⟨0, by simp [K_Q, hr₀_pos.le]⟩
  have hD0_pos : ∀ ξ : Euc 2, 0 < D0 ξ := fun ξ => by
    have hμ := swFPatchBump1D_bounds (3 * r₀ / 4) (7 * r₀ / 8) (ξ 0)
    by_cases hH0 : deriv (swFPatchH s₀ δ) (ξ 1) = 0
    · have hG_pos : 0 < deriv (swFPatchG s₀ δ) (ξ 1) := by
        by_cases hp : |ξ 1 - 1 / 8| ≤ Δ
        · exfalso; linarith [swFPatch_deriv_H_posWall hs hδ hδs (ξ 1) hp]
        · by_cases hn : |ξ 1 + 1 / 8| ≤ Δ
          · exfalso; linarith [swFPatch_deriv_H_negWall hs hδ hδs (ξ 1) hn]
          · exact hG.2.2.2.2.1 (ξ 1) (not_le.mp hp) (not_le.mp hn)
      have hterm : 0 < (1 - μ (ξ 0)) * (8 * s₀) + μ (ξ 0) * deriv (swFPatchG s₀ δ) (ξ 1) := by
        rcases eq_or_lt_of_le hμ.1 with h0 | hpos
        · dsimp only [μ]; rw [← h0]; linarith
        · nlinarith
      dsimp only [D0]; positivity
    · rcases eq_or_lt_of_le hμ.1 with h0 | hpos
      · dsimp only [D0, μ]; rw [← h0]; simp only [sub_zero, one_mul, zero_mul, add_zero]; positivity
      · have : 0 < (μ (ξ 0) * deriv (swFPatchH s₀ δ) (ξ 1)) ^ 2 := sq_pos_of_ne_zero (mul_ne_zero hpos.ne' hH0)
        dsimp only [D0]; linarith [sq_nonneg ((1 - μ (ξ 0)) * (8 * s₀) + μ (ξ 0) * deriv (swFPatchG s₀ δ) (ξ 1))]
  have hc0 : Continuous (fun ξ : Euc 2 => ξ 0) := (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous
  have hc1 : Continuous (fun ξ : Euc 2 => ξ 1) := (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).continuous
  have hμ_cont : Continuous (fun ξ : Euc 2 => μ (ξ 0)) := (swFPatchBump1D_contDiff _ _).continuous.comp hc0
  have hνr_cont : Continuous νr :=
    (continuous_const.sub hμ_cont).add (hμ_cont.mul ((hdG_cd.continuous.comp hc1).div_const _))
  have hνn_cont : Continuous νn := (hμ_cont.mul ((hdH_cd.continuous.comp hc1).div_const _)).neg
  have hD0_cont : Continuous D0 :=
    ((hμ_cont.mul (hdH_cd.continuous.comp hc1)).pow 2).add
      ((((continuous_const.sub hμ_cont).mul continuous_const).add (hμ_cont.mul (hdG_cd.continuous.comp hc1))).pow 2)
  have hE_cont : Continuous E_err :=
    ((hμ_cont.mul ((hddG_cd.continuous.comp hc1).div_const _)).mul hνn_cont).sub
      (((hμ_cont.mul ((hddH_cd.continuous.comp hc1).div_const _)).neg).mul hνr_cont)
  obtain ⟨ξ_min, _, hmin_D0⟩ := hKQ_cpt.exists_isMinOn hKQ_ne hD0_cont.continuousOn
  obtain ⟨ξ_E, _, hmax_E⟩ := hKQ_cpt.exists_isMaxOn hKQ_ne hE_cont.abs.continuousOn
  obtain ⟨ξ_r, _, hmax_r⟩ := hKQ_cpt.exists_isMaxOn hKQ_ne hνr_cont.abs.continuousOn
  obtain ⟨ξ_n, _, hmax_n⟩ := hKQ_cpt.exists_isMaxOn hKQ_ne hνn_cont.abs.continuousOn
  let c0 : ℝ := D0 ξ_min / (8 * s₀)
  have hc0_pos : 0 < c0 := div_pos (hD0_pos ξ_min) (by linarith)
  let ME : ℝ := |E_err ξ_E| + 1
  let Mν : ℝ := max |νr ξ_r| |νn ξ_n| + 1
  have hME_pos : 0 < ME := by dsimp [ME]; linarith [abs_nonneg (E_err ξ_E)]
  have hMν_pos : 0 < Mν := by dsimp [Mν]; linarith [abs_nonneg (νr ξ_r), le_max_left |νr ξ_r| |νn ξ_n|]
  let ε_max : ℝ := min (δ / 4) (min (c0 / (2 * ME)) (min (δ / (2 * Mν)) (s₀ / (2 * Mν))))
  have hεmax_pos : 0 < ε_max :=
    lt_min (by positivity) (lt_min (by positivity) (lt_min (by positivity) (by positivity)))
  refine ⟨ε_max, hεmax_pos, min_le_left _ _, fun ε_v hεv0 hεv_le => ?_⟩
  have hεv_δ4 : ε_v ≤ δ / 4 := hεv_le.trans (min_le_left _ _)
  have hεv_c0 : ε_v ≤ c0 / (2 * ME) := hεv_le.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hεv_δν : ε_v ≤ δ / (2 * Mν) :=
    hεv_le.trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
  have hεv_sν : ε_v ≤ s₀ / (2 * Mν) :=
    hεv_le.trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))
  have hσ_ne : σ₀ ≠ 0 := by rcases hσ with rfl | rfl <;> norm_num
  have hν_bd (ξ : Euc 2) (hξ : ξ ∈ K_Q) (v3 : ℝ) (hv3 : |v3| ≤ 1) :
      |ε_v * νr ξ * v3| ≤ δ / 2 ∧ |ε_v * νn ξ * v3| ≤ s₀ / 2 := by
    have hr1 : |νr ξ| ≤ |νr ξ_r| := hmax_r hξ
    have hn1 : |νn ξ| ≤ |νn ξ_n| := hmax_n hξ
    have hr_le : |νr ξ| ≤ Mν := by dsimp only [Mν]; linarith [le_max_left |νr ξ_r| |νn ξ_n|]
    have hn_le : |νn ξ| ≤ Mν := by dsimp only [Mν]; linarith [le_max_right |νr ξ_r| |νn ξ_n|]
    have hδ2 : ε_v * Mν ≤ δ / 2 := by
      have := (le_div_iff₀ (by positivity : (0 : ℝ) < 2 * Mν)).mp hεv_δν; linarith
    have hs2 : ε_v * Mν ≤ s₀ / 2 := by
      have := (le_div_iff₀ (by positivity : (0 : ℝ) < 2 * Mν)).mp hεv_sν; linarith
    constructor
    · rw [abs_mul, abs_mul, abs_of_pos hεv0]
      have h0 : |νr ξ| * |v3| ≤ Mν * 1 := mul_le_mul hr_le hv3 (abs_nonneg v3) hMν_pos.le
      nlinarith [mul_le_mul_of_nonneg_left h0 hεv0.le]
    · rw [abs_mul, abs_mul, abs_of_pos hεv0]
      have h0 : |νn ξ| * |v3| ≤ Mν * 1 := mul_le_mul hn_le hv3 (abs_nonneg v3) hMν_pos.le
      nlinarith [mul_le_mul_of_nonneg_left h0 hεv0.le]
  have hν_bd54 (ξ : Euc 2) (hξ0 : |ξ 0| ≤ r₀) (hξ1 : |ξ 1| ≤ 1 / 4) (v3 : ℝ) (hv3 : |v3| ≤ 5 / 4) :
      |ε_v * νr ξ * v3| ≤ 5 * δ / 8 ∧ |ε_v * νn ξ * v3| ≤ 5 * s₀ / 8 := by
    have hξ : ξ ∈ K_Q := ⟨hξ0, hξ1⟩
    have hr1 : |νr ξ| ≤ |νr ξ_r| := hmax_r hξ
    have hn1 : |νn ξ| ≤ |νn ξ_n| := hmax_n hξ
    have hr_le : |νr ξ| ≤ Mν := by dsimp only [Mν]; linarith [le_max_left |νr ξ_r| |νn ξ_n|]
    have hn_le : |νn ξ| ≤ Mν := by dsimp only [Mν]; linarith [le_max_right |νr ξ_r| |νn ξ_n|]
    have hδ2 : ε_v * Mν ≤ δ / 2 := by
      have := (le_div_iff₀ (by positivity : (0 : ℝ) < 2 * Mν)).mp hεv_δν; linarith
    have hs2 : ε_v * Mν ≤ s₀ / 2 := by
      have := (le_div_iff₀ (by positivity : (0 : ℝ) < 2 * Mν)).mp hεv_sν; linarith
    constructor
    · rw [abs_mul, abs_mul, abs_of_pos hεv0]
      have h0 : |νr ξ| * |v3| ≤ Mν * (5 / 4) := mul_le_mul hr_le hv3 (abs_nonneg v3) hMν_pos.le
      nlinarith [mul_le_mul_of_nonneg_left h0 hεv0.le]
    · rw [abs_mul, abs_mul, abs_of_pos hεv0]
      have h0 : |νn ξ| * |v3| ≤ Mν * (5 / 4) := mul_le_mul hn_le hv3 (abs_nonneg v3) hMν_pos.le
      nlinarith [mul_le_mul_of_nonneg_left h0 hεv0.le]
  refine ⟨swFPatchFingerGlob s₀ δ a_w a_n σ₀ ε_v,
    swFPatchFingerGlob_contDiff hs hδ hδs haw0 haw1 han0 hans hεv0 hεv_δ4,
    ?_,
    swFPatchFingerGlob_bdy hs hδ hδs haw0 han0 hεv0 hεv_δ4,
    swFPatchFingerGlob_box hs hδ hδs haw0 haw1 han0 hans hσ hεv0 hεv_δ4 hν_bd54,
    swFPatchFingerGlob_nohit hs hδ hδs haw0 haw1 han0 hans,
    swFPatchFingerGlob_posWall hs hδ hδs,
    swFPatchFingerGlob_negWall hs hδ hδs,
    swFPatchFingerGlob_outWall hs hδ hδs hεv0 hεv_δ4 (fun ξ h0 h1 v3 hv3 => (hν_bd ξ ⟨h0, h1⟩ v3 hv3).1),
    ?_⟩
  · -- `Bijective fderiv` on `ClosedD2 × ClosedD2`:
    intro ξ v
    let z := handleToEuc4 (ξ, v)
    have hz3_le : |z 3| ≤ 1 := (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le v.1 1).trans (mem_closedBall_zero_iff.mp v.2)
    by_cases hQ : |z 0| < r₀ ∧ |z 1| < 1 / 4
    · have hO : IsOpen {w : Euc4 | |w 0| < r₀ ∧ |w 1| < 1 / 4 ∧ |w 3| < 5 / 4} :=
        (isOpen_lt (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 4)).continuous.abs continuous_const).inter
          ((isOpen_lt (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 4)).continuous.abs continuous_const).inter
            (isOpen_lt (EuclideanSpace.proj (𝕜 := ℝ) (3 : Fin 4)).continuous.abs continuous_const))
      have hev : swFPatchFingerGlob s₀ δ a_w a_n σ₀ ε_v =ᶠ[𝓝 z] swFPatchPushQ s₀ δ σ₀ ε_v :=
        Filter.eventually_of_mem (hO.mem_nhds ⟨hQ.1, hQ.2, by linarith⟩) fun w hw => by
          rw [swFPatchFingerGlob_eq_raw _ _ _ _ _ _ hw.2.2.le]
          have hw0 : |w 0| < δ / (16 * s₀) := hw.1
          have hw1 : |w 1| < 1 / 4 := hw.2.1
          unfold swFPatchFingerRaw; simp only [hw0, hw1, and_self, ↓reduceIte]
      rw [hev.fderiv_eq]
      apply swFPatchPushQ_bijective_fderiv hs hδ hσ_ne hεv0 z
      let ξz : Euc 2 := WithLp.toLp 2 ![z 0, z 1]
      have hξQ : ξz ∈ K_Q := ⟨hQ.1.le, hQ.2.le⟩
      have hcalc :
          (μ (z 0) * deriv (swFPatchH s₀ δ) (z 1) + ε_v * dνr ξz * z 3) * (ε_v * νn ξz) -
          (ε_v * νr ξz) * ((1 - μ (z 0)) * (8 * s₀) + μ (z 0) * deriv (swFPatchG s₀ δ) (z 1) + ε_v * dνn ξz * z 3) =
          ε_v * (-(D0 ξz / (8 * s₀)) + ε_v * z 3 * E_err ξz) := by
        simp only [D0, E_err, νr, νn, dνr, dνn, ξz, μ, Matrix.cons_val_zero, Matrix.cons_val_one]
        field_simp [(by linarith : 8 * s₀ ≠ 0)]; ring
      have hD_ge : c0 ≤ D0 ξz / (8 * s₀) := div_le_div_of_nonneg_right (hmin_D0 hξQ) (by linarith)
      have hE1 : |E_err ξz| ≤ |E_err ξ_E| := hmax_E hξQ
      have hE_le : |E_err ξz| ≤ ME := by dsimp only [ME]; linarith
      have hpert : |ε_v * z 3 * E_err ξz| ≤ c0 / 2 := by
        rw [abs_mul, abs_mul, abs_of_pos hεv0]
        have h1 : |z 3| * |E_err ξz| ≤ 1 * ME := mul_le_mul hz3_le hE_le (abs_nonneg _) zero_le_one
        have h2 : ε_v * ME ≤ c0 / 2 := by
          have := (le_div_iff₀ (by positivity : (0 : ℝ) < 2 * ME)).mp hεv_c0; linarith
        nlinarith [mul_le_mul_of_nonneg_left h1 hεv0.le]
      exact ne_of_lt (hcalc ▸ mul_neg_of_pos_of_neg hεv0 (by linarith [(abs_le.mp hpert).2]))
    · have hbdy : 7 * r₀ / 8 < |z 0| ∨ 7 / 32 < |z 1| := by
        by_contra hnot; push Not at hnot; exact hQ ⟨by linarith, by linarith⟩
      have hO : IsOpen {w : Euc4 | |w 3| < 5 / 4 ∧ (7 * r₀ / 8 < |w 0| ∨ 7 / 32 < |w 1|)} :=
        (isOpen_lt (EuclideanSpace.proj (𝕜 := ℝ) (3 : Fin 4)).continuous.abs continuous_const).inter
          ((isOpen_lt continuous_const (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 4)).continuous.abs).union
            (isOpen_lt continuous_const (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 4)).continuous.abs))
      let S1 : Euc4 → Euc4 := swFPatchStretch4D s₀ δ a_w a_n ∘ swFPatchS0 δ a_w a_n σ₀ ε_v
      have hev : swFPatchFingerGlob s₀ δ a_w a_n σ₀ ε_v =ᶠ[𝓝 z] S1 :=
        Filter.eventually_of_mem (hO.mem_nhds ⟨by linarith, hbdy⟩) fun w hw => by
          rw [swFPatchFingerGlob_eq_raw _ _ _ _ _ _ hw.1.le]; unfold swFPatchFingerRaw; split_ifs with hQw
          · exact swFPatchPushQ_eq_S1_bdy hs hδ hδs haw0 han0 hεv0 hεv_δ4 hQw.1.le hQw.2.le (by linarith [hw.1])
              (hw.2.elim (fun h => Or.inl h.le) (fun h => Or.inr h.le))
          · rfl
      rw [hev.fderiv_eq]
      have hStr := swFPatchStretch4D_diffeo hs hδ hδs haw0 haw1 han0 hans
      rw [show S1 = swFPatchStretch4D s₀ δ a_w a_n ∘ swFPatchS0 δ a_w a_n σ₀ ε_v from rfl,
        fderiv_comp z (hStr.1.differentiable (by simp) _)
          ((swFPatchS0_contDiff δ a_w a_n σ₀ ε_v).differentiable (by simp) z)]
      exact (hStr.2 _).comp (swFPatchS0_bijective_fderiv haw0.ne' han0.ne' hσ_ne hεv0.ne' z)
  · -- Exact affine plateau core & `r ≥ 1 + δ/2` on `|ξ 0| ≤ r_patch ∧ |ξ 1| ≤ 1/16`:
    intro ξ h0 h1
    have hQ : |ξ 0| < r₀ ∧ |ξ 1| < 1 / 4 := ⟨h0.trans_lt (by dsimp [r_patch]; linarith), h1.trans_lt (by norm_num)⟩
    have hμ1 : μ (ξ 0) = 1 := swFPatchBump1D_one (by linarith) (by linarith) h0
    have hH4 : swFPatchH s₀ δ (ξ 1) = 4 * δ := hH.2.1 (ξ 1) (by linarith)
    have hG_lin : swFPatchG s₀ δ (ξ 1) = 8 * s₀ * ξ 1 :=
      hG.2.2.1 (ξ 1)
        (by rcases abs_le.mp h1 with ⟨_, hhi⟩; rw [abs_of_neg (by linarith)]; linarith)
        (by rcases abs_le.mp h1 with ⟨hlo, _⟩; rw [abs_of_pos (by linarith)]; linarith)
    refine ⟨?_, fun v => ?_⟩
    · rw [swFPatchFingerGlob_eq_raw _ _ _ _ _ _ (by change |(0 : ℝ)| ≤ 5 / 4; norm_num)]
      have hQ0 : |euc2ProdToEuc4 (ξ, (0 : Euc 2)) 0| < δ / (16 * s₀) ∧ |euc2ProdToEuc4 (ξ, (0 : Euc 2)) 1| < 1 / 4 := hQ
      have hraw : swFPatchFingerRaw s₀ δ a_w a_n σ₀ ε_v (euc2ProdToEuc4 (ξ, 0)) =
          swFPatchPushQ s₀ δ σ₀ ε_v (euc2ProdToEuc4 (ξ, 0)) := by
        unfold swFPatchFingerRaw; simp only [hQ0.1, hQ0.2, and_self, ↓reduceIte]
      rw [hraw]
      ext i; fin_cases i
      · change 1 - 2 * δ + μ (ξ 0) * swFPatchH s₀ δ (ξ 1) + _ * 0 = 1 + 2 * δ; rw [hμ1, hH4]; ring
      · rfl
      · change σ₀ * ε_v * 0 = 0; ring
      · change (1 - μ (ξ 0)) * (8 * s₀ * ξ 1) + μ (ξ 0) * swFPatchG s₀ δ (ξ 1) + _ * 0 = 8 * s₀ * ξ 1
        rw [hμ1, hG_lin]; ring
    · have hv1 : |v.1 1| ≤ 1 := (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le v.1 1).trans (mem_closedBall_zero_iff.mp v.2)
      have hν := hν_bd ξ ⟨hQ.1.le, hQ.2.le⟩ (v.1 1) hv1
      rw [swFPatchFingerGlob_eq_raw _ _ _ _ _ _ (by change |v.1 1| ≤ 5 / 4; linarith)]
      have hQv : |euc2ProdToEuc4 (ξ, v.1) 0| < δ / (16 * s₀) ∧ |euc2ProdToEuc4 (ξ, v.1) 1| < 1 / 4 := hQ
      have hraw : swFPatchFingerRaw s₀ δ a_w a_n σ₀ ε_v (euc2ProdToEuc4 (ξ, v.1)) =
          swFPatchPushQ s₀ δ σ₀ ε_v (euc2ProdToEuc4 (ξ, v.1)) := by
        unfold swFPatchFingerRaw; simp only [hQv.1, hQv.2, and_self, ↓reduceIte]
      rw [hraw]
      change 1 + δ / 2 ≤ 1 - 2 * δ + μ (ξ 0) * swFPatchH s₀ δ (ξ 1) + ε_v * νr ξ * v.1 1
      rw [hμ1, one_mul, hH4]; linarith [(abs_le.mp hν.1).1]

end TwoWallFingerMap

#print axioms swFPatch_euc4_2wall_finger_replace

end Poincare4DModern.Core
