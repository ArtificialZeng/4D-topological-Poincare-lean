/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_SwAlphaBody_07_ActualPartnerTubeAndTwoFlankFingerPush4D
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_SwFinal_GroupA4_UnifiedABPerCrossingPack4D

set_option maxSynthPendingDepth 3

noncomputable section


/-!
# Step 1 Slice A3a: Pure-Euclidean `Σ`-Straightening Shear (`SwFinal_99B_Step1SigmaGraphA_4D`)
(`BKKPR15_16Stage4_SwarmP1AF3_SwFinal_99B_Step1SigmaGraphA_4D`)

Zero-`SwFinal_99B`-dependency pure Euclidean building blocks for the unified `#620`/`#624`/`#625`
2-Stage `Ψ_sig` architecture:
- `s1sg_snd_norm_sq`, `s1sg_plateau_deriv_bound`, `s1sg_bump1D_deriv_bound`
- **`s1sg_graphStraightenShear`**: compactly-supported `SmoothEucDiffeo 4` shear `Ψ_sig`
  straightening any small `C^∞` graph `(c₁ + g₁, g₃)` onto `{w 1 = c₁ ∧ w 3 = 0}` on
  `|w 0| ≤ 1/8, 1 + δ_lo ≤ w 2 ≤ 45/32`, fixing `{‖snd4 w‖ ≤ 1} ∪ {3/8 ≤ |w 1|} ∪ {1/32 ≤ |w 3|}`.

All declarations depend strictly on `[propext, Classical.choice, Quot.sound]`.
-/

set_option autoImplicit false
set_option linter.unusedVariables true
set_option maxHeartbeats 1800000
set_option maxRecDepth 4096

noncomputable section

namespace Poincare4DModern.Core

open Set Metric Topology Function Filter
open Poincare4DModern.DiffTop
open scoped Manifold ContDiff Classical

section SigmaGraphEucA

lemma s1sg_snd_norm_sq (z : Euc4) :
    ‖euc4SndCLM z‖ ^ 2 = (z 2) ^ 2 + (z 3) ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
  simp [euc4SndCLM, euc4ToEuc2Prod, Real.norm_eq_abs, sq_abs]

lemma s1sg_plateau_deriv_bound {a b : ℝ} (ha : 0 ≤ a) (hab : a < b) :
    ∃ M : ℝ, 0 < M ∧ ∀ t : ℝ, |deriv (swBBPushPlateau1D a b) t| ≤ M := by
  have hcd : ContDiff ℝ ∞ (swBBPushPlateau1D a b) := swBBPushPlateau1D_contDiff a b
  have hcont : Continuous (fun t : ℝ => |deriv (swBBPushPlateau1D a b) t|) :=
    (hcd.continuous_deriv (by simp)).abs
  obtain ⟨t₀, _, ht₀⟩ := (isCompact_Icc (a := -(b + 1)) (b := b + 1)).exists_isMaxOn
    (Set.nonempty_Icc.mpr (by linarith)) hcont.continuousOn
  refine ⟨max 1 |deriv (swBBPushPlateau1D a b) t₀|, lt_of_lt_of_le zero_lt_one (le_max_left _ _), fun t => ?_⟩
  by_cases ht : |t| ≤ b + 1
  · exact (ht₀ (abs_le.mp ht)).trans (le_max_right _ _)
  · push Not at ht
    have hloc : swBBPushPlateau1D a b =ᶠ[nhds t] fun _ => (0 : ℝ) := by
      filter_upwards [(isOpen_lt continuous_const continuous_abs).mem_nhds (by linarith : b < |t|)] with s hs
      exact swBBPushPlateau1D_zero_of_ge ha hab hs.le
    rw [hloc.deriv_eq, deriv_const, abs_zero]
    exact le_trans zero_le_one (le_max_left _ _)

lemma s1sg_bump1D_deriv_bound {a b δ : ℝ} (hab : a ≤ b) (hδ : 0 < δ) :
    ∃ M : ℝ, 0 < M ∧ ∀ t : ℝ, |deriv (swV3BGlue04Bump1D a b δ) t| ≤ M := by
  have hcd : ContDiff ℝ ∞ (swV3BGlue04Bump1D a b δ) := swV3BGlue04Bump1D_contDiff a b δ
  have hcont : Continuous (fun t : ℝ => |deriv (swV3BGlue04Bump1D a b δ) t|) :=
    (hcd.continuous_deriv (by simp)).abs
  obtain ⟨t₀, _, ht₀⟩ := (isCompact_Icc (a := a - δ - 1) (b := b + δ + 1)).exists_isMaxOn
    (Set.nonempty_Icc.mpr (by linarith)) hcont.continuousOn
  refine ⟨max 1 |deriv (swV3BGlue04Bump1D a b δ) t₀|, lt_of_lt_of_le zero_lt_one (le_max_left _ _), fun t => ?_⟩
  by_cases ht : a - δ - 1 ≤ t ∧ t ≤ b + δ + 1
  · exact (ht₀ ht).trans (le_max_right _ _)
  · have hloc : swV3BGlue04Bump1D a b δ =ᶠ[nhds t] fun _ => (0 : ℝ) := by
      have hlt : t < a - δ ∨ b + δ < t := by
        by_contra h; push Not at h; exact ht ⟨by linarith, by linarith⟩
      rcases hlt with hL | hR
      · filter_upwards [(isOpen_lt continuous_id continuous_const).mem_nhds hL] with s hs
        exact swV3BGlue04Bump1D_eq_zero hδ (Or.inl hs.le)
      · filter_upwards [(isOpen_lt continuous_const continuous_id).mem_nhds hR] with s hs
        exact swV3BGlue04Bump1D_eq_zero hδ (Or.inr hs.le)
    rw [hloc.deriv_eq, deriv_const, abs_zero]
    exact le_trans zero_le_one (le_max_left _ _)

/-- **Theorem 1 (`s1sg_graphStraightenShear`)**:
Compactly-supported `SmoothEucDiffeo 4` shear `Ψ_sig` straightening the graph `(c₁ + g₁, g₃)` onto
`{w 1 = c₁ ∧ w 3 = 0}` on `|w 0| ≤ 1/8, 1 + δ_lo ≤ w 2 ≤ 45/32`, while fixing
`{‖snd4 w‖ ≤ 1} ∪ {3/8 ≤ |w 1|} ∪ {1/32 ≤ |w 3|}` pointwise. -/
theorem s1sg_graphStraightenShear
    {c₁ : ℝ} (hc1 : |c₁| ≤ 57 / 200) :
    ∃ ε_shear : ℝ, 0 < ε_shear ∧ ε_shear ≤ 1 / 4096 ∧
      ∀ (g₁ g₃ : ℝ × ℝ → ℝ) (_ : ContDiff ℝ ∞ g₁) (_ : ContDiff ℝ ∞ g₃)
        (_ : ∀ p, |g₁ p| ≤ ε_shear) (_ : ∀ p, |g₃ p| ≤ ε_shear)
        {δ_lo : ℝ} (_ : 0 < δ_lo) (_ : δ_lo ≤ 1 / 32),
        let B_sig : Set Euc4 := {w : Euc4 | |w 0| < 5 / 32 ∧ |w 1 - c₁| < 1 / 32 ∧
          1 + δ_lo / 2 < w 2 ∧ w 2 < 47 / 32 ∧ |w 3| < 1 / 32}
        ∃ Ψ_sig : SmoothEucDiffeo 4,
          B_sig ⊆ swFinalGroupA4Usub ∧
          MapsTo Ψ_sig.toEquiv swFinalGroupA4Usub swFinalGroupA4Usub ∧
          MapsTo Ψ_sig.toEquiv.symm swFinalGroupA4Usub swFinalGroupA4Usub ∧
          (∀ w : Euc4, Ψ_sig.toEquiv w 0 = w 0 ∧ Ψ_sig.toEquiv w 2 = w 2) ∧
          (∀ w : Euc4, w ∉ B_sig → Ψ_sig.toEquiv w = w) ∧
          (∀ w : Euc4, (‖euc4SndCLM w‖ ≤ 1 ∨ 3 / 8 ≤ |w 1| ∨ 1 / 32 ≤ |w 3| ∨
            w 2 ≤ 1 + δ_lo / 2 ∨ 47 / 32 ≤ w 2) → Ψ_sig.toEquiv w = w) ∧
          (∀ w : Euc4, |w 0| ≤ 1 / 8 → 1 + δ_lo ≤ w 2 → w 2 ≤ 45 / 32 →
            Ψ_sig.toEquiv (WithLp.toLp 2 ![w 0, c₁, w 2, 0]) =
              WithLp.toLp 2 ![w 0, c₁ + g₁ (w 0, w 2), w 2, g₃ (w 0, w 2)]) ∧
          (∀ w : Euc4, |Ψ_sig.toEquiv w 1 - w 1| ≤ ε_shear ∧ |Ψ_sig.toEquiv w 3 - w 3| ≤ ε_shear) ∧
          (∀ w : Euc4, ‖euc4SndCLM (Ψ_sig.toEquiv w)‖ ≤ 1 ↔ ‖euc4SndCLM w‖ ≤ 1) := by
  obtain ⟨M_β, hM0, hM_bd⟩ := s1sg_plateau_deriv_bound (a := 1 / 64) (b := 1 / 32) (by norm_num) (by norm_num)
  refine ⟨min (1 / 4096) (1 / (4 * M_β)), lt_min (by norm_num) (by positivity), min_le_left _ _, ?_⟩
  intro g₁ g₃ hg₁_cd hg₃_cd hg₁_bd hg₃_bd δ_lo hδ0 hδ_hi B_sig
  set ε_s : ℝ := min (1 / 4096) (1 / (4 * M_β))
  have hε_4096 : ε_s ≤ 1 / 4096 := min_le_left _ _
  have hε_M : ε_s ≤ 1 / (4 * M_β) := min_le_right _ _
  have hproj (k : Fin 4) : ContDiff ℝ ∞ (fun w : Euc4 => w k) := (EuclideanSpace.proj (𝕜 := ℝ) k).contDiff
  let β₀ : ℝ → ℝ := swBBPushPlateau1D (1 / 8) (5 / 32)
  let β₁ : ℝ → ℝ := swBBPushPlateau1D (1 / 64) (1 / 32)
  let β₂ : ℝ → ℝ := swV3BGlue04Bump1D (1 + δ_lo) (45 / 32) (δ_lo / 2)
  let χ (w : Euc4) : ℝ := β₀ (w 0) * β₁ (w 1 - c₁) * β₂ (w 2) * β₁ (w 3)
  have hβ0_b (t : ℝ) : 0 ≤ β₀ t ∧ β₀ t ≤ 1 := swBBPushPlateau1D_bounds _ _ t
  have hβ1_b (t : ℝ) : 0 ≤ β₁ t ∧ β₁ t ≤ 1 := swBBPushPlateau1D_bounds _ _ t
  have hβ2_b (t : ℝ) : 0 ≤ β₂ t ∧ β₂ t ≤ 1 := swV3BGlue04Bump1D_bounds _ _ _ t
  have hχ_cd : ContDiff ℝ ∞ χ :=
    ((((swBBPushPlateau1D_contDiff _ _).comp (hproj 0)).mul
      ((swBBPushPlateau1D_contDiff _ _).comp ((hproj 1).sub contDiff_const))).mul
      ((swV3BGlue04Bump1D_contDiff _ _ _).comp (hproj 2))).mul
      ((swBBPushPlateau1D_contDiff _ _).comp (hproj 3))
  have hχ_bd (w : Euc4) : 0 ≤ χ w ∧ χ w ≤ 1 := by
    have h0 := hβ0_b (w 0); have h1 := hβ1_b (w 1 - c₁); have h2 := hβ2_b (w 2); have h3 := hβ1_b (w 3)
    have h01 : 0 ≤ β₀ (w 0) * β₁ (w 1 - c₁) ∧ β₀ (w 0) * β₁ (w 1 - c₁) ≤ 1 := ⟨mul_nonneg h0.1 h1.1, by nlinarith⟩
    have h012 : 0 ≤ β₀ (w 0) * β₁ (w 1 - c₁) * β₂ (w 2) ∧ β₀ (w 0) * β₁ (w 1 - c₁) * β₂ (w 2) ≤ 1 :=
      ⟨mul_nonneg h01.1 h2.1, by nlinarith⟩
    exact ⟨mul_nonneg h012.1 h3.1, by nlinarith⟩
  have hχ_zero (w : Euc4) (hw : w ∉ B_sig) : χ w = 0 := by
    have hnot : 5 / 32 ≤ |w 0| ∨ 1 / 32 ≤ |w 1 - c₁| ∨ w 2 ≤ 1 + δ_lo / 2 ∨ 47 / 32 ≤ w 2 ∨ 1 / 32 ≤ |w 3| := by
      by_contra h; push Not at h; exact hw ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2⟩
    dsimp only [χ, β₀, β₁, β₂]
    rcases hnot with h | h | h | h | h
    · rw [swBBPushPlateau1D_zero_of_ge (a := 1 / 8) (b := 5 / 32) (by norm_num) (by norm_num) h]; ring
    · rw [swBBPushPlateau1D_zero_of_ge (a := 1 / 64) (b := 1 / 32) (by norm_num) (by norm_num) h]; ring
    · rw [swV3BGlue04Bump1D_eq_zero (a := 1 + δ_lo) (b := 45 / 32) (δ := δ_lo / 2) (half_pos hδ0) (Or.inl (by linarith))]; ring
    · rw [swV3BGlue04Bump1D_eq_zero (a := 1 + δ_lo) (b := 45 / 32) (δ := δ_lo / 2) (half_pos hδ0) (Or.inr (by linarith))]; ring
    · rw [swBBPushPlateau1D_zero_of_ge (a := 1 / 64) (b := 1 / 32) (by norm_num) (by norm_num) h]; ring
  have hg_cd' (g : ℝ × ℝ → ℝ) (hg : ContDiff ℝ ∞ g) : ContDiff ℝ ∞ (fun w : Euc4 => g (w 0, w 2)) :=
    hg.comp ((hproj 0).prodMk (hproj 2))
  let F₁ : Euc4 → Euc4 := fun w => WithLp.toLp 2 ![w 0, w 1 + χ w * g₁ (w 0, w 2), w 2, w 3]
  let F₃ : Euc4 → Euc4 := fun w => WithLp.toLp 2 ![w 0, w 1, w 2, w 3 + χ w * g₃ (w 0, w 2)]
  have hF1_cd : ContDiff ℝ ∞ F₁ :=
    (EuclideanSpace.equiv (Fin 4) ℝ).symm.toContinuousLinearEquiv.contDiff.comp (contDiff_pi.mpr fun i => by
      fin_cases i
      · exact hproj 0
      · exact (hproj 1).add (hχ_cd.mul (hg_cd' g₁ hg₁_cd))
      · exact hproj 2
      · exact hproj 3)
  have hF3_cd : ContDiff ℝ ∞ F₃ :=
    (EuclideanSpace.equiv (Fin 4) ℝ).symm.toContinuousLinearEquiv.contDiff.comp (contDiff_pi.mpr fun i => by
      fin_cases i
      · exact hproj 0
      · exact hproj 1
      · exact hproj 2
      · exact (hproj 3).add (hχ_cd.mul (hg_cd' g₃ hg₃_cd)))
  have hF1_oth (w : Euc4) (k : Fin 4) (hk : k ≠ 1) : F₁ w k = w k := by fin_cases k <;> first | rfl | exact (hk rfl).elim
  have hF3_oth (w : Euc4) (k : Fin 4) (hk : k ≠ 3) : F₃ w k = w k := by fin_cases k <;> first | rfl | exact (hk rfl).elim
  have hM_mul (x : ℝ) (hx : |x| ≤ ε_s) (t : ℝ) : |deriv β₁ t * x| ≤ 1 / 4 := by
    rw [abs_mul]
    have h1 := hM_bd t
    have h2 : M_β * ε_s ≤ 1 / 4 := by
      calc M_β * ε_s ≤ M_β * (1 / (4 * M_β)) := mul_le_mul_of_nonneg_left hε_M hM0.le
        _ = 1 / 4 := by field_simp [hM0.ne']
    nlinarith [abs_nonneg (deriv β₁ t), abs_nonneg x]
  have hF1_der (w : Euc4) : (1 / 2 : ℝ) ≤ deriv (fun t : ℝ => F₁ (w + t • EuclideanSpace.single 1 (1 : ℝ)) 1) 0 := by
    let c₀ : ℝ := β₀ (w 0) * β₂ (w 2) * β₁ (w 3)
    have hc0_bd : 0 ≤ c₀ ∧ c₀ ≤ 1 := by
      have h0 := hβ0_b (w 0); have h2 := hβ2_b (w 2); have h3 := hβ1_b (w 3)
      exact ⟨mul_nonneg (mul_nonneg h0.1 h2.1) h3.1, by nlinarith [mul_nonneg h0.1 h2.1]⟩
    have hEq : (fun t : ℝ => F₁ (w + t • EuclideanSpace.single 1 (1 : ℝ)) 1) =
        fun t : ℝ => (w 1 + t) + (c₀ * g₁ (w 0, w 2)) * β₁ (w 1 - c₁ + t) := by
      funext t; change (w 1 + t * 1) + (β₀ (w 0 + t * 0) * β₁ ((w 1 + t * 1) - c₁) *
        β₂ (w 2 + t * 0) * β₁ (w 3 + t * 0)) * g₁ (w 0 + t * 0, w 2 + t * 0) = _
      simp only [mul_zero, add_zero, mul_one, c₀]; ring_nf
    rw [hEq]
    have hd1 : HasDerivAt (fun t : ℝ => w 1 + t) 1 0 := by simpa using (hasDerivAt_id (0 : ℝ)).const_add (w 1)
    have hd2 : HasDerivAt (fun t : ℝ => β₁ (w 1 - c₁ + t)) (deriv β₁ (w 1 - c₁)) 0 := by
      have hb : HasDerivAt β₁ (deriv β₁ (w 1 - c₁ + 0)) (w 1 - c₁ + 0) :=
        ((swBBPushPlateau1D_contDiff (1 / 64) (1 / 32)).differentiable (by simp) _).hasDerivAt
      simpa [Function.comp_def, add_zero] using hb.comp (0 : ℝ) ((hasDerivAt_id (0 : ℝ)).const_add (w 1 - c₁))
    have hder : deriv (fun t : ℝ => (w 1 + t) + (c₀ * g₁ (w 0, w 2)) * β₁ (w 1 - c₁ + t)) 0 =
        1 + c₀ * g₁ (w 0, w 2) * deriv β₁ (w 1 - c₁) := (hd1.add (hd2.const_mul (c₀ * g₁ (w 0, w 2)))).deriv
    rw [hder]
    have hbd := hM_mul (g₁ (w 0, w 2)) (hg₁_bd _) (w 1 - c₁)
    have htri : |c₀ * (deriv β₁ (w 1 - c₁) * g₁ (w 0, w 2))| ≤ 1 / 4 := by
      rw [abs_mul, abs_of_nonneg hc0_bd.1]; nlinarith [abs_nonneg (deriv β₁ (w 1 - c₁) * g₁ (w 0, w 2))]
    linarith [(abs_le.mp htri).1, show c₀ * g₁ (w 0, w 2) * deriv β₁ (w 1 - c₁) = c₀ * (deriv β₁ (w 1 - c₁) * g₁ (w 0, w 2)) by ring]
  have hF3_der (w : Euc4) : (1 / 2 : ℝ) ≤ deriv (fun t : ℝ => F₃ (w + t • EuclideanSpace.single 3 (1 : ℝ)) 3) 0 := by
    let c₀ : ℝ := β₀ (w 0) * β₁ (w 1 - c₁) * β₂ (w 2)
    have hc0_bd : 0 ≤ c₀ ∧ c₀ ≤ 1 := by
      have h0 := hβ0_b (w 0); have h1 := hβ1_b (w 1 - c₁); have h2 := hβ2_b (w 2)
      exact ⟨mul_nonneg (mul_nonneg h0.1 h1.1) h2.1, by nlinarith [mul_nonneg h0.1 h1.1]⟩
    have hEq : (fun t : ℝ => F₃ (w + t • EuclideanSpace.single 3 (1 : ℝ)) 3) =
        fun t : ℝ => (w 3 + t) + (c₀ * g₃ (w 0, w 2)) * β₁ (w 3 + t) := by
      funext t; change (w 3 + t * 1) + (β₀ (w 0 + t * 0) * β₁ ((w 1 + t * 0) - c₁) *
        β₂ (w 2 + t * 0) * β₁ (w 3 + t * 1)) * g₃ (w 0 + t * 0, w 2 + t * 0) = _
      simp only [mul_zero, add_zero, mul_one, c₀]; ring_nf
    rw [hEq]
    have hd1 : HasDerivAt (fun t : ℝ => w 3 + t) 1 0 := by simpa using (hasDerivAt_id (0 : ℝ)).const_add (w 3)
    have hd2 : HasDerivAt (fun t : ℝ => β₁ (w 3 + t)) (deriv β₁ (w 3)) 0 := by
      have hb : HasDerivAt β₁ (deriv β₁ (w 3 + 0)) (w 3 + 0) :=
        ((swBBPushPlateau1D_contDiff (1 / 64) (1 / 32)).differentiable (by simp) _).hasDerivAt
      simpa [Function.comp_def, add_zero] using hb.comp (0 : ℝ) ((hasDerivAt_id (0 : ℝ)).const_add (w 3))
    have hder : deriv (fun t : ℝ => (w 3 + t) + (c₀ * g₃ (w 0, w 2)) * β₁ (w 3 + t)) 0 =
        1 + c₀ * g₃ (w 0, w 2) * deriv β₁ (w 3) := (hd1.add (hd2.const_mul (c₀ * g₃ (w 0, w 2)))).deriv
    rw [hder]
    have hbd := hM_mul (g₃ (w 0, w 2)) (hg₃_bd _) (w 3)
    have htri : |c₀ * (deriv β₁ (w 3) * g₃ (w 0, w 2))| ≤ 1 / 4 := by
      rw [abs_mul, abs_of_nonneg hc0_bd.1]; nlinarith [abs_nonneg (deriv β₁ (w 3) * g₃ (w 0, w 2))]
    linarith [(abs_le.mp htri).1, show c₀ * g₃ (w 0, w 2) * deriv β₁ (w 3) = c₀ * (deriv β₁ (w 3) * g₃ (w 0, w 2)) by ring]
  obtain ⟨Φ₁, hΦ1_eq, hΦ1_cd, hΦ1_inv⟩ := swBBPush_fiberwise_euc4_diffeo 1 hF1_cd hF1_oth (by norm_num) hF1_der
  obtain ⟨Φ₃, hΦ3_eq, hΦ3_cd, hΦ3_inv⟩ := swBBPush_fiberwise_euc4_diffeo 3 hF3_cd hF3_oth (by norm_num) hF3_der
  let Ψ_sig : SmoothEucDiffeo 4 :=
    { toEquiv := Φ₁.toEquiv.trans Φ₃.toEquiv
      contDiff_toFun := hΦ3_cd.comp hΦ1_cd
      contDiff_invFun := hΦ1_inv.comp hΦ3_inv }
  have hB_sub : B_sig ⊆ swFinalGroupA4Usub := fun w hw => by
    refine ⟨hw.1.trans (by norm_num), ?_, ?_⟩
    · have := abs_add_le (w 1 - c₁) c₁; rw [sub_add_cancel] at this; linarith [hw.2.1]
    · have hsq := s1sg_snd_norm_sq w
      have h2 : (w 2) ^ 2 ≤ (47 / 32 : ℝ) ^ 2 := by nlinarith [hw.2.2.1, hw.2.2.2.1]
      have h3 : (w 3) ^ 2 ≤ (1 / 32 : ℝ) ^ 2 := by rw [← sq_abs]; nlinarith [abs_nonneg (w 3), hw.2.2.2.2]
      nlinarith [norm_nonneg (euc4SndCLM w)]
  have hΨ_eval (w : Euc4) : Ψ_sig.toEquiv w = F₃ (F₁ w) := by
    change Φ₃ (Φ₁ w) = F₃ (F₁ w); rw [hΦ1_eq, hΦ3_eq]
  have hΨ_02 (w : Euc4) : Ψ_sig.toEquiv w 0 = w 0 ∧ Ψ_sig.toEquiv w 2 = w 2 := by rw [hΨ_eval]; exact ⟨rfl, rfl⟩
  have hΨ_fix (w : Euc4) (hw : w ∉ B_sig) : Ψ_sig.toEquiv w = w := by
    rw [hΨ_eval]
    have hF1w : F₁ w = w := by
      ext k; fin_cases k
      · rfl
      · change w 1 + χ w * g₁ (w 0, w 2) = w 1; rw [hχ_zero w hw]; ring
      · rfl
      · rfl
    rw [hF1w]; ext k; fin_cases k
    · rfl
    · rfl
    · rfl
    · change w 3 + χ w * g₃ (w 0, w 2) = w 3; rw [hχ_zero w hw]; ring
  have hΨ_maps : MapsTo Ψ_sig.toEquiv swFinalGroupA4Usub swFinalGroupA4Usub := fun w hw => by
    by_cases hB : w ∈ B_sig
    · exact hB_sub (by by_contra hnot; exact hnot ((Ψ_sig.toEquiv.injective (hΨ_fix _ hnot)).symm ▸ hB))
    · rw [hΨ_fix w hB]; exact hw
  have hΨ_symm_maps : MapsTo Ψ_sig.toEquiv.symm swFinalGroupA4Usub swFinalGroupA4Usub := fun w hw => by
    by_cases hB : w ∈ B_sig
    · exact hB_sub (by
        by_contra hnot
        have h1 := hΨ_fix (Ψ_sig.toEquiv.symm w) hnot
        rw [Ψ_sig.toEquiv.apply_symm_apply] at h1; exact hnot (h1 ▸ hB))
    · have h1 := hΨ_fix w hB
      have h2 := congrArg Ψ_sig.toEquiv.symm h1
      rw [Ψ_sig.toEquiv.symm_apply_apply] at h2; rw [← h2]; exact hw
  have hΨ_disj (w : Euc4) (hc : ‖euc4SndCLM w‖ ≤ 1 ∨ 3 / 8 ≤ |w 1| ∨ 1 / 32 ≤ |w 3| ∨
      w 2 ≤ 1 + δ_lo / 2 ∨ 47 / 32 ≤ w 2) : Ψ_sig.toEquiv w = w := by
    apply hΨ_fix w; intro hB
    rcases hc with h | h | h | h | h
    · have hsq := s1sg_snd_norm_sq w; nlinarith [hB.2.2.1, sq_nonneg (w 3), norm_nonneg (euc4SndCLM w)]
    · have := abs_add_le (w 1 - c₁) c₁; rw [sub_add_cancel] at this; linarith [hB.2.1]
    · linarith [hB.2.2.2.2]
    · linarith [hB.2.2.1]
    · linarith [hB.2.2.2.1]
  refine ⟨Ψ_sig, hB_sub, hΨ_maps, hΨ_symm_maps, hΨ_02, hΨ_fix, hΨ_disj, ?_, ?_, ?_⟩
  · intro w h0 h2lo h2hi
    let z0 : Euc4 := WithLp.toLp 2 ![w 0, c₁, w 2, 0]
    have hχ0 : χ z0 = 1 := by
      dsimp only [χ, z0, β₀, β₁, β₂]
      rw [swBBPushPlateau1D_one_of_le (a := 1 / 8) (b := 5 / 32) (by norm_num) (by norm_num) (by simpa using h0),
        swBBPushPlateau1D_one_of_le (a := 1 / 64) (b := 1 / 32) (by norm_num) (by norm_num) (by change |c₁ - c₁| ≤ _; simp),
        swV3BGlue04Bump1D_eq_one (a := 1 + δ_lo) (b := 45 / 32) (δ := δ_lo / 2) (half_pos hδ0) (by simpa using h2lo) (by simpa using h2hi),
        swBBPushPlateau1D_one_of_le (a := 1 / 64) (b := 1 / 32) (by norm_num) (by norm_num) (by change |(0 : ℝ)| ≤ _; norm_num)]; norm_num
    have hF1z : F₁ z0 = WithLp.toLp 2 ![w 0, c₁ + g₁ (w 0, w 2), w 2, 0] := by
      ext k; fin_cases k
      · rfl
      · change c₁ + χ z0 * g₁ (w 0, w 2) = c₁ + g₁ (w 0, w 2); rw [hχ0, one_mul]
      · rfl
      · rfl
    have hχ1 : χ (F₁ z0) = 1 := by
      rw [hF1z]; dsimp only [χ, β₀, β₁, β₂]
      rw [swBBPushPlateau1D_one_of_le (a := 1 / 8) (b := 5 / 32) (by norm_num) (by norm_num) (by simpa using h0),
        swBBPushPlateau1D_one_of_le (a := 1 / 64) (b := 1 / 32) (by norm_num) (by norm_num) (by
          change |c₁ + g₁ (w 0, w 2) - c₁| ≤ 1 / 64; rw [add_sub_cancel_left]; exact (hg₁_bd _).trans (by linarith)),
        swV3BGlue04Bump1D_eq_one (a := 1 + δ_lo) (b := 45 / 32) (δ := δ_lo / 2) (half_pos hδ0) (by simpa using h2lo) (by simpa using h2hi),
        swBBPushPlateau1D_one_of_le (a := 1 / 64) (b := 1 / 32) (by norm_num) (by norm_num) (by change |(0 : ℝ)| ≤ _; norm_num)]; norm_num
    rw [hΨ_eval, hF1z]; ext k; fin_cases k
    · rfl
    · rfl
    · rfl
    · change 0 + χ (WithLp.toLp 2 ![w 0, c₁ + g₁ (w 0, w 2), w 2, 0]) * g₃ (w 0, w 2) = g₃ (w 0, w 2)
      rw [← hF1z, hχ1]; ring
  · intro w; rw [hΨ_eval]
    have h1 : |F₃ (F₁ w) 1 - w 1| ≤ ε_s := by
      change |w 1 + χ w * g₁ (w 0, w 2) - w 1| ≤ ε_s
      rw [add_sub_cancel_left, abs_mul, abs_of_nonneg (hχ_bd w).1]
      nlinarith [(hχ_bd w).2, hg₁_bd (w 0, w 2), abs_nonneg (g₁ (w 0, w 2))]
    have h3 : |F₃ (F₁ w) 3 - w 3| ≤ ε_s := by
      change |w 3 + χ (F₁ w) * g₃ (w 0, w 2) - w 3| ≤ ε_s
      rw [add_sub_cancel_left, abs_mul, abs_of_nonneg (hχ_bd (F₁ w)).1]
      nlinarith [(hχ_bd (F₁ w)).2, hg₃_bd (w 0, w 2), abs_nonneg (g₃ (w 0, w 2))]
    exact ⟨h1, h3⟩
  · intro w; constructor
    · intro h; by_contra hgt; push Not at hgt
      by_cases hB : w ∈ B_sig
      · have h2 : (Ψ_sig.toEquiv w) 2 = w 2 := (hΨ_02 w).2
        have hsq := s1sg_snd_norm_sq (Ψ_sig.toEquiv w)
        nlinarith [hB.2.2.1, h2, sq_nonneg (Ψ_sig.toEquiv w 3), norm_nonneg (euc4SndCLM (Ψ_sig.toEquiv w))]
      · rw [hΨ_fix w hB] at h; linarith
    · intro h; rw [hΨ_disj w (Or.inl h)]; exact h

end SigmaGraphEucA

#print axioms Poincare4DModern.Core.s1sg_graphStraightenShear

end Poincare4DModern.Core
