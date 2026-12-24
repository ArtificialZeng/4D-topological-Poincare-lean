/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_SwFinal_GroupA0B1_CenteredStretchAndBalls4D
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_SwFinal_GroupA0B2_WideZ3ModelFinger4D
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_SwFinal_GroupA0B3_FourRegionParBDocks4D

set_option maxSynthPendingDepth 3

noncomputable section


/-!
# Endgame Group A0B: Neck-Safe `V3B` Centered Torus-Dock Push (`SwFinal_GroupA0B`)
All declarations depend strictly on `[propext, Classical.choice, Quot.sound]`.
-/

set_option autoImplicit false
set_option linter.unusedVariables true
set_option maxHeartbeats 1500000
set_option maxRecDepth 4096

noncomputable section

namespace Poincare4DModern.Core

open Set Metric Topology Function Filter
open Poincare4DModern.DiffTop
open scoped Manifold ContDiff Classical

section NeckSafeCenteredPush

variable {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]

private lemma swA0B_snd_gt {w : Euc4} (h : 17 / 16 < |w 2| ∨ 17 / 16 < |w 3|) :
    (17 / 16 : ℝ) < ‖euc4SndCLM w‖ := by
  have hsq := swMultiGlue05_snd_norm_sq w
  rcases h with h2 | h3
  · have : (17 / 16 : ℝ) ^ 2 < (w 2) ^ 2 := by rw [← sq_abs (w 2)]; nlinarith [abs_nonneg (w 2)]
    nlinarith [norm_nonneg (euc4SndCLM w), sq_nonneg (w 3)]
  · have : (17 / 16 : ℝ) ^ 2 < (w 3) ^ 2 := by rw [← sq_abs (w 3)]; nlinarith [abs_nonneg (w 3)]
    nlinarith [norm_nonneg (euc4SndCLM w), sq_nonneg (w 2)]

private lemma swA0B_rim_norm_pm {u : Euc 2} {ρ sgn : ℝ} (hρ : 0 < ρ) (hsgn : sgn ^ 2 = 1)
    (heq : ‖u - WithLp.toLp 2 ![sgn * (9 / 2) * ρ, 0]‖ = (17 / 16) * ρ) (s₁ y₁ : ℝ) :
    ‖euc4SndCLM (WithLp.toLp 2 ![s₁, y₁, sgn * ((u 0 - sgn * (9 / 2) * ρ) / ρ), u 1 / ρ])‖ = 17 / 16 := by
  set z : Euc4 := WithLp.toLp 2 ![s₁, y₁, sgn * ((u 0 - sgn * (9 / 2) * ρ) / ρ), u 1 / ρ]
  have hdu : (u 0 - sgn * (9 / 2) * ρ) ^ 2 + (u 1) ^ 2 = ((17 / 16) * ρ) ^ 2 := by
    have := EuclideanSpace.norm_sq_eq (u - WithLp.toLp 2 ![sgn * (9 / 2) * ρ, 0])
    rw [Fin.sum_univ_two, heq] at this; simpa [Real.norm_eq_abs, sq_abs] using this.symm
  have hr : ‖euc4SndCLM z‖ ^ 2 = (17 / 16) ^ 2 := by
    rw [swMultiGlue05_snd_norm_sq]; change (sgn * ((u 0 - sgn * (9 / 2) * ρ) / ρ)) ^ 2 + (u 1 / ρ) ^ 2 = _
    calc (sgn * ((u 0 - sgn * (9 / 2) * ρ) / ρ)) ^ 2 + (u 1 / ρ) ^ 2
        = (sgn ^ 2 * (u 0 - sgn * (9 / 2) * ρ) ^ 2 + (u 1) ^ 2) / ρ ^ 2 := by field_simp [hρ.ne']
      _ = ((17 / 16) * ρ) ^ 2 / ρ ^ 2 := by rw [hsgn, one_mul, hdu]
      _ = (17 / 16) ^ 2 := by field_simp [hρ.ne']
  nlinarith [norm_nonneg (euc4SndCLM z)]

/-- **Master Neck-Safe Centered Torus-Dock Push (`swFinalGroupA0B_neckSafe_centered_torusDock_push`)**. -/
theorem swFinalGroupA0B_neckSafe_centered_torusDock_push
    (Φ_sub : Euc4 → M) {c₁ : ℝ} (hc1 : |c₁| ≤ 3 / 8)
    (hΦ_cd : ContMDiffOn (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ Φ_sub swFinalGroupA4Usub)
    (hΦ_bij : ∀ z ∈ swFinalGroupA4Usub,
      Function.Bijective (fderiv ℝ (chartAt Euc4 (Φ_sub z) ∘ Φ_sub) z))
    (hΦ_inj : Set.InjOn Φ_sub swFinalGroupA4Usub) :
    let B_tot : Set Euc4 := {z : Euc4 | |z 0| < 1 / 8 ∧ |z 1| < 21 / 32 ∧ |z 2| < 75 / 64 ∧ |z 3| < 21 / 16}
    let ρ_s : ℝ := 1 / 4096
    let cP : Euc 2 := WithLp.toLp 2 ![(9 / 2) * ρ_s, 0]
    let cM : Euc 2 := WithLp.toLp 2 ![-(9 / 2) * ρ_s, 0]
    let d_fade : ℝ → ℝ := fun z₂ => 1 - (1 - 9 * ρ_s) * swV3BGlue04Bump1D (143 / 128) (147 / 128) (1 / 128) z₂
    ∃ Φ_tor : SmoothDiffeo4D M,
      B_tot ⊆ swFinalGroupA4Usub ∧
      (∀ x : M, x ∉ Φ_sub '' B_tot → Φ_tor x = x) ∧
      MapsTo Φ_tor (Φ_sub '' B_tot) (Φ_sub '' B_tot) ∧
      (∀ (u : Euc 2) (s₁ dv : ℝ), ‖u - cP‖ ≤ (1 + 1 / 512) * (17 / 16) * ρ_s →
        |s₁| ≤ 1 / 16 → |dv| ≤ 1 / 8192 →
        Φ_tor (Φ_sub (WithLp.toLp 2 ![s₁, c₁ + u 0, 9 / 8 + dv, u 1])) =
          Φ_sub (WithLp.toLp 2 ![s₁, 1 / 2 - dv / 9, (u 0 - (9 / 2) * ρ_s) / ρ_s, u 1 / ρ_s])) ∧
      (∀ (u : Euc 2) (s₁ dv : ℝ), ‖u - cM‖ ≤ (1 + 1 / 512) * (17 / 16) * ρ_s →
        |s₁| ≤ 1 / 16 → |dv| ≤ 1 / 8192 →
        Φ_tor (Φ_sub (WithLp.toLp 2 ![s₁, c₁ + u 0, 9 / 8 + dv, u 1])) =
          Φ_sub (WithLp.toLp 2 ![s₁, -(1 / 2) + dv / 9, -((u 0 + (9 / 2) * ρ_s) / ρ_s), u 1 / ρ_s])) ∧
      (∀ (s₁ : ℝ) (u : Euc 2), |s₁| ≤ 1 / 16 → ‖u‖ ≤ 1 / 64 →
        (17 / 16) * ρ_s ≤ ‖u - cP‖ → (17 / 16) * ρ_s ≤ ‖u - cM‖ →
        ∃ w ∈ swFinalGroupA4Usub, Φ_tor (Φ_sub (WithLp.toLp 2 ![s₁, c₁ + u 0, 9 / 8, u 1])) = Φ_sub w ∧
          w 0 = s₁ ∧
          ((17 / 16) * ρ_s < ‖u - cP‖ → (17 / 16) * ρ_s < ‖u - cM‖ → (17 / 16 : ℝ) < ‖euc4SndCLM w‖) ∧
          (17 / 16 : ℝ) ≤ ‖euc4SndCLM w‖ ∧
          ¬(w 1 = c₁ ∧ w 3 = 0 ∧ 1 ≤ w 2) ∧
          (3 / 8 ≤ |w 1| ∨ w 2 ≤ 0 ∨ |w 2| < |w 3|)) ∧
      (∀ (s₁ z₂ : ℝ) (u : Euc 2), |s₁| ≤ 1 / 16 → 9 / 8 ≤ z₂ → z₂ ^ 2 + (u 1) ^ 2 < 4 →
        |u 0| ≤ 1 / 64 → |u 1| ≤ 1 / 64 →
        (9 * ρ_s * (5 / 8) < |u 0| ∨ 9 * ρ_s * (5 / 4) < |u 1|) →
        ∃ w ∈ swFinalGroupA4Usub, Φ_tor (Φ_sub (WithLp.toLp 2 ![s₁, c₁ + u 0, z₂, u 1])) = Φ_sub w ∧
          w 0 = s₁ ∧
          (17 / 16 : ℝ) < ‖euc4SndCLM w‖ ∧
          ¬(w 1 = c₁ ∧ w 3 = 0 ∧ 1 ≤ w 2) ∧
          ((3 / 8 ≤ |w 1| ∨ w 2 ≤ 0 ∨ |w 3| ≤ 1 / 2 ∨ |w 2| < |w 3|) ∨
            (z₂ ∈ Ioo (147 / 128) (148 / 128) ∧ |u 0| < 9 * ρ_s * (3 / 8) ∧ 9 * ρ_s * (5 / 4) < |u 1| ∧
              w 0 = s₁ ∧ w 1 = u 0 / (9 * ρ_s) ∧ w 2 = z₂ ∧ w 3 = u 1 / d_fade z₂ ∧
              1 / 2 < |w 3| ∧ |w 3| ≤ z₂ ∧ (0 < u 1 → 0 < w 3) ∧ (u 1 < 0 → w 3 < 0)))) ∧
      (∀ (s₁ z₂ : ℝ) (u : Euc 2), |s₁| ≤ 1 / 16 → 147 / 128 ≤ z₂ → z₂ ≤ 149 / 128 →
        |u 0| ≤ 9 * ρ_s * (5 / 8) → |u 1| ≤ 1 / 64 → |u 1| ≤ (5 / 4) * d_fade z₂ →
        Φ_tor (Φ_sub (WithLp.toLp 2 ![s₁, c₁ + u 0, z₂, u 1])) =
          Φ_sub (WithLp.toLp 2 ![s₁, u 0 / (9 * ρ_s), z₂, u 1 / d_fade z₂])) := by
  intro B_tot ρ_s cP cM d_fade
  have hpC (k : Fin 4) : Continuous (fun z : Euc4 => |z k|) := (EuclideanSpace.proj (𝕜 := ℝ) k).continuous.abs
  have hU_open : IsOpen swFinalGroupA4Usub :=
    (isOpen_lt (hpC 0) continuous_const).inter ((isOpen_lt (hpC 1) continuous_const).inter
      (isOpen_lt euc4SndCLM.continuous.norm continuous_const))
  let K_tot : Set Euc4 := {z : Euc4 | |z 0| ≤ 1 / 8 ∧ |z 1| ≤ 21 / 32 ∧ |z 2| ≤ 75 / 64 ∧ |z 3| ≤ 21 / 16}
  have hBK : B_tot ⊆ K_tot := fun _ h => ⟨h.1.le, h.2.1.le, h.2.2.1.le, h.2.2.2.le⟩
  have hKU : K_tot ⊆ swFinalGroupA4Usub := fun z hz => by
    refine ⟨hz.1.trans_lt (by norm_num), hz.2.1.trans_lt (by norm_num), ?_⟩
    have hsq := swMultiGlue05_snd_norm_sq z
    have h2 : (z 2) ^ 2 ≤ (75 / 64 : ℝ) ^ 2 := by rw [← sq_abs]; nlinarith [abs_nonneg (z 2), hz.2.2.1]
    have h3 : (z 3) ^ 2 ≤ (21 / 16 : ℝ) ^ 2 := by rw [← sq_abs]; nlinarith [abs_nonneg (z 3), hz.2.2.2]
    nlinarith [norm_nonneg (euc4SndCLM z)]
  obtain ⟨g₁, hg₁_keep, hg₁_fix, hg₁_lin, hg₁_out, hg₁_ne, _⟩ := swFinalGroupA0B_centered_coord1_stretch_euc4
    (c₁ := c₁) (lam := 9 * ρ_s) (R_b := 5 / 8) (R_c := 21 / 32)
    (a₀ := -(1 / 16)) (b₀ := 1 / 16) (δ₀ := 1 / 16) (a₂ := 143 / 128) (b₂ := 149 / 128) (δ₂ := 1 / 128)
    (a₃ := -(1 / 4)) (b₃ := 1 / 4) (δ₃ := 1 / 16)
    (by dsimp [ρ_s]; norm_num) (by dsimp [ρ_s]; norm_num) (by norm_num) (by norm_num)
    (by linarith) (by norm_num) (by norm_num) (by norm_num)
  obtain ⟨g₃0, hg₃0_keep, hg₃0_fix, hg₃0_lin, hg₃0_out, _, hg₃0_sign⟩ := swFinalGroupA0B_centered_coord1_stretch_euc4
    (c₁ := 0) (lam := 9 * ρ_s) (R_b := 5 / 4) (R_c := 21 / 16)
    (a₀ := -(1 / 16)) (b₀ := 1 / 16) (δ₀ := 1 / 16) (a₂ := 143 / 128) (b₂ := 147 / 128) (δ₂ := 1 / 128)
    (a₃ := -(5 / 8)) (b₃ := 5 / 8) (δ₃ := 1 / 32)
    (by dsimp [ρ_s]; norm_num) (by dsimp [ρ_s]; norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  let g₃ : SmoothEucDiffeo 4 := (swA0BSwap13.trans g₃0).trans swA0BSwap13
  obtain ⟨Φ_euc, hΦe_cd, hΦe_symm, hΦe_fix, hΦe_pos, hΦe_neg, hΦe_kept, hΦe_0⟩ := swFinalGroupA0B_wideZ3_model2HitFinger
  let g_tot : SmoothEucDiffeo 4 := (g₁.trans g₃).trans ⟨Φ_euc.toEquiv, hΦe_cd, hΦe_symm⟩
  have hρ_pos : (0 : ℝ) < ρ_s := by dsimp [ρ_s]; norm_num
  have h9ρ_pos : (0 : ℝ) < 9 * ρ_s := by dsimp [ρ_s]; norm_num
  have hgtot_id (z : Euc4) (hz : z ∉ B_tot) : g_tot.toEquiv z = z := by
    have h1 : g₁.toEquiv z = z := hg₁_fix z fun hs => hz ⟨abs_lt.mpr ⟨by linarith [hs.1.1], by linarith [hs.1.2]⟩,
      hs.2.1, abs_lt.mpr ⟨by linarith [hs.2.2.1.1], by linarith [hs.2.2.1.2]⟩,
      abs_lt.mpr ⟨by linarith [hs.2.2.2.1], by linarith [hs.2.2.2.2]⟩⟩
    have h3 : g₃.toEquiv z = z := by
      change swA0BSwap13.toEquiv (g₃0.toEquiv (swA0BSwap13.toEquiv z)) = z
      rw [hg₃0_fix (swA0BSwap13.toEquiv z) fun hs => by
        change z 0 ∈ _ ∧ |z 3| < _ ∧ z 2 ∈ _ ∧ z 1 ∈ _ at hs
        exact hz ⟨abs_lt.mpr ⟨by linarith [hs.1.1], by linarith [hs.1.2]⟩,
          abs_lt.mpr ⟨by linarith [hs.2.2.2.1], by linarith [hs.2.2.2.2]⟩,
          abs_lt.mpr ⟨by linarith [hs.2.2.1.1], by linarith [hs.2.2.1.2]⟩, hs.2.1⟩]
      exact swA0BSwap13.toEquiv.left_inv z
    change Φ_euc (g₃.toEquiv (g₁.toEquiv z)) = z
    rw [h1, h3, (hΦe_fix z (by
      by_contra hnot; push Not at hnot
      exact hz ⟨hnot.1, by linarith [hnot.2.1], by linarith [hnot.2.2.1], by linarith [hnot.2.2.2]⟩)).1]
  obtain ⟨Φ_tor, hΦ_on, hΦ_out, hΦ_maps⟩ := exists_smoothDiffeo4D_of_compact_supported
    hU_open (swA0B_isOpen_box _ _ _ _) (swA0B_isCompact_box (by norm_num) (by norm_num) (by norm_num) (by norm_num))
    hBK hKU hΦ_cd hΦ_bij hΦ_inj g_tot hgtot_id
  have hΦ_on_U (z : Euc4) (hz : z ∈ swFinalGroupA4Usub) : Φ_tor (Φ_sub z) = Φ_sub (g_tot.toEquiv z) := by
    by_cases hzB : z ∈ B_tot
    · exact hΦ_on z (hBK hzB)
    · rw [hΦ_out _ (by rintro ⟨w, hwB, hEq⟩; exact hzB (hΦ_inj (hKU (hBK hwB)) hz hEq ▸ hwB)), hgtot_id z hzB]
  have hgtot_pres_U (z : Euc4) (hz : z ∈ swFinalGroupA4Usub) : g_tot.toEquiv z ∈ swFinalGroupA4Usub := by
    by_cases hzB : z ∈ B_tot
    · exact hKU (hBK (by by_contra hnot; exact hnot ((g_tot.toEquiv.injective (hgtot_id _ hnot)).symm ▸ hzB)))
    · rw [hgtot_id z hzB]; exact hz
  have hg₃_keep (z : Euc4) : (g₃.toEquiv z) 0 = z 0 ∧ (g₃.toEquiv z) 1 = z 1 ∧ (g₃.toEquiv z) 2 = z 2 := by
    have hk := hg₃0_keep (swA0BSwap13.toEquiv z); exact ⟨hk.1, hk.2.2, hk.2.1⟩
  have hg₃_out (z : Euc4) (h0 : z 0 ∈ Icc (-(1 / 16)) (1 / 16)) (h1 : |z 1| ≤ 5 / 8)
      (h2 : z 2 ∈ Icc (143 / 128) (147 / 128)) (h3lo : 9 * ρ_s * (5 / 4) < |z 3|) (h3hi : |z 3| < 21 / 16) :
      5 / 4 < |(g₃.toEquiv z) 3| ∧ |(g₃.toEquiv z) 3| < 21 / 16 :=
    hg₃0_out (swA0BSwap13.toEquiv z) h0 (by simpa [swA0BSwap13] using h3lo) (by simpa [swA0BSwap13] using h3hi) h2 (abs_le.mp h1)
  have hg₃_fade (z : Euc4) (h0 : z 0 ∈ Icc (-(1 / 16)) (1 / 16)) (h1 : |z 1| ≤ 5 / 8)
      (h3 : |z 3| ≤ (5 / 4) * d_fade (z 2) ∨ |(g₃.toEquiv z) 3| ≤ 5 / 4) : (g₃.toEquiv z) 3 = z 3 / d_fade (z 2) :=
    (hg₃0_sign rfl (swA0BSwap13.toEquiv z)).2.2.2 h0 (abs_le.mp h1) h3
  have hg₃_fix_z2 (z : Euc4) (h2 : 148 / 128 ≤ z 2) : g₃.toEquiv z = z := by
    change swA0BSwap13.toEquiv (g₃0.toEquiv (swA0BSwap13.toEquiv z)) = z
    rw [hg₃0_fix _ (fun hs => by have : z 2 < 147 / 128 + 1 / 128 := hs.2.2.1.2; linarith)]
    exact swA0BSwap13.toEquiv.left_inv z
  have hΦe_z2 (z : Euc4) (h2 : 73 / 64 ≤ z 2) : Φ_euc z = z :=
    (hΦe_fix z (Or.inr (Or.inr (Or.inl (by rw [abs_of_pos (by linarith)]; exact h2))))).1
  have hg1_lin' (s₁ u₀ z₂ u₁ : ℝ) (hs₁ : |s₁| ≤ 1 / 16) (hz₂ : z₂ ∈ Icc (143 / 128) (149 / 128))
      (hu₀ : |u₀| ≤ 9 * ρ_s * (5 / 8)) (hu₁ : |u₁| ≤ 1 / 4) :
      g₁.toEquiv (WithLp.toLp 2 ![s₁, c₁ + u₀, z₂, u₁]) = WithLp.toLp 2 ![s₁, u₀ / (9 * ρ_s), z₂, u₁] := by
    rw [hg₁_lin _ (abs_le.mp hs₁) (by change |c₁ + u₀ - c₁| ≤ _; simpa using hu₀) hz₂ (abs_le.mp hu₁)]
    ext k; fin_cases k <;> simp
  have hdiv_le {a b : ℝ} (h : |a| ≤ 9 * ρ_s * b) : |a / (9 * ρ_s)| ≤ b := by
    rw [abs_div, abs_of_pos h9ρ_pos, div_le_iff₀ h9ρ_pos]; linarith
  have hgst_lin (s₁ u₀ z₂ u₁ : ℝ) (hs₁ : |s₁| ≤ 1 / 16) (hz₂ : z₂ ∈ Icc (143 / 128) (147 / 128))
      (hu₀ : |u₀| ≤ 9 * ρ_s * (5 / 8)) (hu₁ : |u₁| ≤ 9 * ρ_s * (5 / 4)) :
      g₃.toEquiv (g₁.toEquiv (WithLp.toLp 2 ![s₁, c₁ + u₀, z₂, u₁])) =
        WithLp.toLp 2 ![s₁, u₀ / (9 * ρ_s), z₂, u₁ / (9 * ρ_s)] := by
    rw [hg1_lin' s₁ u₀ z₂ u₁ hs₁ ⟨hz₂.1, hz₂.2.trans (by norm_num)⟩ hu₀ (hu₁.trans (by dsimp [ρ_s]; norm_num))]
    change swA0BSwap13.toEquiv (g₃0.toEquiv (swA0BSwap13.toEquiv _)) = _
    rw [hg₃0_lin _ (abs_le.mp hs₁) (by simpa [swA0BSwap13] using hu₁) hz₂ (abs_le.mp (hdiv_le hu₀))]
    ext k; fin_cases k <;> simp [swA0BSwap13]
  have hColK {u : Euc 2} {s₁ dv : ℝ} (hs₁ : |s₁| ≤ 1 / 16) (hdv : |dv| ≤ 1 / 8192)
      (hu0 : |u 0| ≤ 9 * ρ_s * (5 / 8)) (hu1 : |u 1| ≤ (1 + 1 / 512) * (17 / 16) * ρ_s) :
      WithLp.toLp 2 ![s₁, c₁ + u 0, 9 / 8 + dv, u 1] ∈ K_tot :=
    ⟨hs₁.trans (by norm_num), (abs_add_le c₁ (u 0)).trans (by dsimp [ρ_s] at *; linarith),
      by change |9 / 8 + dv| ≤ 75 / 64; exact abs_le.mpr ⟨by linarith [(abs_le.mp hdv).1], by linarith [(abs_le.mp hdv).2]⟩,
      hu1.trans (by dsimp [ρ_s]; norm_num)⟩
  have hColP (u : Euc 2) (s₁ dv : ℝ) (hdu : ‖u - cP‖ ≤ (1 + 1 / 512) * (17 / 16) * ρ_s)
      (hs₁ : |s₁| ≤ 1 / 16) (hdv : |dv| ≤ 1 / 8192) :
      WithLp.toLp 2 ![s₁, c₁ + u 0, 9 / 8 + dv, u 1] ∈ K_tot ∧
      g_tot.toEquiv (WithLp.toLp 2 ![s₁, c₁ + u 0, 9 / 8 + dv, u 1]) =
        WithLp.toLp 2 ![s₁, 1 / 2 - dv / 9, (u 0 - (9 / 2) * ρ_s) / ρ_s, u 1 / ρ_s] := by
    have hu0 : |u 0 - (9 / 2) * ρ_s| ≤ (1 + 1 / 512) * (17 / 16) * ρ_s :=
      (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le (u - cP) 0).trans hdu
    have hu1 : |u 1| ≤ (1 + 1 / 512) * (17 / 16) * ρ_s := by
      have h := (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le (u - cP) 1).trans hdu
      rwa [show (u - cP) 1 = u 1 by change u 1 - 0 = u 1; ring] at h
    have hu0_le : |u 0| ≤ 9 * ρ_s * (5 / 8) :=
      abs_le.mpr ⟨by dsimp [ρ_s] at *; linarith [(abs_le.mp hu0).1], by dsimp [ρ_s] at *; linarith [(abs_le.mp hu0).2]⟩
    refine ⟨hColK hs₁ hdv hu0_le hu1, ?_⟩
    change Φ_euc (g₃.toEquiv (g₁.toEquiv _)) = _
    rw [hgst_lin s₁ (u 0) (9 / 8 + dv) (u 1) hs₁ ⟨by linarith [(abs_le.mp hdv).1], by linarith [(abs_le.mp hdv).2]⟩
      hu0_le (by dsimp [ρ_s] at *; linarith),
      hΦe_pos s₁ (u 0 / (9 * ρ_s)) dv (u 1 / (9 * ρ_s)) hs₁ hdv
        (by rw [show u 0 / (9 * ρ_s) - 1 / 2 = (u 0 - (9 / 2) * ρ_s) / (9 * ρ_s) by field_simp [hρ_pos.ne']]
            exact hdiv_le (by dsimp [ρ_s] at *; linarith))
        (hdiv_le (by dsimp [ρ_s] at *; linarith))]
    ext k; fin_cases k <;> (simp [ρ_s]; try ring)
  have hColM (u : Euc 2) (s₁ dv : ℝ) (hdu : ‖u - cM‖ ≤ (1 + 1 / 512) * (17 / 16) * ρ_s)
      (hs₁ : |s₁| ≤ 1 / 16) (hdv : |dv| ≤ 1 / 8192) :
      WithLp.toLp 2 ![s₁, c₁ + u 0, 9 / 8 + dv, u 1] ∈ K_tot ∧
      g_tot.toEquiv (WithLp.toLp 2 ![s₁, c₁ + u 0, 9 / 8 + dv, u 1]) =
        WithLp.toLp 2 ![s₁, -(1 / 2) + dv / 9, -((u 0 + (9 / 2) * ρ_s) / ρ_s), u 1 / ρ_s] := by
    have hu0 : |u 0 + (9 / 2) * ρ_s| ≤ (1 + 1 / 512) * (17 / 16) * ρ_s := by
      have h := (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le (u - cM) 0).trans hdu
      rwa [show (u - cM) 0 = u 0 + (9 / 2) * ρ_s by change u 0 - -(9 / 2) * ρ_s = _; ring] at h
    have hu1 : |u 1| ≤ (1 + 1 / 512) * (17 / 16) * ρ_s := by
      have h := (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le (u - cM) 1).trans hdu
      rwa [show (u - cM) 1 = u 1 by change u 1 - 0 = u 1; ring] at h
    have hu0_le : |u 0| ≤ 9 * ρ_s * (5 / 8) :=
      abs_le.mpr ⟨by dsimp [ρ_s] at *; linarith [(abs_le.mp hu0).1], by dsimp [ρ_s] at *; linarith [(abs_le.mp hu0).2]⟩
    refine ⟨hColK hs₁ hdv hu0_le hu1, ?_⟩
    change Φ_euc (g₃.toEquiv (g₁.toEquiv _)) = _
    rw [hgst_lin s₁ (u 0) (9 / 8 + dv) (u 1) hs₁ ⟨by linarith [(abs_le.mp hdv).1], by linarith [(abs_le.mp hdv).2]⟩
      hu0_le (by dsimp [ρ_s] at *; linarith),
      hΦe_neg s₁ (u 0 / (9 * ρ_s)) dv (u 1 / (9 * ρ_s)) hs₁ hdv
        (by rw [show u 0 / (9 * ρ_s) + 1 / 2 = (u 0 + (9 / 2) * ρ_s) / (9 * ρ_s) by field_simp [hρ_pos.ne']]
            exact hdiv_le (by dsimp [ρ_s] at *; linarith))
        (hdiv_le (by dsimp [ρ_s] at *; linarith))]
    ext k; fin_cases k <;> (simp [ρ_s]; try ring)
  refine ⟨Φ_tor, hBK.trans hKU, hΦ_out, hΦ_maps,
    fun u s₁ dv hdu hs₁ hdv => by rw [hΦ_on _ (hColP u s₁ dv hdu hs₁ hdv).1, (hColP u s₁ dv hdu hs₁ hdv).2],
    fun u s₁ dv hdu hs₁ hdv => by rw [hΦ_on _ (hColM u s₁ dv hdu hs₁ hdv).1, (hColM u s₁ dv hdu hs₁ hdv).2],
    ?_, ?_, ?_⟩
  · intro s₁ u hs₁ hu hgeP hgeM
    have hu0_64 : |u 0| ≤ 1 / 64 := (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le u 0).trans hu
    have hu1_64 : |u 1| ≤ 1 / 64 := (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le u 1).trans hu
    let z0 : Euc4 := WithLp.toLp 2 ![s₁, c₁ + u 0, 9 / 8, u 1]
    have hzK : z0 ∈ K_tot := ⟨hs₁.trans (by norm_num), (abs_add_le c₁ (u 0)).trans (by linarith),
      by change |(9 / 8 : ℝ)| ≤ 75 / 64; norm_num, hu1_64.trans (by norm_num)⟩
    refine ⟨g_tot.toEquiv z0, hgtot_pres_U z0 (hKU hzK), hΦ_on z0 hzK,
      by change Φ_euc (g₃.toEquiv (g₁.toEquiv z0)) 0 = s₁; rw [hΦe_0, (hg₃_keep _).1, (hg₁_keep _).1]; rfl, ?_⟩
    set w := g_tot.toEquiv z0
    by_cases hRimP : ‖u - cP‖ = (17 / 16) * ρ_s
    · have hEq : w = WithLp.toLp 2 ![s₁, 1 / 2, (u 0 - (9 / 2) * ρ_s) / ρ_s, u 1 / ρ_s] := by
        simpa [w, z0] using (hColP u s₁ 0 (by rw [hRimP]; dsimp [ρ_s]; norm_num) hs₁ (by norm_num)).2
      have hn : ‖euc4SndCLM w‖ = 17 / 16 := by
        rw [hEq]; simpa using swA0B_rim_norm_pm hρ_pos (by norm_num : (1 : ℝ) ^ 2 = 1) (by simpa [cP] using hRimP) s₁ (1 / 2)
      exact ⟨fun h => (h.ne hRimP.symm).elim, hn.ge,
        fun h => by have h1 := h.1; rw [hEq] at h1; change (1 / 2 : ℝ) = c₁ at h1; linarith [(abs_le.mp hc1).2],
        Or.inl (by rw [hEq]; change (3 / 8 : ℝ) ≤ |(1 / 2 : ℝ)|; norm_num)⟩
    · by_cases hRimM : ‖u - cM‖ = (17 / 16) * ρ_s
      · have hEq : w = WithLp.toLp 2 ![s₁, -(1 / 2), -((u 0 + (9 / 2) * ρ_s) / ρ_s), u 1 / ρ_s] := by
          simpa [w, z0] using (hColM u s₁ 0 (by rw [hRimM]; dsimp [ρ_s]; norm_num) hs₁ (by norm_num)).2
        have hn : ‖euc4SndCLM w‖ = 17 / 16 := by
          rw [hEq]
          have h := swA0B_rim_norm_pm hρ_pos (by norm_num : (-1 : ℝ) ^ 2 = 1)
            (by convert hRimM using 2; ext i; fin_cases i <;> (simp [cM]; try ring)) s₁ (-(1 / 2))
          convert h using 3; ext i; fin_cases i <;> simp
        exact ⟨fun _ h => (h.ne hRimM.symm).elim, hn.ge,
          fun h => by have h1 := h.1; rw [hEq] at h1; change -(1 / 2 : ℝ) = c₁ at h1; linarith [(abs_le.mp hc1).1],
          Or.inl (by rw [hEq]; change (3 / 8 : ℝ) ≤ |-(1 / 2 : ℝ)|; norm_num)⟩
      · have hgtP : (17 / 16) * ρ_s < ‖u - cP‖ := lt_of_le_of_ne hgeP (Ne.symm hRimP)
        have hgtM : (17 / 16) * ρ_s < ‖u - cM‖ := lt_of_le_of_ne hgeM (Ne.symm hRimM)
        by_cases hu0 : |u 0| ≤ 9 * ρ_s * (5 / 8)
        · by_cases hu1 : |u 1| ≤ 9 * ρ_s * (5 / 4)
          · have hw_eq : w = Φ_euc (WithLp.toLp 2 ![s₁, u 0 / (9 * ρ_s), 9 / 8, u 1 / (9 * ρ_s)]) := by
              change Φ_euc (g₃.toEquiv (g₁.toEquiv z0)) = _; rw [hgst_lin s₁ (u 0) (9 / 8) (u 1) hs₁ (by norm_num) hu0 hu1]
            have hP_sq := swA0B_col_sq hρ_pos (sgn := 1) (by simpa [cP] using hgtP)
            have hM_sq := swA0B_col_sq hρ_pos (sgn := -1) (by convert hgtM using 2; ext i; fin_cases i <;> (simp [cM]; try ring))
            obtain ⟨hsnd, hdisj⟩ := hΦe_kept s₁ (u 0 / (9 * ρ_s)) (u 1 / (9 * ρ_s)) hs₁
              (Or.inr (by simpa using hP_sq)) (Or.inr (by simpa [sub_neg_eq_add] using hM_sq))
            rw [← hw_eq] at hsnd hdisj
            refine ⟨fun _ _ => hsnd, hsnd.le, ?_, ?_⟩
            · rintro ⟨h1, h3, h2⟩; rcases hdisj with h | h | ⟨_, h⟩ <;> [linarith; (rw [h1] at h; linarith); (rw [h3, abs_zero] at h; linarith)]
            · rcases hdisj with h | h | ⟨ha, hb⟩ <;> [exact Or.inr (Or.inl (by linarith)); exact Or.inl h.le; exact Or.inr (Or.inr (by linarith))]
          · push Not at hu1
            have hg1 := hg1_lin' s₁ (u 0) (9 / 8) (u 1) hs₁ (by norm_num) hu0 (hu1_64.trans (by norm_num))
            have hv2_gt := (hg₃_out (g₁.toEquiv z0) (by rw [hg1]; exact abs_le.mp hs₁) (by rw [hg1]; exact hdiv_le hu0)
              (by rw [hg1]; change (9 / 8 : ℝ) ∈ _; norm_num) (by rw [hg1]; exact hu1) (by rw [hg1]; exact hu1_64.trans_lt (by norm_num))).1
            have hw_eq : w = g₃.toEquiv (g₁.toEquiv z0) := (hΦe_fix _ (Or.inr (Or.inr (Or.inr hv2_gt.le)))).1
            have hw2 : w 2 = 9 / 8 := by rw [hw_eq, (hg₃_keep _).2.2, hg1]; rfl
            have hw3 : 5 / 4 < |w 3| := by rw [hw_eq]; exact hv2_gt
            have hsnd := swA0B_snd_gt (w := w) (Or.inr (by linarith))
            exact ⟨fun _ _ => hsnd, hsnd.le, fun h => by rw [h.2.1, abs_zero] at hw3; linarith,
              Or.inr (Or.inr (by rw [hw2]; norm_num; linarith))⟩
        · push Not at hu0
          have hg1_o := hg₁_out z0 (abs_le.mp hs₁) (by change _ < |c₁ + u 0 - c₁|; simpa using hu0)
            ((abs_add_le c₁ (u 0)).trans_lt (by linarith)) (by change (9 / 8 : ℝ) ∈ _; norm_num) (abs_le.mp (hu1_64.trans (by norm_num)))
          have hk1 := hg₁_keep z0; have hk3 := hg₃_keep (g₁.toEquiv z0)
          have hw_eq : w = g₃.toEquiv (g₁.toEquiv z0) :=
            (hΦe_fix _ (Or.inr (Or.inl (by change 5 / 8 ≤ |(g₃.toEquiv (g₁.toEquiv z0)) 1|; rw [hk3.2.1]; exact hg1_o.1.le)))).1
          have hw1 : 5 / 8 < |w 1| := by rw [hw_eq, hk3.2.1]; exact hg1_o.1
          have hw2 : w 2 = 9 / 8 := by rw [hw_eq, hk3.2.2, hk1.2.1]; rfl
          have hsnd := swA0B_snd_gt (Or.inl (by rw [hw2]; norm_num))
          exact ⟨fun _ _ => hsnd, hsnd.le, fun h => by rw [h.1] at hw1; linarith, Or.inl (by linarith)⟩
  · intro s₁ z₂ u hs₁ hz2_lo hz2_u1 hu0_64 hu1_64 hneck
    let z0 : Euc4 := WithLp.toLp 2 ![s₁, c₁ + u 0, z₂, u 1]
    have hz0_U : z0 ∈ swFinalGroupA4Usub := by
      refine ⟨hs₁.trans_lt (by norm_num), (abs_add_le c₁ (u 0)).trans_lt (by linarith), ?_⟩
      have hsq := swMultiGlue05_snd_norm_sq z0; change ‖euc4SndCLM z0‖ ^ 2 = z₂ ^ 2 + (u 1) ^ 2 at hsq
      nlinarith [norm_nonneg (euc4SndCLM z0)]
    refine ⟨g_tot.toEquiv z0, hgtot_pres_U z0 hz0_U, hΦ_on_U z0 hz0_U,
      by change Φ_euc (g₃.toEquiv (g₁.toEquiv z0)) 0 = s₁; rw [hΦe_0, (hg₃_keep _).1, (hg₁_keep _).1]; rfl, ?_⟩
    set w := g_tot.toEquiv z0
    have hk1 := hg₁_keep z0; have hk3 := hg₃_keep (g₁.toEquiv z0)
    have hsz2 (h : w 2 = z₂) : 17 / 16 < ‖euc4SndCLM w‖ := swA0B_snd_gt (Or.inl (by rw [h, abs_of_pos (by linarith)]; linarith))
    by_cases hu0 : 9 * ρ_s * (5 / 8) < |u 0|
    · by_cases hz149 : z₂ ≤ 149 / 128
      · have hg1_o := hg₁_out z0 (abs_le.mp hs₁) (by change _ < |c₁ + u 0 - c₁|; simpa using hu0)
          ((abs_add_le c₁ (u 0)).trans_lt (by linarith)) ⟨by change (143 / 128 : ℝ) ≤ z₂; linarith, hz149⟩
          (abs_le.mp (hu1_64.trans (by norm_num)))
        have hw_eq : w = g₃.toEquiv (g₁.toEquiv z0) :=
          (hΦe_fix _ (Or.inr (Or.inl (by change 5 / 8 ≤ |(g₃.toEquiv (g₁.toEquiv z0)) 1|; rw [hk3.2.1]; exact hg1_o.1.le)))).1
        have hw1 : 5 / 8 < |w 1| := by rw [hw_eq, hk3.2.1]; exact hg1_o.1
        exact ⟨hsz2 (by rw [hw_eq, hk3.2.2, hk1.2.1]; rfl),
          fun h => by rw [h.1] at hw1; linarith, Or.inl (Or.inl (by linarith))⟩
      · push Not at hz149
        have hw_eq : w = g₁.toEquiv z0 := by
          change Φ_euc (g₃.toEquiv (g₁.toEquiv z0)) = _
          rw [hg₃_fix_z2 _ (by rw [hk1.2.1]; change 148 / 128 ≤ z₂; linarith),
            hΦe_z2 _ (by rw [hk1.2.1]; change 73 / 64 ≤ z₂; linarith)]
        have hw1_ne : w 1 ≠ c₁ := by rw [hw_eq]; exact hg₁_ne z0 (by change _ < |c₁ + u 0 - c₁|; simpa using hu0)
        have hw3 : w 3 = u 1 := by rw [hw_eq, hk1.2.2]; rfl
        exact ⟨hsz2 (by rw [hw_eq, hk1.2.1]; rfl),
          fun h => hw1_ne h.1, Or.inl (Or.inr (Or.inr (Or.inl (by rw [hw3]; linarith))))⟩
    · push Not at hu0
      have hu1 : 9 * ρ_s * (5 / 4) < |u 1| := hneck.resolve_left (not_lt.mpr hu0)
      by_cases hz147 : z₂ ≤ 147 / 128
      · have hg1 := hg1_lin' s₁ (u 0) z₂ (u 1) hs₁ ⟨by linarith, by linarith⟩ hu0 (hu1_64.trans (by norm_num))
        have hv2_gt := (hg₃_out (g₁.toEquiv z0) (by rw [hg1]; exact abs_le.mp hs₁) (by rw [hg1]; exact hdiv_le hu0)
          (by rw [hg1]; exact ⟨by change (143 / 128 : ℝ) ≤ z₂; linarith, hz147⟩) (by rw [hg1]; exact hu1) (by rw [hg1]; exact hu1_64.trans_lt (by norm_num))).1
        have hw_eq : w = g₃.toEquiv (g₁.toEquiv z0) := (hΦe_fix _ (Or.inr (Or.inr (Or.inr hv2_gt.le)))).1
        have hw2 : w 2 = z₂ := by rw [hw_eq, hk3.2.2, hg1]; rfl
        have hw3 : 5 / 4 < |w 3| := by rw [hw_eq]; exact hv2_gt
        exact ⟨swA0B_snd_gt (w := w) (Or.inr (by linarith)), fun h => by rw [h.2.1, abs_zero] at hw3; linarith,
          Or.inl (Or.inr (Or.inr (Or.inr (by rw [hw2, abs_of_pos (by linarith)]; linarith))))⟩
      · push Not at hz147
        by_cases hz148 : z₂ < 148 / 128
        · have hg1 := hg1_lin' s₁ (u 0) z₂ (u 1) hs₁ ⟨by linarith, by linarith⟩ hu0 (hu1_64.trans (by norm_num))
          have hw_eq : w = g₃.toEquiv (g₁.toEquiv z0) :=
            hΦe_z2 _ (by change 73 / 64 ≤ (g₃.toEquiv (g₁.toEquiv z0)) 2; rw [hk3.2.2, hk1.2.1]; change 73 / 64 ≤ z₂; linarith)
          have hw0 : w 0 = s₁ := by rw [hw_eq, hk3.1, hg1]; rfl
          have hw1 : w 1 = u 0 / (9 * ρ_s) := by rw [hw_eq, hk3.2.1, hg1]; rfl
          have hw2 : w 2 = z₂ := by rw [hw_eq, hk3.2.2, hg1]; rfl
          have hsg := hg₃0_sign rfl (swA0BSwap13.toEquiv (g₁.toEquiv z0))
          have hu1_sw : (swA0BSwap13.toEquiv (g₁.toEquiv z0)) 1 = u 1 := by rw [hg1]; rfl
          have hpos3 : 0 < u 1 → 0 < w 3 := fun hp => lt_of_lt_of_le hp (by rw [hw_eq, ← hu1_sw]; exact hsg.1 (hu1_sw.symm ▸ hp))
          have hneg3 : u 1 < 0 → w 3 < 0 := fun hn => lt_of_le_of_lt (by rw [hw_eq, ← hu1_sw]; exact hsg.2.1 (hu1_sw.symm ▸ hn)) hn
          have hw3_ne : w 3 ≠ 0 := by
            rcases lt_or_gt_of_ne (abs_pos.mp (lt_trans (by dsimp [ρ_s]; norm_num) hu1)) with hn | hp
            · exact (hneg3 hn).ne
            · exact (hpos3 hp).ne'
          refine ⟨hsz2 hw2, fun h => hw3_ne h.2.1, ?_⟩
          by_cases hclr : 3 / 8 ≤ |w 1| ∨ |w 3| ≤ 1 / 2 ∨ |w 2| < |w 3|
          · rcases hclr with h1 | h3 | h23 <;> [exact Or.inl (Or.inl h1); exact Or.inl (Or.inr (Or.inr (Or.inl h3))); exact Or.inl (Or.inr (Or.inr (Or.inr h23)))]
          · push Not at hclr
            have hu0_lt : |u 0| < 9 * ρ_s * (3 / 8) := by
              have h1 := hclr.1; rw [hw1, abs_div, abs_of_pos h9ρ_pos, div_lt_iff₀ h9ρ_pos] at h1; linarith
            have hw3_le : |w 3| ≤ z₂ := by
              have hle := hclr.2.2; rw [hw2, abs_of_pos (by linarith : (0 : ℝ) < z₂)] at hle; exact hle
            have hw3_eq : w 3 = u 1 / d_fade z₂ := by
              have h := hg₃_fade (g₁.toEquiv z0) (by rw [hg1]; exact abs_le.mp hs₁) (by rw [hg1]; exact hdiv_le hu0) (Or.inr (by rw [← hw_eq]; linarith))
              rw [hw_eq, h, hg1]; rfl
            exact Or.inr ⟨⟨hz147, hz148⟩, hu0_lt, hu1, hw0, hw1, hw2, hw3_eq, hclr.2.1, hw3_le, hpos3, hneg3⟩
        · push Not at hz148
          have hw_eq : w = g₁.toEquiv z0 := by
            change Φ_euc (g₃.toEquiv (g₁.toEquiv z0)) = _
            rw [hg₃_fix_z2 _ (by rw [hk1.2.1]; exact hz148), hΦe_z2 _ (by rw [hk1.2.1]; change 73 / 64 ≤ z₂; linarith)]
          have hw3 : w 3 = u 1 := by rw [hw_eq, hk1.2.2]; rfl
          exact ⟨hsz2 (by rw [hw_eq, hk1.2.1]; rfl),
            fun h => by rw [hw3] at h; rw [h.2.1, abs_zero] at hu1; dsimp [ρ_s] at hu1; linarith,
            Or.inl (Or.inr (Or.inr (Or.inl (by rw [hw3]; linarith))))⟩
  · intro s₁ z₂ u hs₁ hz2_lo hz2_hi hu0 hu1 hu1_bd
    let z0 : Euc4 := WithLp.toLp 2 ![s₁, c₁ + u 0, z₂, u 1]
    have hzK : z0 ∈ K_tot := ⟨hs₁.trans (by norm_num), (abs_add_le c₁ (u 0)).trans (by dsimp [ρ_s] at *; linarith),
      by change |z₂| ≤ 75 / 64; rw [abs_of_pos (by linarith)]; linarith, hu1.trans (by norm_num)⟩
    rw [hΦ_on z0 hzK]; apply congrArg Φ_sub
    have hg1 := hg1_lin' s₁ (u 0) z₂ (u 1) hs₁ ⟨by linarith, hz2_hi⟩ hu0 (hu1.trans (by norm_num))
    have hw_eq : g_tot.toEquiv z0 = g₃.toEquiv (g₁.toEquiv z0) :=
      hΦe_z2 _ (by change 73 / 64 ≤ (g₃.toEquiv (g₁.toEquiv z0)) 2; rw [(hg₃_keep _).2.2, hg1]; change 73 / 64 ≤ z₂; linarith)
    rw [hw_eq]; ext k; fin_cases k
    · change (g₃.toEquiv (g₁.toEquiv z0)) 0 = s₁; rw [(hg₃_keep _).1, hg1]; rfl
    · change (g₃.toEquiv (g₁.toEquiv z0)) 1 = u 0 / (9 * ρ_s); rw [(hg₃_keep _).2.1, hg1]; rfl
    · change (g₃.toEquiv (g₁.toEquiv z0)) 2 = z₂; rw [(hg₃_keep _).2.2, hg1]; rfl
    · change (g₃.toEquiv (g₁.toEquiv z0)) 3 = u 1 / d_fade z₂
      have h := hg₃_fade (g₁.toEquiv z0) (by rw [hg1]; exact abs_le.mp hs₁) (by rw [hg1]; exact hdiv_le hu0) (Or.inl (by rw [hg1]; exact hu1_bd))
      rw [h, hg1]; rfl

end NeckSafeCenteredPush

#print axioms Poincare4DModern.Core.swFinalGroupA0B_neckSafe_centered_torusDock_push

end Poincare4DModern.Core
