/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_SwMultiGlue_05A_UnshearedModel2HitFinger4D
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_SwP1LinkA_01A_MasterChartAndStretch4D
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_SwP1LinkA_03_MultiPSpacingAndFlankRimsToP1Wire4D

set_option maxSynthPendingDepth 3

noncomputable section


/-!
# Path Alpha Multi-Crossing Glue Module 05B: Unified A+B Torus-Dock Push & Lifted `#235` Quarter-Bends (`SwMultiGlue_05B`)
(`BKKPR15_16Stage4_SwarmP1AF3_SwMultiGlue_05B_UnifiedTorusDockPushAndBends4D`)

Lifts `g₁ ≫ g₃ ≫ Φ_euc` and BOTH `#235` quarter-circle exterior bends `(A_plus, A_minus)` onto ANY
regular injective 4D torus-docking chart `Φ_sub : U_sub → M` (identical for A-partner & B-partner!).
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

section UnifiedTorusDockPushAndBends

variable {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]

private def swMultiGlue05Swap13 : SmoothEucDiffeo 4 where
  toEquiv :=
    { toFun := fun z => WithLp.toLp 2 ![z 0, z 3, z 2, z 1]
      invFun := fun z => WithLp.toLp 2 ![z 0, z 3, z 2, z 1]
      left_inv := fun z => by ext i; fin_cases i <;> rfl
      right_inv := fun z => by ext i; fin_cases i <;> rfl }
  contDiff_toFun :=
    (EuclideanSpace.equiv (Fin 4) ℝ).symm.toContinuousLinearEquiv.contDiff.comp (contDiff_pi.mpr fun i => by
      fin_cases i
      · exact (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 4)).contDiff
      · exact (EuclideanSpace.proj (𝕜 := ℝ) (3 : Fin 4)).contDiff
      · exact (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 4)).contDiff
      · exact (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 4)).contDiff)
  contDiff_invFun :=
    (EuclideanSpace.equiv (Fin 4) ℝ).symm.toContinuousLinearEquiv.contDiff.comp (contDiff_pi.mpr fun i => by
      fin_cases i
      · exact (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 4)).contDiff
      · exact (EuclideanSpace.proj (𝕜 := ℝ) (3 : Fin 4)).contDiff
      · exact (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 4)).contDiff
      · exact (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 4)).contDiff)

/-- **Unified A+B Torus-Dock Pre-Stretch + Flank-Safe Unsheared 2-Hit Finger (`swMultiGlue05_unified_torusDock_unshearedPush`)**:
Lifts `g₁ ≫ g₃ ≫ Φ_euc` (`d_loc = 1/64, ρ_s = 1/4096`) onto ANY regular injective 4D torus-docking
chart `Φ_sub : U_sub → M` (`U_sub = {|z 0| < 3/16, |z 1| < 11/16, ‖snd z‖ < 2}` — works identically
for BOTH A-partner `SwAlphaBody_10` AND B-partner `SwV3BGlue_07`!). -/
theorem swMultiGlue05_unified_torusDock_unshearedPush
    (Φ_sub : Euc4 → M)
    (hΦ_cd : ContMDiffOn (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ Φ_sub
      {z : Euc4 | |z 0| < 3 / 16 ∧ |z 1| < 11 / 16 ∧ ‖euc4SndCLM z‖ < 2})
    (hΦ_bij : ∀ z ∈ {z : Euc4 | |z 0| < 3 / 16 ∧ |z 1| < 11 / 16 ∧ ‖euc4SndCLM z‖ < 2},
      Function.Bijective (fderiv ℝ (chartAt Euc4 (Φ_sub z) ∘ Φ_sub) z))
    (hΦ_inj : Set.InjOn Φ_sub {z : Euc4 | |z 0| < 3 / 16 ∧ |z 1| < 11 / 16 ∧ ‖euc4SndCLM z‖ < 2}) :
    let U_sub : Set Euc4 := {z : Euc4 | |z 0| < 3 / 16 ∧ |z 1| < 11 / 16 ∧ ‖euc4SndCLM z‖ < 2}
    let B_tot : Set Euc4 := {z : Euc4 | |z 0| < 1 / 8 ∧ |z 1| < 21 / 32 ∧ |z 2| < 73 / 64 ∧ |z 3| < 19 / 16}
    let ρ_s : ℝ := 1 / 4096
    let cP : Euc 2 := WithLp.toLp 2 ![(9 / 2) * ρ_s, 0]
    let cM : Euc 2 := WithLp.toLp 2 ![-(9 / 2) * ρ_s, 0]
    ∃ Φ_tor : SmoothDiffeo4D M,
      B_tot ⊆ U_sub ∧
      (∀ x : M, x ∉ Φ_sub '' B_tot → Φ_tor x = x) ∧
      MapsTo Φ_tor (Φ_sub '' B_tot) (Φ_sub '' B_tot) ∧
      -- Exact full-4D-fiber unsheared positive puncture collar `‖u - cP‖ ≤ (1 + 1/512) * (17/16) * ρ_s`:
      (∀ (u : Euc 2) (s₁ dv : ℝ), ‖u - cP‖ ≤ (1 + 1 / 512) * (17 / 16) * ρ_s →
        |s₁| ≤ 1 / 16 → |dv| ≤ 1 / 8192 →
        Φ_tor (Φ_sub (WithLp.toLp 2 ![s₁, u 0, 9 / 8 + dv, u 1])) =
          Φ_sub (WithLp.toLp 2 ![s₁, 1 / 2 - dv / 9, (u 0 - (9 / 2) * ρ_s) / ρ_s, u 1 / ρ_s])) ∧
      -- Exact full-4D-fiber unsheared negative puncture collar `‖u - cM‖ ≤ (1 + 1/512) * (17/16) * ρ_s`:
      (∀ (u : Euc 2) (s₁ dv : ℝ), ‖u - cM‖ ≤ (1 + 1 / 512) * (17 / 16) * ρ_s →
        |s₁| ≤ 1 / 16 → |dv| ≤ 1 / 8192 →
        Φ_tor (Φ_sub (WithLp.toLp 2 ![s₁, u 0, 9 / 8 + dv, u 1])) =
          Φ_sub (WithLp.toLp 2 ![s₁, -(1 / 2) + dv / 9, -((u 0 + (9 / 2) * ρ_s) / ρ_s), u 1 / ρ_s])) ∧
      -- Kept 2D core (`s₁ = 0, dv = 0`) on `‖u‖ ≤ 1/64` outside both excised `(17/16)*ρ_s` discs:
      (∀ u : Euc 2, ‖u‖ ≤ 1 / 64 →
        (17 / 16) * ρ_s ≤ ‖u - cP‖ → (17 / 16) * ρ_s ≤ ‖u - cM‖ →
        ∃ w ∈ U_sub, Φ_tor (Φ_sub (WithLp.toLp 2 ![(0 : ℝ), u 0, 9 / 8, u 1])) = Φ_sub w ∧
          ((17 / 16) * ρ_s < ‖u - cP‖ → (17 / 16) * ρ_s < ‖u - cM‖ → (17 / 16 : ℝ) < ‖euc4SndCLM w‖) ∧
          (17 / 16 : ℝ) ≤ ‖euc4SndCLM w‖ ∧
          ((3 / 8 ≤ |w 1| ∧ |w 1| ≤ 5 / 8) ∨ |w 3| ≤ 1 / 8) ∧
          (w 2 = -(9 / 8) ∨ 3 / 8 < |w 1|)) ∧
      -- Full-width 4D horizontal-sheet wall-clearance across ALL `|z 1| < 11/16`:
      (∀ z ∈ U_sub, |z 0| ≤ 1 / 16 → |z 2 - 9 / 8| ≤ 1 / 8192 → |z 3| < 1 / 8 →
        ∃ w ∈ U_sub, Φ_tor (Φ_sub z) = Φ_sub w ∧
          ((3 / 8 ≤ |w 1| ∧ |w 1| ≤ 5 / 8) ∨ (1 < ‖euc4SndCLM w‖ ∧ |w 3| ≤ 1 / 2))) := by
  intro U_sub B_tot ρ_s cP cM
  have hU_open : IsOpen U_sub :=
    (isOpen_lt (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 4)).continuous.abs continuous_const).inter
      ((isOpen_lt (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 4)).continuous.abs continuous_const).inter
        (isOpen_lt euc4SndCLM.continuous.norm continuous_const))
  let K_tot : Set Euc4 := {z : Euc4 | |z 0| ≤ 1 / 8 ∧ |z 1| ≤ 21 / 32 ∧ |z 2| ≤ 73 / 64 ∧ |z 3| ≤ 19 / 16}
  have hBtot_open : IsOpen B_tot :=
    (isOpen_lt (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 4)).continuous.abs continuous_const).inter
      ((isOpen_lt (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 4)).continuous.abs continuous_const).inter
        ((isOpen_lt (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 4)).continuous.abs continuous_const).inter
          (isOpen_lt (EuclideanSpace.proj (𝕜 := ℝ) (3 : Fin 4)).continuous.abs continuous_const)))
  have hKtot_cl : IsClosed K_tot :=
    (isClosed_le (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 4)).continuous.abs continuous_const).inter
      ((isClosed_le (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 4)).continuous.abs continuous_const).inter
        ((isClosed_le (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 4)).continuous.abs continuous_const).inter
          (isClosed_le (EuclideanSpace.proj (𝕜 := ℝ) (3 : Fin 4)).continuous.abs continuous_const)))
  have hKtot_cpt : IsCompact K_tot := by
    refine (isCompact_closedBall (0 : Euc4) 3).of_isClosed_subset hKtot_cl fun z hz => ?_
    rw [mem_closedBall_zero_iff]
    have hsq : ‖z‖ ^ 2 = (z 0) ^ 2 + (z 1) ^ 2 + (z 2) ^ 2 + (z 3) ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_four]; simp [Real.norm_eq_abs, sq_abs]
    have h0 : (z 0) ^ 2 ≤ (1 / 8 : ℝ) ^ 2 := by rw [← sq_abs]; nlinarith [abs_nonneg (z 0), hz.1]
    have h1 : (z 1) ^ 2 ≤ (21 / 32 : ℝ) ^ 2 := by rw [← sq_abs]; nlinarith [abs_nonneg (z 1), hz.2.1]
    have h2 : (z 2) ^ 2 ≤ (73 / 64 : ℝ) ^ 2 := by rw [← sq_abs]; nlinarith [abs_nonneg (z 2), hz.2.2.1]
    have h3 : (z 3) ^ 2 ≤ (19 / 16 : ℝ) ^ 2 := by rw [← sq_abs]; nlinarith [abs_nonneg (z 3), hz.2.2.2]
    nlinarith [norm_nonneg z]
  have hBK : B_tot ⊆ K_tot := fun _ h => ⟨h.1.le, h.2.1.le, h.2.2.1.le, h.2.2.2.le⟩
  have hKU : K_tot ⊆ U_sub := fun z hz => by
    refine ⟨hz.1.trans_lt (by norm_num), hz.2.1.trans_lt (by norm_num), ?_⟩
    have hsq := swMultiGlue05_snd_norm_sq z
    have h2 : (z 2) ^ 2 ≤ (73 / 64 : ℝ) ^ 2 := by rw [← sq_abs]; nlinarith [abs_nonneg (z 2), hz.2.2.1]
    have h3 : (z 3) ^ 2 ≤ (19 / 16 : ℝ) ^ 2 := by rw [← sq_abs]; nlinarith [abs_nonneg (z 3), hz.2.2.2]
    nlinarith [norm_nonneg (euc4SndCLM z)]
  -- Pre-stretches `g₁, g₃` with `lam = 9 * ρ_s = 9 / 4096`:
  obtain ⟨g₁, hg₁_keep, hg₁_fix, hg₁_lin⟩ := swP1LinkA_coord1_preWall_stretch_euc4
    (lam := 9 * ρ_s) (R_b := 5 / 8) (R_c := 21 / 32)
    (a₀ := -(1 / 16)) (b₀ := 1 / 16) (δ₀ := 1 / 16)
    (a₂ := 143 / 128) (b₂ := 145 / 128) (δ₂ := 1 / 128)
    (a₃ := -(1 / 8)) (b₃ := 1 / 8) (δ₃ := 1 / 64)
    (by dsimp [ρ_s]; norm_num) (by dsimp [ρ_s]; norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  obtain ⟨g₃0, hg₃0_keep, hg₃0_fix, hg₃0_lin⟩ := swP1LinkA_coord1_preWall_stretch_euc4
    (lam := 9 * ρ_s) (R_b := 35 / 288) (R_c := 1 / 8)
    (a₀ := -(1 / 16)) (b₀ := 1 / 16) (δ₀ := 1 / 16)
    (a₂ := 143 / 128) (b₂ := 145 / 128) (δ₂ := 1 / 128)
    (a₃ := -(5 / 8)) (b₃ := 5 / 8) (δ₃ := 1 / 32)
    (by dsimp [ρ_s]; norm_num) (by dsimp [ρ_s]; norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  let g₃ : SmoothEucDiffeo 4 := (swMultiGlue05Swap13.trans g₃0).trans swMultiGlue05Swap13
  obtain ⟨Φ_euc, hΦe_cd, hΦe_symm, hΦe_fix, hΦe_flP, hΦe_flN, hΦe_mid, hΦe_pos, hΦe_neg, hΦe_kept⟩ :=
    swMultiGlue05_flankSafe_unsheared_model2HitFinger
  let g_fin : SmoothEucDiffeo 4 := ⟨Φ_euc.toEquiv, hΦe_cd, hΦe_symm⟩
  let g_tot : SmoothEucDiffeo 4 := (g₁.trans g₃).trans g_fin
  have hg₁_id (z : Euc4) (hz : z ∉ B_tot) : g₁.toEquiv z = z :=
    hg₁_fix z fun hs => hz ⟨abs_lt.mpr ⟨by linarith [hs.1.1], by linarith [hs.1.2]⟩,
      hs.2.1, abs_lt.mpr ⟨by linarith [hs.2.2.1.1], by linarith [hs.2.2.1.2]⟩,
      abs_lt.mpr ⟨by linarith [hs.2.2.2.1], by linarith [hs.2.2.2.2]⟩⟩
  have hg₃_id (z : Euc4) (hz : z ∉ B_tot) : g₃.toEquiv z = z := by
    change swMultiGlue05Swap13.toEquiv (g₃0.toEquiv (swMultiGlue05Swap13.toEquiv z)) = z
    rw [hg₃0_fix (swMultiGlue05Swap13.toEquiv z) fun hs => by
      have h0 : z 0 ∈ Set.Ioo (-(1 / 16) - 1 / 16 : ℝ) (1 / 16 + 1 / 16) := hs.1
      have h3 : |z 3| < 1 / 8 := hs.2.1
      have h2 : z 2 ∈ Set.Ioo (143 / 128 - 1 / 128 : ℝ) (145 / 128 + 1 / 128) := hs.2.2.1
      have h1 : z 1 ∈ Set.Ioo (-(5 / 8) - 1 / 32 : ℝ) (5 / 8 + 1 / 32) := hs.2.2.2
      exact hz ⟨abs_lt.mpr ⟨by linarith [h0.1], by linarith [h0.2]⟩,
        abs_lt.mpr ⟨by linarith [h1.1], by linarith [h1.2]⟩,
        abs_lt.mpr ⟨by linarith [h2.1], by linarith [h2.2]⟩, by linarith⟩]
    exact swMultiGlue05Swap13.toEquiv.left_inv z
  have hgtot_id (z : Euc4) (hz : z ∉ B_tot) : g_tot.toEquiv z = z := by
    change Φ_euc (g₃.toEquiv (g₁.toEquiv z)) = z
    rw [hg₁_id z hz, hg₃_id z hz, (hΦe_fix z (by
      by_contra hnot; push Not at hnot
      exact hz ⟨hnot.1, by linarith [hnot.2.1], hnot.2.2.1, hnot.2.2.2⟩)).1]
  obtain ⟨Φ_tor, hΦ_on, hΦ_out, hΦ_maps⟩ := exists_smoothDiffeo4D_of_compact_supported
    hU_open hBtot_open hKtot_cpt hBK hKU hΦ_cd hΦ_bij hΦ_inj g_tot hgtot_id
  have hg₃_keep (z : Euc4) : (g₃.toEquiv z) 0 = z 0 ∧ (g₃.toEquiv z) 1 = z 1 ∧ (g₃.toEquiv z) 2 = z 2 := by
    have hk := hg₃0_keep (swMultiGlue05Swap13.toEquiv z); exact ⟨hk.1, hk.2.2, hk.2.1⟩
  have hg₃_lin (z : Euc4) (h0 : z 0 ∈ Set.Icc (-(1 / 16)) (1 / 16)) (h1 : |z 1| ≤ 5 / 8)
      (h2 : z 2 ∈ Set.Icc (143 / 128) (145 / 128)) (h3 : |z 3| ≤ 9 * ρ_s * (35 / 288)) :
      g₃.toEquiv z = WithLp.toLp 2 ![z 0, z 1, z 2, (9 * ρ_s)⁻¹ * z 3] := by
    change swMultiGlue05Swap13.toEquiv (g₃0.toEquiv (swMultiGlue05Swap13.toEquiv z)) = _
    rw [hg₃0_lin (swMultiGlue05Swap13.toEquiv z) h0 h3 h2 (abs_le.mp h1)]; ext k; fin_cases k <;> rfl
  have hgst_lin (s₁ u₀ dv u₁ : ℝ) (hs₁ : |s₁| ≤ 1 / 16) (hdv : |dv| ≤ 1 / 8192)
      (hu₀ : |u₀| ≤ 9 * ρ_s * (5 / 8)) (hu₁ : |u₁| ≤ 9 * ρ_s * (35 / 288)) :
      g₃.toEquiv (g₁.toEquiv (WithLp.toLp 2 ![s₁, u₀, 9 / 8 + dv, u₁])) =
        WithLp.toLp 2 ![s₁, u₀ / (9 * ρ_s), 9 / 8 + dv, u₁ / (9 * ρ_s)] := by
    have hdv_b : 9 / 8 + dv ∈ Set.Icc (143 / 128 : ℝ) (145 / 128) :=
      ⟨by linarith [(abs_le.mp hdv).1], by linarith [(abs_le.mp hdv).2]⟩
    have hu1_8 : |u₁| ≤ 1 / 8 := hu₁.trans (by dsimp [ρ_s]; norm_num)
    have h1 : g₁.toEquiv (WithLp.toLp 2 ![s₁, u₀, 9 / 8 + dv, u₁]) =
        WithLp.toLp 2 ![s₁, (9 * ρ_s)⁻¹ * u₀, 9 / 8 + dv, u₁] :=
      hg₁_lin _ (abs_le.mp hs₁) hu₀ hdv_b (abs_le.mp hu1_8)
    have h1_le : |(9 * ρ_s)⁻¹ * u₀| ≤ 5 / 8 := by
      rw [abs_mul, abs_inv, abs_of_pos (by dsimp [ρ_s]; norm_num : (0 : ℝ) < 9 * ρ_s)]
      have : (9 * ρ_s)⁻¹ * (9 * ρ_s * (5 / 8)) = 5 / 8 := by dsimp [ρ_s]; norm_num
      nlinarith [show (0 : ℝ) < (9 * ρ_s)⁻¹ by dsimp [ρ_s]; norm_num]
    rw [h1, hg₃_lin _ (abs_le.mp hs₁) h1_le hdv_b hu₁]
    ext k; fin_cases k <;> simp [div_eq_inv_mul]
  have hg₁_out (u₀ u₁ : ℝ) (hlo : 9 * ρ_s * (5 / 8) < |u₀|) (hhi : |u₀| < 21 / 32) (hu1 : |u₁| ≤ 1 / 8) :
      5 / 8 < |(g₁.toEquiv (WithLp.toLp 2 ![(0 : ℝ), u₀, 9 / 8, u₁])) 1| := by
    let z : Euc4 := WithLp.toLp 2 ![(0 : ℝ), u₀, 9 / 8, u₁]
    have hk := hg₁_keep z
    by_contra hle; push Not at hle
    let w : Euc4 := WithLp.toLp 2 ![(0 : ℝ), 9 * ρ_s * (g₁.toEquiv z) 1, 9 / 8, u₁]
    have hw1 : |9 * ρ_s * (g₁.toEquiv z) 1| ≤ 9 * ρ_s * (5 / 8) := by
      rw [abs_mul, abs_of_pos (by dsimp [ρ_s]; norm_num : (0 : ℝ) < 9 * ρ_s)]; nlinarith [show (0 : ℝ) < 9 * ρ_s by dsimp [ρ_s]; norm_num]
    have hgw : g₁.toEquiv w = g₁.toEquiv z := by
      rw [hg₁_lin w (by change (0 : ℝ) ∈ Set.Icc _ _; norm_num) hw1 (by change (9 / 8 : ℝ) ∈ Set.Icc _ _; norm_num) (abs_le.mp hu1)]
      ext i; fin_cases i
      · exact hk.1.symm
      · change (9 * ρ_s)⁻¹ * (9 * ρ_s * (g₁.toEquiv z) 1) = (g₁.toEquiv z) 1
        dsimp [ρ_s]; ring
      · exact hk.2.1.symm
      · exact hk.2.2.symm
    have hEq1 : w 1 = z 1 := congrArg (fun q : Euc4 => q 1) (g₁.toEquiv.injective hgw)
    change 9 * ρ_s * (g₁.toEquiv z) 1 = u₀ at hEq1; linarith [hEq1 ▸ hw1]
  have hg₃_out (s₂ u₁ : ℝ) (hs₂ : |s₂| ≤ 5 / 8) (hlo : 9 * ρ_s * (35 / 288) < |u₁|) (hhi : |u₁| < 1 / 8) :
      35 / 288 < |(g₃.toEquiv (WithLp.toLp 2 ![(0 : ℝ), s₂, 9 / 8, u₁])) 3| ∧
      |(g₃.toEquiv (WithLp.toLp 2 ![(0 : ℝ), s₂, 9 / 8, u₁])) 3| < 1 / 8 := by
    let z : Euc4 := WithLp.toLp 2 ![(0 : ℝ), s₂, 9 / 8, u₁]
    have hk := hg₃_keep z
    refine ⟨?_, ?_⟩
    · by_contra hle; push Not at hle
      let q : Euc4 := WithLp.toLp 2 ![(0 : ℝ), s₂, 9 / 8, 9 * ρ_s * (g₃.toEquiv z) 3]
      have hq3 : |9 * ρ_s * (g₃.toEquiv z) 3| ≤ 9 * ρ_s * (35 / 288) := by
        rw [abs_mul, abs_of_pos (by dsimp [ρ_s]; norm_num : (0 : ℝ) < 9 * ρ_s)]; nlinarith [show (0 : ℝ) < 9 * ρ_s by dsimp [ρ_s]; norm_num]
      have hgq : g₃.toEquiv q = g₃.toEquiv z := by
        rw [hg₃_lin q (by change (0 : ℝ) ∈ Set.Icc _ _; norm_num) hs₂ (by change (9 / 8 : ℝ) ∈ Set.Icc _ _; norm_num) hq3]
        ext i; fin_cases i
        · exact hk.1.symm
        · exact hk.2.1.symm
        · exact hk.2.2.symm
        · change (9 * ρ_s)⁻¹ * (9 * ρ_s * (g₃.toEquiv z) 3) = (g₃.toEquiv z) 3; dsimp [ρ_s]; ring
      have hEq3 : q 3 = z 3 := congrArg (fun t : Euc4 => t 3) (g₃.toEquiv.injective hgq)
      change 9 * ρ_s * (g₃.toEquiv z) 3 = u₁ at hEq3; linarith [hEq3 ▸ hq3]
    · by_contra hge; push Not at hge
      have hfix : g₃.toEquiv (g₃.toEquiv z) = g₃.toEquiv z := by
        change swMultiGlue05Swap13.toEquiv (g₃0.toEquiv (swMultiGlue05Swap13.toEquiv (g₃.toEquiv z))) = g₃.toEquiv z
        rw [hg₃0_fix _ (fun hs => by have h1' : |(g₃.toEquiv z) 3| < 1 / 8 := hs.2.1; linarith)]
        exact swMultiGlue05Swap13.toEquiv.left_inv _
      have hEq3 : (g₃.toEquiv z) 3 = u₁ := congrArg (fun t : Euc4 => t 3) (g₃.toEquiv.injective hfix)
      rw [hEq3] at hge; linarith
  have hgtot_pres_B (z : Euc4) (hz : z ∈ B_tot) : g_tot.toEquiv z ∈ B_tot := by
    by_contra hnot
    exact hnot ((g_tot.toEquiv.injective (hgtot_id (g_tot.toEquiv z) hnot)).symm ▸ hz)
  refine ⟨Φ_tor, hBK.trans hKU, hΦ_out, hΦ_maps, ?_, ?_, ?_, ?_⟩
  · -- Full-4D-fiber unsheared positive puncture collar:
    intro u s₁ dv hdu hs₁ hdv
    have hu0 : |u 0 - (9 / 2) * ρ_s| ≤ (1 + 1 / 512) * (17 / 16) * ρ_s :=
      (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le (u - cP) 0).trans hdu
    have hu1 : |u 1| ≤ (1 + 1 / 512) * (17 / 16) * ρ_s := by
      have h := (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le (u - cP) 1).trans hdu
      simpa [cP, PiLp.sub_apply] using h
    have hu0_le : |u 0| ≤ 9 * ρ_s * (5 / 8) :=
      abs_le.mpr ⟨by dsimp [ρ_s] at *; linarith [(abs_le.mp hu0).1], by dsimp [ρ_s] at *; linarith [(abs_le.mp hu0).2]⟩
    have hu1_le : |u 1| ≤ 9 * ρ_s * (35 / 288) := by dsimp [ρ_s] at *; linarith
    have hzK : (WithLp.toLp 2 ![s₁, u 0, 9 / 8 + dv, u 1] : Euc4) ∈ K_tot :=
      ⟨hs₁.trans (by norm_num), hu0_le.trans (by dsimp [ρ_s]; norm_num),
        by change |9 / 8 + dv| ≤ 73 / 64; exact abs_le.mpr ⟨by linarith [(abs_le.mp hdv).1], by linarith [(abs_le.mp hdv).2]⟩,
        hu1_le.trans (by dsimp [ρ_s]; norm_num)⟩
    rw [hΦ_on _ hzK]
    change Φ_sub (Φ_euc (g₃.toEquiv (g₁.toEquiv (WithLp.toLp 2 ![s₁, u 0, 9 / 8 + dv, u 1])))) = _
    rw [hgst_lin s₁ (u 0) dv (u 1) hs₁ hdv hu0_le hu1_le,
      hΦe_pos s₁ (u 0 / (9 * ρ_s)) dv (u 1 / (9 * ρ_s)) hs₁ hdv
        (by rw [show u 0 / (9 * ρ_s) - 1 / 2 = (u 0 - (9 / 2) * ρ_s) / (9 * ρ_s) by dsimp [ρ_s]; ring,
            abs_div, abs_of_pos (by dsimp [ρ_s]; norm_num : (0 : ℝ) < 9 * ρ_s),
            div_le_iff₀ (by dsimp [ρ_s]; norm_num : (0 : ℝ) < 9 * ρ_s)]; dsimp [ρ_s] at *; linarith)
        (by rw [abs_div, abs_of_pos (by dsimp [ρ_s]; norm_num : (0 : ℝ) < 9 * ρ_s),
            div_le_iff₀ (by dsimp [ρ_s]; norm_num : (0 : ℝ) < 9 * ρ_s)]; dsimp [ρ_s] at *; linarith)]
    congr 1; ext k; fin_cases k <;> (simp [ρ_s]; try ring)
  · -- Full-4D-fiber unsheared negative puncture collar:
    intro u s₁ dv hdu hs₁ hdv
    have hu0 : |u 0 + (9 / 2) * ρ_s| ≤ (1 + 1 / 512) * (17 / 16) * ρ_s := by
      have h := (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le (u - cM) 0).trans hdu
      simpa [cM, sub_neg_eq_add] using h
    have hu1 : |u 1| ≤ (1 + 1 / 512) * (17 / 16) * ρ_s := by
      have h := (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le (u - cM) 1).trans hdu
      simpa [cM, PiLp.sub_apply] using h
    have hu0_le : |u 0| ≤ 9 * ρ_s * (5 / 8) :=
      abs_le.mpr ⟨by dsimp [ρ_s] at *; linarith [(abs_le.mp hu0).1], by dsimp [ρ_s] at *; linarith [(abs_le.mp hu0).2]⟩
    have hu1_le : |u 1| ≤ 9 * ρ_s * (35 / 288) := by dsimp [ρ_s] at *; linarith
    have hzK : (WithLp.toLp 2 ![s₁, u 0, 9 / 8 + dv, u 1] : Euc4) ∈ K_tot :=
      ⟨hs₁.trans (by norm_num), hu0_le.trans (by dsimp [ρ_s]; norm_num),
        by change |9 / 8 + dv| ≤ 73 / 64; exact abs_le.mpr ⟨by linarith [(abs_le.mp hdv).1], by linarith [(abs_le.mp hdv).2]⟩,
        hu1_le.trans (by dsimp [ρ_s]; norm_num)⟩
    rw [hΦ_on _ hzK]
    change Φ_sub (Φ_euc (g₃.toEquiv (g₁.toEquiv (WithLp.toLp 2 ![s₁, u 0, 9 / 8 + dv, u 1])))) = _
    rw [hgst_lin s₁ (u 0) dv (u 1) hs₁ hdv hu0_le hu1_le,
      hΦe_neg s₁ (u 0 / (9 * ρ_s)) dv (u 1 / (9 * ρ_s)) hs₁ hdv
        (by rw [show u 0 / (9 * ρ_s) + 1 / 2 = (u 0 + (9 / 2) * ρ_s) / (9 * ρ_s) by dsimp [ρ_s]; ring,
            abs_div, abs_of_pos (by dsimp [ρ_s]; norm_num : (0 : ℝ) < 9 * ρ_s),
            div_le_iff₀ (by dsimp [ρ_s]; norm_num : (0 : ℝ) < 9 * ρ_s)]; dsimp [ρ_s] at *; linarith)
        (by rw [abs_div, abs_of_pos (by dsimp [ρ_s]; norm_num : (0 : ℝ) < 9 * ρ_s),
            div_le_iff₀ (by dsimp [ρ_s]; norm_num : (0 : ℝ) < 9 * ρ_s)]; dsimp [ρ_s] at *; linarith)]
    congr 1; ext k; fin_cases k <;> (simp [ρ_s]; try ring)
  · -- Kept 2D core (`s₁ = 0, dv = 0`) on `‖u‖ ≤ 1/64` outside both excised `(17/16)*ρ_s` discs:
    intro u hu hgeP hgeM
    have hu0_le64 : |u 0| ≤ 1 / 64 := (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le u 0).trans hu
    have hu1_le64 : |u 1| ≤ 1 / 64 := (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le u 1).trans hu
    have hzB : (WithLp.toLp 2 ![(0 : ℝ), u 0, 9 / 8, u 1] : Euc4) ∈ B_tot :=
      ⟨by norm_num, hu0_le64.trans_lt (by norm_num), by norm_num, hu1_le64.trans_lt (by norm_num)⟩
    refine ⟨g_tot.toEquiv (WithLp.toLp 2 ![(0 : ℝ), u 0, 9 / 8, u 1]), hKU (hBK (hgtot_pres_B _ hzB)),
      hΦ_on _ (hBK hzB), ?_⟩
    by_cases h1 : |u 0| ≤ 9 * ρ_s * (5 / 8)
    · by_cases h3 : |u 1| ≤ 9 * ρ_s * (35 / 288)
      · have hg_eq : g_tot.toEquiv (WithLp.toLp 2 ![(0 : ℝ), u 0, 9 / 8, u 1]) =
            Φ_euc (WithLp.toLp 2 ![(0 : ℝ), u 0 / (9 * ρ_s), 9 / 8, u 1 / (9 * ρ_s)]) := by
          change Φ_euc (g₃.toEquiv (g₁.toEquiv (WithLp.toLp 2 ![(0 : ℝ), u 0, 9 / 8, u 1]))) = _
          simpa using congrArg Φ_euc (hgst_lin 0 (u 0) 0 (u 1) (by norm_num) (by norm_num) h1 h3)
        rw [hg_eq]
        have hv2_8 : |u 1 / (9 * ρ_s)| ≤ 1 / 8 := by
          rw [abs_div, abs_of_pos (by dsimp [ρ_s]; norm_num : (0 : ℝ) < 9 * ρ_s),
            div_le_iff₀ (by dsimp [ρ_s]; norm_num : (0 : ℝ) < 9 * ρ_s)]; dsimp [ρ_s] at *; linarith
        have hsqP : (9 * (u 0 / (9 * ρ_s) - 1 / 2)) ^ 2 + (9 * (u 1 / (9 * ρ_s))) ^ 2 = ‖u - cP‖ ^ 2 / ρ_s ^ 2 := by
          rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
          simp only [cP, PiLp.sub_apply, Matrix.cons_val_zero, Matrix.cons_val_one, sub_zero, Real.norm_eq_abs, sq_abs]
          dsimp [ρ_s]; ring
        have hsqM : (9 * (u 0 / (9 * ρ_s) + 1 / 2)) ^ 2 + (9 * (u 1 / (9 * ρ_s))) ^ 2 = ‖u - cM‖ ^ 2 / ρ_s ^ 2 := by
          rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
          simp only [cM, PiLp.sub_apply, Matrix.cons_val_zero, Matrix.cons_val_one, sub_zero,
            Real.norm_eq_abs, sq_abs]
          dsimp [ρ_s]; ring
        by_cases hEqP : ‖u - cP‖ = (17 / 16) * ρ_s
        · have hExact := hΦe_pos 0 (u 0 / (9 * ρ_s)) 0 (u 1 / (9 * ρ_s)) (by norm_num) (by norm_num)
            (by have h0 := (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le (u - cP) 0).trans hEqP.le
                have h0' : |u 0 - (9 / 2) * ρ_s| ≤ (17 / 16) * ρ_s := by simpa [cP, PiLp.sub_apply] using h0
                rw [show u 0 / (9 * ρ_s) - 1 / 2 = (u 0 - (9 / 2) * ρ_s) / (9 * ρ_s) by dsimp [ρ_s]; ring,
                  abs_div, abs_of_pos (by dsimp [ρ_s]; norm_num : (0 : ℝ) < 9 * ρ_s),
                  div_le_iff₀ (by dsimp [ρ_s]; norm_num : (0 : ℝ) < 9 * ρ_s)]; dsimp [ρ_s] at *; linarith)
            (by have h1 := (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le (u - cP) 1).trans hEqP.le
                have h1' : |u 1| ≤ (17 / 16) * ρ_s := by simpa [cP, PiLp.sub_apply] using h1
                rw [abs_div, abs_of_pos (by dsimp [ρ_s]; norm_num : (0 : ℝ) < 9 * ρ_s),
                  div_le_iff₀ (by dsimp [ρ_s]; norm_num : (0 : ℝ) < 9 * ρ_s)]; dsimp [ρ_s] at *; linarith)
          simp only [add_zero, zero_div, sub_zero] at hExact; rw [hExact]
          refine ⟨fun hlt _ => absurd hEqP hlt.ne', ?_, Or.inl ⟨by norm_num, by norm_num⟩, Or.inr (by norm_num)⟩
          have hsq := swMultiGlue05_snd_norm_sq (WithLp.toLp 2 ![(0 : ℝ), 1 / 2, 9 * (u 0 / (9 * ρ_s) - 1 / 2), 9 * (u 1 / (9 * ρ_s))])
          change ‖euc4SndCLM _‖ ^ 2 = (9 * (u 0 / (9 * ρ_s) - 1 / 2)) ^ 2 + (9 * (u 1 / (9 * ρ_s))) ^ 2 at hsq
          rw [hsqP, hEqP] at hsq; dsimp [ρ_s] at hsq
          nlinarith [norm_nonneg (euc4SndCLM (WithLp.toLp 2 ![(0 : ℝ), 1 / 2, 9 * (u 0 / (9 * ρ_s) - 1 / 2), 9 * (u 1 / (9 * ρ_s))]))]
        · by_cases hEqM : ‖u - cM‖ = (17 / 16) * ρ_s
          · have hExact := hΦe_neg 0 (u 0 / (9 * ρ_s)) 0 (u 1 / (9 * ρ_s)) (by norm_num) (by norm_num)
              (by have h0 := (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le (u - cM) 0).trans hEqM.le
                  have h0' : |u 0 + (9 / 2) * ρ_s| ≤ (17 / 16) * ρ_s := by simpa [cM, PiLp.sub_apply, sub_neg_eq_add] using h0
                  rw [show u 0 / (9 * ρ_s) + 1 / 2 = (u 0 + (9 / 2) * ρ_s) / (9 * ρ_s) by dsimp [ρ_s]; ring,
                    abs_div, abs_of_pos (by dsimp [ρ_s]; norm_num : (0 : ℝ) < 9 * ρ_s),
                    div_le_iff₀ (by dsimp [ρ_s]; norm_num : (0 : ℝ) < 9 * ρ_s)]; dsimp [ρ_s] at *; linarith)
              (by have h1 := (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le (u - cM) 1).trans hEqM.le
                  have h1' : |u 1| ≤ (17 / 16) * ρ_s := by simpa [cM, PiLp.sub_apply] using h1
                  rw [abs_div, abs_of_pos (by dsimp [ρ_s]; norm_num : (0 : ℝ) < 9 * ρ_s),
                    div_le_iff₀ (by dsimp [ρ_s]; norm_num : (0 : ℝ) < 9 * ρ_s)]; dsimp [ρ_s] at *; linarith)
            simp only [add_zero, zero_div] at hExact; rw [hExact]
            refine ⟨fun _ hlt => absurd hEqM hlt.ne', ?_, Or.inl ⟨by norm_num, by norm_num⟩, Or.inr (by norm_num)⟩
            have hsq := swMultiGlue05_snd_norm_sq (WithLp.toLp 2 ![(0 : ℝ), -(1 / 2), -(9 * (u 0 / (9 * ρ_s) + 1 / 2)), 9 * (u 1 / (9 * ρ_s))])
            change ‖euc4SndCLM _‖ ^ 2 = (-(9 * (u 0 / (9 * ρ_s) + 1 / 2))) ^ 2 + (9 * (u 1 / (9 * ρ_s))) ^ 2 at hsq
            rw [neg_sq, hsqM, hEqM] at hsq; dsimp [ρ_s] at hsq
            nlinarith [norm_nonneg (euc4SndCLM (WithLp.toLp 2 ![(0 : ℝ), -(1 / 2), -(9 * (u 0 / (9 * ρ_s) + 1 / 2)), 9 * (u 1 / (9 * ρ_s))]))]
          · have hgtP : (17 / 16) * ρ_s < ‖u - cP‖ := lt_of_le_of_ne hgeP (Ne.symm hEqP)
            have hgtM : (17 / 16) * ρ_s < ‖u - cM‖ := lt_of_le_of_ne hgeM (Ne.symm hEqM)
            have hK := hΦe_kept (u 0 / (9 * ρ_s)) (u 1 / (9 * ρ_s)) hv2_8
              (Or.inr (by rw [hsqP, lt_div_iff₀ (by dsimp [ρ_s]; positivity)]; nlinarith [norm_nonneg (u - cP)]))
              (Or.inr (by rw [hsqM, lt_div_iff₀ (by dsimp [ρ_s]; positivity)]; nlinarith [norm_nonneg (u - cM)]))
            exact ⟨fun _ _ => hK.1, hK.1.le, hK.2.1, hK.2.2⟩
      · push Not at h3
        have h1_eq : g₁.toEquiv (WithLp.toLp 2 ![(0 : ℝ), u 0, 9 / 8, u 1]) =
            WithLp.toLp 2 ![(0 : ℝ), (9 * ρ_s)⁻¹ * u 0, 9 / 8, u 1] :=
          hg₁_lin _ (by change (0 : ℝ) ∈ Set.Icc _ _; norm_num) h1 (by change (9 / 8 : ℝ) ∈ Set.Icc _ _; norm_num) (abs_le.mp (hu1_le64.trans (by norm_num)))
        have hs₂_le : |(9 * ρ_s)⁻¹ * u 0| ≤ 5 / 8 := by
          rw [abs_mul, abs_inv, abs_of_pos (by dsimp [ρ_s]; norm_num : (0 : ℝ) < 9 * ρ_s)]; dsimp [ρ_s] at *; linarith
        set z_st := g₃.toEquiv (WithLp.toLp 2 ![(0 : ℝ), (9 * ρ_s)⁻¹ * u 0, 9 / 8, u 1])
        have hk3 := hg₃_keep (WithLp.toLp 2 ![(0 : ℝ), (9 * ρ_s)⁻¹ * u 0, 9 / 8, u 1])
        obtain ⟨h3_gt, h3_lt⟩ := hg₃_out ((9 * ρ_s)⁻¹ * u 0) (u 1) hs₂_le h3 (hu1_le64.trans_lt (by norm_num))
        have hzst_eq : g₃.toEquiv (g₁.toEquiv (WithLp.toLp 2 ![(0 : ℝ), u 0, 9 / 8, u 1])) =
            WithLp.toLp 2 ![(0 : ℝ), (9 * ρ_s)⁻¹ * u 0, 9 / 8, z_st 3] := by
          rw [h1_eq]; ext k; fin_cases k
          · exact hk3.1
          · exact hk3.2.1
          · exact hk3.2.2
          · rfl
        have h3_gt' : 35 / 288 < |z_st 3| := h3_gt
        have hK := hΦe_kept ((9 * ρ_s)⁻¹ * u 0) (z_st 3) h3_lt.le
          (Or.inr (by
            have : (17 / 16 : ℝ) ^ 2 < (9 * z_st 3) ^ 2 := by
              rw [← sq_abs (9 * z_st 3), abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 9)]; nlinarith [abs_nonneg (z_st 3)]
            nlinarith [sq_nonneg (9 * ((9 * ρ_s)⁻¹ * u 0 - 1 / 2))]))
          (Or.inr (by
            have : (17 / 16 : ℝ) ^ 2 < (9 * z_st 3) ^ 2 := by
              rw [← sq_abs (9 * z_st 3), abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 9)]; nlinarith [abs_nonneg (z_st 3)]
            nlinarith [sq_nonneg (9 * ((9 * ρ_s)⁻¹ * u 0 + 1 / 2))]))
        have htot_eq : g_tot.toEquiv (WithLp.toLp 2 ![(0 : ℝ), u 0, 9 / 8, u 1]) =
            Φ_euc (WithLp.toLp 2 ![(0 : ℝ), (9 * ρ_s)⁻¹ * u 0, 9 / 8, z_st 3]) := congrArg Φ_euc hzst_eq
        rw [htot_eq]
        exact ⟨fun _ _ => hK.1, hK.1.le, hK.2.1, hK.2.2⟩
    · push Not at h1
      set z1 := g₁.toEquiv (WithLp.toLp 2 ![(0 : ℝ), u 0, 9 / 8, u 1])
      have h1_gt := hg₁_out (u 0) (u 1) h1 (hu0_le64.trans_lt (by norm_num)) (hu1_le64.trans (by norm_num))
      have hk1 := hg₁_keep (WithLp.toLp 2 ![(0 : ℝ), u 0, 9 / 8, u 1])
      set z_st := g₃.toEquiv z1
      have hk3 := hg₃_keep z1
      have hz1_gt : 5 / 8 < |z_st 1| := by rw [hk3.2.1]; exact h1_gt
      have hfix : Φ_euc z_st = z_st := (hΦe_fix z_st (Or.inr (Or.inl hz1_gt.le))).1
      have hzst3_lt : |z_st 3| < 1 / 8 := by
        by_contra hge; push Not at hge
        have hfix3 : g₃.toEquiv z_st = z_st := by
          change swMultiGlue05Swap13.toEquiv (g₃0.toEquiv (swMultiGlue05Swap13.toEquiv z_st)) = z_st
          rw [hg₃0_fix _ (fun hs => by have h1' : |z_st 3| < 1 / 8 := hs.2.1; linarith)]
          exact swMultiGlue05Swap13.toEquiv.left_inv _
        have hEq : z_st = z1 := g₃.toEquiv.injective hfix3
        have h3 : z_st 3 = u 1 := by rw [hEq, hk1.2.2]; rfl
        rw [h3] at hge; linarith
      have htot_eq : g_tot.toEquiv (WithLp.toLp 2 ![(0 : ℝ), u 0, 9 / 8, u 1]) = z_st := hfix
      rw [htot_eq]
      have hz2 : z_st 2 = 9 / 8 := by rw [hk3.2.2, hk1.2.1]; rfl
      have hsq := swMultiGlue05_snd_norm_sq z_st
      rw [hz2] at hsq
      have hgt17 : (17 / 16 : ℝ) < ‖euc4SndCLM z_st‖ := by
        nlinarith [norm_nonneg (euc4SndCLM z_st), sq_nonneg (z_st 3)]
      exact ⟨fun _ _ => hgt17, hgt17.le, Or.inr hzst3_lt.le, Or.inr (by linarith)⟩
  · -- Full-width 4D horizontal-sheet wall-clearance across ALL `|z 1| < 11/16`:
    intro z hzU hz0 hdv hz3
    by_cases hzB : z ∈ B_tot
    · refine ⟨g_tot.toEquiv z, hKU (hBK (hgtot_pres_B z hzB)), hΦ_on z (hBK hzB), ?_⟩
      let dv : ℝ := z 2 - 9 / 8
      have hz_eq : z = WithLp.toLp 2 ![z 0, z 1, 9 / 8 + dv, z 3] := by
        ext k; fin_cases k <;> simp [dv]
      have hdv_le : |dv| ≤ 1 / 8192 := hdv
      have hdv_b : 9 / 8 + dv ∈ Set.Icc (143 / 128 : ℝ) (145 / 128) :=
        ⟨by linarith [(abs_le.mp hdv_le).1], by linarith [(abs_le.mp hdv_le).2]⟩
      set z1 := g₁.toEquiv z
      have hk1 := hg₁_keep z
      set z_st := g₃.toEquiv z1
      have hk3 := hg₃_keep z1
      have hzst_3_lt : |z_st 3| < 1 / 8 := by
        by_contra hge; push Not at hge
        have hfix3 : g₃.toEquiv z_st = z_st := by
          change swMultiGlue05Swap13.toEquiv (g₃0.toEquiv (swMultiGlue05Swap13.toEquiv z_st)) = z_st
          rw [hg₃0_fix _ (fun hs => by have h1' : |z_st 3| < 1 / 8 := hs.2.1; linarith)]
          exact swMultiGlue05Swap13.toEquiv.left_inv _
        have hEq : z_st = z1 := g₃.toEquiv.injective hfix3
        have h3 : z_st 3 = z 3 := by rw [hEq, hk1.2.2]
        rw [h3] at hge; linarith
      have hzst_0 : z_st 0 = z 0 := hk3.1.trans hk1.1
      have hzst_2 : z_st 2 = 9 / 8 + dv := (hk3.2.2.trans hk1.2.1).trans (by dsimp [dv]; ring)
      change (3 / 8 ≤ |(Φ_euc z_st) 1| ∧ |(Φ_euc z_st) 1| ≤ 5 / 8) ∨
        (1 < ‖euc4SndCLM (Φ_euc z_st)‖ ∧ |(Φ_euc z_st) 3| ≤ 1 / 2)
      by_cases hmid : |z_st 1| ≤ 3 / 8
      · have hzst_mk : z_st = WithLp.toLp 2 ![z 0, z_st 1, 9 / 8 + dv, z_st 3] := by
          ext k; fin_cases k; exact hzst_0; rfl; exact hzst_2; rfl
        rw [hzst_mk, hΦe_mid (z 0) (z_st 1) dv (z_st 3) hz0 hmid hdv_le hzst_3_lt.le]
        right
        refine ⟨?_, by change |z_st 3| ≤ 1 / 2; linarith⟩
        have hsq := swMultiGlue05_snd_norm_sq (WithLp.toLp 2 ![z 0, z_st 1, -(9 / 8) + dv, z_st 3])
        change ‖euc4SndCLM _‖ ^ 2 = (-(9 / 8) + dv) ^ 2 + (z_st 3) ^ 2 at hsq
        have h2l : (143 / 128 : ℝ) ^ 2 ≤ (-(9 / 8) + dv) ^ 2 := by nlinarith [(abs_le.mp hdv_le).2]
        nlinarith [norm_nonneg (euc4SndCLM (WithLp.toLp 2 ![z 0, z_st 1, -(9 / 8) + dv, z_st 3])), sq_nonneg (z_st 3)]
      · by_cases hout : 5 / 8 ≤ |z_st 1|
        · rw [(hΦe_fix z_st (Or.inr (Or.inl hout))).1]
          right
          refine ⟨?_, by linarith⟩
          have hsq := swMultiGlue05_snd_norm_sq z_st; rw [hzst_2] at hsq
          have h2l : (143 / 128 : ℝ) ^ 2 ≤ (9 / 8 + dv) ^ 2 := by nlinarith [(abs_le.mp hdv_le).1]
          nlinarith [norm_nonneg (euc4SndCLM z_st), sq_nonneg (z_st 3)]
        · push Not at hmid hout
          left
          rcases lt_or_ge (0 : ℝ) (z_st 1) with hp | hn
          · rw [abs_of_pos hp] at hmid hout
            have h := abs_lt.mp (hΦe_flP z_st (abs_lt.mpr ⟨by linarith, by linarith⟩))
            rw [abs_of_pos (by linarith)]; exact ⟨by linarith, by linarith⟩
          · rw [abs_of_nonpos hn] at hmid hout
            have h := abs_lt.mp (hΦe_flN z_st (abs_lt.mpr ⟨by linarith, by linarith⟩))
            rw [abs_of_neg (by linarith)]; exact ⟨by linarith, by linarith⟩
    · have hnotImg : Φ_sub z ∉ Φ_sub '' B_tot := by
        rintro ⟨w, hwB, hEq⟩; exact hzB ((hΦ_inj (hBK.trans hKU hwB) hzU hEq) ▸ hwB)
      refine ⟨z, hzU, hΦ_out _ hnotImg, Or.inr ⟨?_, by linarith⟩⟩
      have hsq := swMultiGlue05_snd_norm_sq z
      have h2l : (143 / 128 : ℝ) ≤ z 2 := by linarith [(abs_le.mp hdv).1]
      nlinarith [norm_nonneg (euc4SndCLM z), sq_nonneg (z 3)]

/-- **Lifted Full-4D-Fiber `#235` Quarter-Circle Exterior Bends (`swMultiGlue05_lifted_quarterBends_of_unshearedPush`)**:
For ANY regular injective 4D torus-docking chart `Φ_sub : U_sub → M`, ANY orientation sign `σ_n : Bool`,
and ANY `0 < scale ≤ 1 / 8192`, builds BOTH lifted `Cdx25B2RegularAnnulus M` (`A_plus, A_minus`) matching
`swMultiGlue05_unified_torusDock_unshearedPush`'s exact unsheared full-4D-fiber meridian rims at `s = 1`,
landing on literal `#235` exterior normal-shell rims at `s = 3/2`, staying pairwise disjoint inside
`Φ_sub '' U_sub` with `3/8 ≤ |w 1| ≤ 5/8` and `1 < ‖euc4SndCLM w‖ < 17/16` on `1 < ‖fst z‖`! -/
theorem swMultiGlue05_lifted_quarterBends_of_unshearedPush
    (Φ_sub : Euc4 → M)
    (hΦ_cd : ContMDiffOn (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ Φ_sub
      {z : Euc4 | |z 0| < 3 / 16 ∧ |z 1| < 11 / 16 ∧ ‖euc4SndCLM z‖ < 2})
    (hΦ_bij : ∀ z ∈ {z : Euc4 | |z 0| < 3 / 16 ∧ |z 1| < 11 / 16 ∧ ‖euc4SndCLM z‖ < 2},
      Function.Bijective (fderiv ℝ (chartAt Euc4 (Φ_sub z) ∘ Φ_sub) z))
    (hΦ_inj : Set.InjOn Φ_sub {z : Euc4 | |z 0| < 3 / 16 ∧ |z 1| < 11 / 16 ∧ ‖euc4SndCLM z‖ < 2})
    (σ_n : Bool) {scale dv_fac : ℝ} (hscale0 : 0 < scale) (hscale_le : scale ≤ 1 / 8192)
    (hdvf0 : 0 < dv_fac) (hdvf_le : dv_fac ≤ 1) :
    let U_sub : Set Euc4 := {z : Euc4 | |z 0| < 3 / 16 ∧ |z 1| < 11 / 16 ∧ ‖euc4SndCLM z‖ < 2}
    let s_sig : ℝ := if σ_n then 1 else -1
    let δ_r : ℝ := dv_fac * (scale / 9)
    ∃ A_plus A_minus : Cdx25B2RegularAnnulus M,
      Disjoint (A_plus.F '' cdx25B_annulus) (A_minus.F '' cdx25B_annulus) ∧
      -- Exact full-4D-fiber inner rims at `s = 1` (`handleToEuc4 q.1`):
      (∀ q : attachingRegion,
        A_plus.F (handleToEuc4 q.1) = Φ_sub (WithLp.toLp 2 ![scale * q.1.2.1 0,
          1 / 2 + s_sig * δ_r * q.1.2.1 1, (17 / 16) * q.1.1.1 0, (17 / 16) * q.1.1.1 1])) ∧
      (∀ q : attachingRegion,
        A_minus.F (handleToEuc4 q.1) = Φ_sub (WithLp.toLp 2 ![scale * q.1.2.1 0,
          -(1 / 2) - s_sig * δ_r * q.1.2.1 1, -((17 / 16) * q.1.1.1 0), (17 / 16) * q.1.1.1 1])) ∧
      -- Exact `#235` exterior normal-shell rims at `s = 3/2`:
      (∀ q : attachingRegion,
        A_plus.F (euc2ProdToEuc4 ((3 / 2 : ℝ) • q.1.1.1, q.1.2.1)) = Φ_sub (euc2ProdToEuc4
          (WithLp.toLp 2 ![scale * q.1.2.1 0, 1 / 2 + 1 / 64],
           (67 / 64 + s_sig * δ_r * q.1.2.1 1) • q.1.1.1))) ∧
      (∀ q : attachingRegion,
        A_minus.F (euc2ProdToEuc4 ((3 / 2 : ℝ) • q.1.1.1, q.1.2.1)) = Φ_sub (euc2ProdToEuc4
          (WithLp.toLp 2 ![scale * q.1.2.1 0, -(1 / 2) - 1 / 64],
           (67 / 64 + s_sig * δ_r * q.1.2.1 1) • tgReflX2D false q.1.1.1))) ∧
      -- Containment, flank-strip wall clearance (`3/8 ≤ |w 1| ≤ 5/8`), `1 < ‖snd w‖`, and `< 17/16` separation!
      (∀ z ∈ cdx25B_annulus, ∃ w ∈ U_sub, A_plus.F z = Φ_sub w ∧
        3 / 8 < w 1 ∧ w 1 < 5 / 8 ∧ 1 < ‖euc4SndCLM w‖ ∧ (1 < ‖euc4FstCLM z‖ → ‖euc4SndCLM w‖ < 17 / 16)) ∧
      (∀ z ∈ cdx25B_annulus, ∃ w ∈ U_sub, A_minus.F z = Φ_sub w ∧
        -(5 / 8) < w 1 ∧ w 1 < -(3 / 8) ∧ 1 < ‖euc4SndCLM w‖ ∧ (1 < ‖euc4FstCLM z‖ → ‖euc4SndCLM w‖ < 17 / 16)) := by
  intro U_sub s_sig δ_r
  have hδr0 : 0 < δ_r := mul_pos hdvf0 (by positivity)
  have hδr_le : δ_r ≤ (1 / 64 : ℝ) / 4 := by
    dsimp only [δ_r]; nlinarith
  have hU_open : IsOpen U_sub :=
    (isOpen_lt (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 4)).continuous.abs continuous_const).inter
      ((isOpen_lt (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 4)).continuous.abs continuous_const).inter
        (isOpen_lt euc4SndCLM.continuous.norm continuous_const))
  have hs_sq : s_sig ^ 2 = 1 := by cases σ_n <;> norm_num [s_sig]
  obtain ⟨Ap_e, hAp_eq, hAp_in, hAp_out, hAp_bds⟩ := swBBPush_quarterBend_regularAnnulus
    (R_v := 67 / 64) (a := 1 / 64) (q₁ := scale) (δ_r := δ_r) (1 / 2) true
    (by norm_num) (by norm_num) (by norm_num) hscale0 hδr0 hδr_le
  obtain ⟨Am_e, hAm_eq, hAm_in, hAm_out, hAm_bds⟩ := swBBPush_quarterBend_regularAnnulus
    (R_v := 67 / 64) (a := 1 / 64) (q₁ := scale) (δ_r := δ_r) (-(1 / 2)) false
    (by norm_num) (by norm_num) (by norm_num) hscale0 hδr0 hδr_le
  let mkR (bU : Bool) : Euc4 ≃L[ℝ] Euc4 :=
    let su : ℝ := if bU then 1 else -1
    have hsu_sq : su ^ 2 = 1 := by cases bU <;> norm_num [su]
    { toFun := fun z => WithLp.toLp 2 ![su * z 0, z 1, z 2, s_sig * z 3]
      invFun := fun z => WithLp.toLp 2 ![su * z 0, z 1, z 2, s_sig * z 3]
      map_add' := fun x y => by ext k; fin_cases k <;> simp <;> ring
      map_smul' := fun r x => by ext k; fin_cases k <;> simp <;> ring
      left_inv := fun z => by
        ext k; fin_cases k
        · change su * (su * z 0) = z 0; linear_combination z 0 * hsu_sq
        · rfl
        · rfl
        · change s_sig * (s_sig * z 3) = z 3; linear_combination z 3 * hs_sq
      right_inv := fun z => by
        ext k; fin_cases k
        · change su * (su * z 0) = z 0; linear_combination z 0 * hsu_sq
        · rfl
        · rfl
        · change s_sig * (s_sig * z 3) = z 3; linear_combination z 3 * hs_sq }
  have hmkR_norms (bU : Bool) (z : Euc4) :
      ‖euc4FstCLM (mkR bU z)‖ = ‖euc4FstCLM z‖ ∧ ‖euc4SndCLM (mkR bU z)‖ = ‖euc4SndCLM z‖ := by
    let su : ℝ := if bU then 1 else -1
    have hsu_sq : su ^ 2 = 1 := by cases bU <;> norm_num [su]
    constructor
    · have hsq : ‖euc4FstCLM (mkR bU z)‖ ^ 2 = ‖euc4FstCLM z‖ ^ 2 := by
        rw [swMultiGlue05_fst_norm_sq, swMultiGlue05_fst_norm_sq]
        change (su * z 0) ^ 2 + (z 1) ^ 2 = (z 0) ^ 2 + (z 1) ^ 2; linear_combination (z 0) ^ 2 * hsu_sq
      nlinarith [norm_nonneg (euc4FstCLM (mkR bU z)), norm_nonneg (euc4FstCLM z)]
    · have hsq : ‖euc4SndCLM (mkR bU z)‖ ^ 2 = ‖euc4SndCLM z‖ ^ 2 := by
        rw [swMultiGlue05_snd_norm_sq, swMultiGlue05_snd_norm_sq]
        change (z 2) ^ 2 + (s_sig * z 3) ^ 2 = (z 2) ^ 2 + (z 3) ^ 2; linear_combination (z 3) ^ 2 * hs_sq
      nlinarith [norm_nonneg (euc4SndCLM (mkR bU z)), norm_nonneg (euc4SndCLM z)]
  have hmkR_ann (bU : Bool) : MapsTo (mkR bU) cdx25B_annulus cdx25B_annulus := fun z hz =>
    ⟨by change 1 ≤ ‖euc4FstCLM (mkR bU z)‖; rw [(hmkR_norms bU z).1]; exact hz.1,
     by change ‖euc4FstCLM (mkR bU z)‖ ≤ 3 / 2; rw [(hmkR_norms bU z).1]; exact hz.2.1,
     by change ‖euc4SndCLM (mkR bU z)‖ ≤ 1; rw [(hmkR_norms bU z).2]; exact hz.2.2⟩
  have hLift : ∀ (A_e : Cdx25B2RegularAnnulus Euc4) (s₂₀ : ℝ) (sgn_qb bU : Bool),
      A_e.F = swBBPushQuarterBendMap (67 / 64) (1 / 64) scale δ_r s₂₀ sgn_qb →
      |s₂₀| = 1 / 2 →
      (∀ z ∈ cdx25B_annulus, |A_e.F z 0| ≤ scale ∧ |A_e.F z 1 - s₂₀| ≤ (5 / 4 : ℝ) * (1 / 64) ∧
        67 / 64 - (1 / 64) / 4 ≤ ‖euc4SndCLM (A_e.F z)‖ ∧ ‖euc4SndCLM (A_e.F z)‖ ≤ 67 / 64 + 1 / 64) →
      ∃ A_M : Cdx25B2RegularAnnulus M,
        (∀ z : Euc4, A_M.F z = Φ_sub (A_e.F (mkR bU z))) ∧
        (∀ z ∈ cdx25B_annulus, ∃ w ∈ U_sub, A_M.F z = Φ_sub w ∧
          |w 1 - s₂₀| ≤ 5 / 256 ∧ 1 < ‖euc4SndCLM w‖ ∧ (1 < ‖euc4FstCLM z‖ → ‖euc4SndCLM w‖ < 17 / 16)) := by
    intro A_e s₂₀ sgn_qb bU hEqF hs₂₀ hBds
    have hInU (z : Euc4) (hz : z ∈ cdx25B_annulus) : A_e.F (mkR bU z) ∈ U_sub := by
      obtain ⟨h0, h1, _, hhi⟩ := hBds (mkR bU z) (hmkR_ann bU hz)
      have hs1 : |A_e.F (mkR bU z) 1| < 11 / 16 := by
        have htri := abs_add_le (A_e.F (mkR bU z) 1 - s₂₀) s₂₀
        rw [sub_add_cancel, hs₂₀] at htri; linarith
      exact ⟨by linarith, hs1, by linarith⟩
    let g_b : Euc4 → Euc4 := A_e.F ∘ mkR bU
    let U_g : Set Euc4 := (mkR bU) ⁻¹' A_e.U
    have hUg_open : IsOpen U_g := A_e.hU.preimage (mkR bU).continuous
    have hg_cd : ContDiffOn ℝ ∞ g_b U_g :=
      (contMDiffOn_iff_contDiffOn.mp A_e.hcd).comp (mkR bU).contDiff.contDiffOn (fun _ hz => hz)
    have hg_bij (z : Euc4) (hz : z ∈ U_g) : Function.Bijective (fderiv ℝ g_b z) := by
      have hAd : DifferentiableAt ℝ A_e.F (mkR bU z) :=
        ((contMDiffOn_iff_contDiffOn.mp A_e.hcd).differentiableOn (by simp)).differentiableAt (A_e.hU.mem_nhds hz)
      change Function.Bijective (fderiv ℝ (A_e.F ∘ mkR bU) z)
      rw [fderiv_comp z hAd (mkR bU).differentiableAt]
      have h1 : Function.Bijective (fderiv ℝ A_e.F (mkR bU z)) := by
        simpa [chartAt_self_eq] using A_e.hbij (mkR bU z) hz
      have h2 : Function.Bijective (fderiv ℝ (mkR bU) z) := by
        rw [(mkR bU).hasFDerivAt.fderiv]; exact (mkR bU).bijective
      exact h1.comp h2
    obtain ⟨hW_open, hComp_cd, hComp_bij⟩ := cdx25B2_precomp_regular hUg_open hU_open hΦ_cd hΦ_bij hg_cd hg_bij
    refine ⟨⟨U_g ∩ g_b ⁻¹' U_sub, Φ_sub ∘ g_b, hW_open, fun z hz => ⟨A_e.hSub (hmkR_ann bU hz), hInU z hz⟩,
      hComp_cd, hComp_bij, fun z₁ hz₁ z₂ hz₂ hEq =>
        (mkR bU).injective (A_e.hinj (hmkR_ann bU hz₁) (hmkR_ann bU hz₂) (hΦ_inj (hInU z₁ hz₁) (hInU z₂ hz₂) hEq))⟩,
      fun _ => rfl, fun z hz => ?_⟩
    obtain ⟨_, h1, hlo, _⟩ := hBds (mkR bU z) (hmkR_ann bU hz)
    refine ⟨A_e.F (mkR bU z), hInU z hz, rfl, by linarith, by linarith, fun hgt => ?_⟩
    rw [hEqF]; unfold swBBPushQuarterBendMap
    have hρ_gt : 1 < ‖euc4FstCLM (mkR bU z)‖ := by rw [(hmkR_norms bU z).1]; exact hgt
    have hρ_le : ‖euc4FstCLM (mkR bU z)‖ ≤ 3 / 2 := by rw [(hmkR_norms bU z).1]; exact hz.2.1
    have hsin_pos : 0 < Real.sin (Real.pi * (‖euc4FstCLM (mkR bU z)‖ - 1)) :=
      Real.sin_pos_of_pos_of_lt_pi (mul_pos Real.pi_pos (by linarith)) (by nlinarith [Real.pi_pos])
    have hn1 : |(euc4SndCLM (mkR bU z)) 1| ≤ 1 :=
      (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le (euc4SndCLM (mkR bU z)) 1).trans (by rw [(hmkR_norms bU z).2]; exact hz.2.2)
    have hrb_pos : 0 < (1 / 64 : ℝ) - δ_r * (euc4SndCLM (mkR bU z)) 1 := by
      nlinarith [(abs_le.mp hn1).1, (abs_le.mp hn1).2]
    have hrad_nn : 0 ≤ (67 / 64 + 1 / 64 : ℝ) -
        ((1 / 64) - δ_r * (euc4SndCLM (mkR bU z)) 1) * Real.sin (Real.pi * (‖euc4FstCLM (mkR bU z)‖ - 1)) := by
      nlinarith [Real.sin_le_one (Real.pi * (‖euc4FstCLM (mkR bU z)‖ - 1)), (abs_le.mp hn1).1, (abs_le.mp hn1).2]
    have hunit : ‖‖euc4FstCLM (mkR bU z)‖⁻¹ • euc4FstCLM (mkR bU z)‖ = 1 := by
      rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (by linarith)]
    have hsnd_eq : euc4SndCLM (euc2ProdToEuc4
        (WithLp.toLp 2 ![scale * (euc4SndCLM (mkR bU z)) 0,
          s₂₀ + (if sgn_qb then (1 : ℝ) else -1) * ((1 / 64) - ((1 / 64) - δ_r * (euc4SndCLM (mkR bU z)) 1) *
            Real.cos (Real.pi * (‖euc4FstCLM (mkR bU z)‖ - 1)))],
         ((67 / 64 + 1 / 64) - ((1 / 64) - δ_r * (euc4SndCLM (mkR bU z)) 1) *
           Real.sin (Real.pi * (‖euc4FstCLM (mkR bU z)‖ - 1))) •
           (‖euc4FstCLM (mkR bU z)‖⁻¹ • euc4FstCLM (mkR bU z)))) =
        ((67 / 64 + 1 / 64) - ((1 / 64) - δ_r * (euc4SndCLM (mkR bU z)) 1) *
           Real.sin (Real.pi * (‖euc4FstCLM (mkR bU z)‖ - 1))) •
           (‖euc4FstCLM (mkR bU z)‖⁻¹ • euc4FstCLM (mkR bU z)) := by
      change (euc4ToEuc2Prod (euc2ProdToEuc4 _)).2 = _; rw [euc4ToEuc2Prod_euc2ProdToEuc4]
    rw [hsnd_eq, norm_smul, Real.norm_of_nonneg hrad_nn, hunit, mul_one]; nlinarith
  obtain ⟨A_plus, hAp_F, hAp_props⟩ := hLift Ap_e (1 / 2) true true hAp_eq (by norm_num) hAp_bds
  obtain ⟨A_minus, hAm_F, hAm_props⟩ := hLift Am_e (-(1 / 2)) false false hAm_eq (by norm_num) hAm_bds
  have hqR (bU : Bool) (q : attachingRegion) :
      let su : ℝ := if bU then 1 else -1
      have hsu_sq : su ^ 2 = 1 := by cases bU <;> norm_num [su]
      ∃ q' : attachingRegion,
        q'.1.1.1 = WithLp.toLp 2 ![su * q.1.1.1 0, q.1.1.1 1] ∧
        q'.1.2.1 = WithLp.toLp 2 ![q.1.2.1 0, s_sig * q.1.2.1 1] ∧
        mkR bU (handleToEuc4 q.1) = handleToEuc4 q'.1 ∧
        mkR bU (euc2ProdToEuc4 ((3 / 2 : ℝ) • q.1.1.1, q.1.2.1)) =
          euc2ProdToEuc4 ((3 / 2 : ℝ) • q'.1.1.1, q'.1.2.1) := by
    intro su hsu_sq
    have hu_n : ‖(WithLp.toLp 2 ![su * q.1.1.1 0, q.1.1.1 1] : Euc 2)‖ = 1 := by
      have hsq : ‖(WithLp.toLp 2 ![su * q.1.1.1 0, q.1.1.1 1] : Euc 2)‖ ^ 2 = ‖q.1.1.1‖ ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, Fin.sum_univ_two]
        simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Real.norm_eq_abs, sq_abs]
        linear_combination (q.1.1.1 0) ^ 2 * hsu_sq
      rw [mem_sphere_zero_iff_norm.mp q.2] at hsq
      nlinarith [norm_nonneg (WithLp.toLp 2 ![su * q.1.1.1 0, q.1.1.1 1] : Euc 2)]
    have hv_le : ‖(WithLp.toLp 2 ![q.1.2.1 0, s_sig * q.1.2.1 1] : Euc 2)‖ ≤ 1 := by
      have hsq : ‖(WithLp.toLp 2 ![q.1.2.1 0, s_sig * q.1.2.1 1] : Euc 2)‖ ^ 2 = ‖q.1.2.1‖ ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, Fin.sum_univ_two]
        simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Real.norm_eq_abs, sq_abs]
        linear_combination (q.1.2.1 1) ^ 2 * hs_sq
      have hv1 : ‖q.1.2.1‖ ≤ 1 := mem_closedBall_zero_iff.mp q.1.2.2
      nlinarith [norm_nonneg (WithLp.toLp 2 ![q.1.2.1 0, s_sig * q.1.2.1 1] : Euc 2), norm_nonneg q.1.2.1]
    refine ⟨⟨(⟨_, mem_closedBall_zero_iff.mpr hu_n.le⟩, ⟨_, mem_closedBall_zero_iff.mpr hv_le⟩),
      mem_sphere_zero_iff_norm.mpr hu_n⟩, rfl, rfl,
      by ext k; fin_cases k <;> rfl,
      by ext k; fin_cases k
         · change su * ((3 / 2) * q.1.1.1 0) = (3 / 2) * (su * q.1.1.1 0); ring
         · rfl
         · rfl
         · rfl⟩
  refine ⟨A_plus, A_minus, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [Set.disjoint_left]; rintro _ ⟨z₁, hz₁, rfl⟩ ⟨z₂, hz₂, hEq⟩
    obtain ⟨w₁, hw₁U, hw₁E, hw₁1, _, _⟩ := hAp_props z₁ hz₁
    obtain ⟨w₂, hw₂U, hw₂E, hw₂1, _, _⟩ := hAm_props z₂ hz₂
    have hW := hΦ_inj hw₁U hw₂U (hw₁E.symm.trans (hEq.symm.trans hw₂E))
    have h1 := congrArg (fun x : Euc4 => x 1) hW
    linarith [(abs_le.mp hw₁1).1, (abs_le.mp hw₂1).2]
  · intro q
    obtain ⟨q', hq'u, hq'v, hRq, _⟩ := hqR true q
    rw [hAp_F, hRq, hAp_in q']; congr 1
    ext k; fin_cases k
    · change scale * q'.1.2.1 0 = scale * q.1.2.1 0; rw [hq'v]; rfl
    · change 1 / 2 + (1 : ℝ) * δ_r * q'.1.2.1 1 = 1 / 2 + s_sig * δ_r * q.1.2.1 1
      rw [hq'v]; change 1 / 2 + (1 : ℝ) * δ_r * (s_sig * q.1.2.1 1) = _; ring
    · change (67 / 64 + 1 / 64 : ℝ) * q'.1.1.1 0 = (17 / 16 : ℝ) * q.1.1.1 0
      rw [hq'u]; change (67 / 64 + 1 / 64 : ℝ) * ((1 : ℝ) * q.1.1.1 0) = _; ring
    · change (67 / 64 + 1 / 64 : ℝ) * q'.1.1.1 1 = (17 / 16 : ℝ) * q.1.1.1 1
      rw [hq'u]; change (67 / 64 + 1 / 64 : ℝ) * q.1.1.1 1 = _; ring
  · intro q
    obtain ⟨q', hq'u, hq'v, hRq, _⟩ := hqR false q
    rw [hAm_F, hRq, hAm_in q']; congr 1
    ext k; fin_cases k
    · change scale * q'.1.2.1 0 = scale * q.1.2.1 0; rw [hq'v]; rfl
    · change -(1 / 2) + (-1 : ℝ) * δ_r * q'.1.2.1 1 = -(1 / 2) - s_sig * δ_r * q.1.2.1 1
      rw [hq'v]; change -(1 / 2) + (-1 : ℝ) * δ_r * (s_sig * q.1.2.1 1) = _; ring
    · change (67 / 64 + 1 / 64 : ℝ) * q'.1.1.1 0 = -((17 / 16 : ℝ) * q.1.1.1 0)
      rw [hq'u]; change (67 / 64 + 1 / 64 : ℝ) * ((-1 : ℝ) * q.1.1.1 0) = _; ring
    · change (67 / 64 + 1 / 64 : ℝ) * q'.1.1.1 1 = (17 / 16 : ℝ) * q.1.1.1 1
      rw [hq'u]; change (67 / 64 + 1 / 64 : ℝ) * q.1.1.1 1 = _; ring
  · intro q
    obtain ⟨q', hq'u, hq'v, _, hRq⟩ := hqR true q
    rw [hAp_F, hRq, hAp_out q']; congr 1
    ext k; fin_cases k
    · change scale * q'.1.2.1 0 = scale * q.1.2.1 0; rw [hq'v]; rfl
    · change 1 / 2 + (1 : ℝ) * (1 / 64) = 1 / 2 + 1 / 64; ring
    · change (67 / 64 + δ_r * q'.1.2.1 1) * q'.1.1.1 0 = (67 / 64 + s_sig * δ_r * q.1.2.1 1) * q.1.1.1 0
      rw [hq'u, hq'v]; change (67 / 64 + δ_r * (s_sig * q.1.2.1 1)) * ((1 : ℝ) * q.1.1.1 0) = _; ring
    · change (67 / 64 + δ_r * q'.1.2.1 1) * q'.1.1.1 1 = (67 / 64 + s_sig * δ_r * q.1.2.1 1) * q.1.1.1 1
      rw [hq'u, hq'v]; change (67 / 64 + δ_r * (s_sig * q.1.2.1 1)) * q.1.1.1 1 = _; ring
  · intro q
    obtain ⟨q', hq'u, hq'v, _, hRq⟩ := hqR false q
    rw [hAm_F, hRq, hAm_out q']; congr 1
    ext k; fin_cases k
    · change scale * q'.1.2.1 0 = scale * q.1.2.1 0; rw [hq'v]; rfl
    · change -(1 / 2) + (-1 : ℝ) * (1 / 64) = -(1 / 2) - 1 / 64; ring
    · change (67 / 64 + δ_r * q'.1.2.1 1) * q'.1.1.1 0 =
        (67 / 64 + s_sig * δ_r * q.1.2.1 1) * (tgReflX2D false q.1.1.1) 0
      rw [hq'u, hq'v]
      change (67 / 64 + δ_r * (s_sig * q.1.2.1 1)) * ((-1 : ℝ) * q.1.1.1 0) =
        (67 / 64 + s_sig * δ_r * q.1.2.1 1) * (-(q.1.1.1 0)); ring
    · change (67 / 64 + δ_r * q'.1.2.1 1) * q'.1.1.1 1 =
        (67 / 64 + s_sig * δ_r * q.1.2.1 1) * (tgReflX2D false q.1.1.1) 1
      rw [hq'u, hq'v]
      change (67 / 64 + δ_r * (s_sig * q.1.2.1 1)) * q.1.1.1 1 =
        (67 / 64 + s_sig * δ_r * q.1.2.1 1) * q.1.1.1 1; ring
  · intro z hz
    obtain ⟨w, hwU, hwE, hw1, hlo, hhi⟩ := hAp_props z hz
    exact ⟨w, hwU, hwE, by linarith [(abs_le.mp hw1).1], by linarith [(abs_le.mp hw1).2], hlo, hhi⟩
  · intro z hz
    obtain ⟨w, hwU, hwE, hw1, hlo, hhi⟩ := hAm_props z hz
    exact ⟨w, hwU, hwE, by linarith [(abs_le.mp hw1).1], by linarith [(abs_le.mp hw1).2], hlo, hhi⟩

end UnifiedTorusDockPushAndBends

#print axioms swMultiGlue05_unified_torusDock_unshearedPush
#print axioms swMultiGlue05_lifted_quarterBends_of_unshearedPush

end Poincare4DModern.Core
