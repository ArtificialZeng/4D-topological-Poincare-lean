/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_SwFinal_GroupA0B4A_Slow1DDiffeo4D

set_option maxSynthPendingDepth 3

noncomputable section


/-!
# Endgame Group A0B4: Cartesian `z₂`-Drop & Odd Slow-`z₃` Torus-Dock Push (`SwFinal_GroupA0B4`)
(`BKKPR15_16Stage4_SwarmP1AF3_SwFinal_GroupA0B4_CartesianDropAndSlow4D`)

Proves `swFinalGroupA0B4_cartesian_slowDrop_torPush` (`#570` / `#575`) atop `SwFinal_GroupA0B4A`
and `SwFinal_GroupA0B`. All declarations depend strictly on `[propext, Classical.choice, Quot.sound]`.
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

section CartesianDropAndSlow

variable {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]

/-- **Cartesian Slow-`z₃` + `z₂`-Drop + Neck-Safe Torus-Dock Push (`swFinalGroupA0B4_cartesian_slowDrop_torPush`)**. -/
theorem swFinalGroupA0B4_cartesian_slowDrop_torPush
    (Φ_sub : Euc4 → M) {c₁ : ℝ} (hc1 : |c₁| ≤ 3 / 8)
    (hΦ_cd : ContMDiffOn (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ Φ_sub swFinalGroupA4Usub)
    (hΦ_bij : ∀ z ∈ swFinalGroupA4Usub,
      Function.Bijective (fderiv ℝ (chartAt Euc4 (Φ_sub z) ∘ Φ_sub) z))
    (hΦ_inj : Set.InjOn Φ_sub swFinalGroupA4Usub)
    {u₁_star R_s ε_y : ℝ}
    (hu_lo : 1 / 256 < u₁_star) (hu_hi : u₁_star < 3 / 256)
    (hRs0 : 0 < R_s) (hRs_hi : R_s < 1 / 256)
    (hε0 : 0 < ε_y) (hε1 : ε_y ≤ 1)
    (hlo_in : 1 / 256 < u₁_star - ε_y * R_s) (hhi_in : u₁_star + ε_y * R_s < 3 / 256) :
    let B_push : Set Euc4 := {z : Euc4 | |z 0| < 1 / 8 ∧ |z 1| < 21 / 32 ∧ |z 2| < 43 / 32 ∧ |z 3| < 21 / 16}
    let ρ_s : ℝ := 1 / 4096
    let cP : Euc 2 := WithLp.toLp 2 ![(9 / 2) * ρ_s, 0]
    let cM : Euc 2 := WithLp.toLp 2 ![-(9 / 2) * ρ_s, 0]
    ∃ (h_y : ℝ → ℝ) (Φ_push : SmoothDiffeo4D M),
      ContDiff ℝ ∞ h_y ∧
      (∀ y : ℝ, h_y (-y) = -h_y y) ∧
      (∀ y : ℝ, (|y| ≤ 1 / 256 ∨ 3 / 256 ≤ |y|) → h_y y = y) ∧
      (∀ y ∈ Icc (1 / 128 - R_s) (1 / 128 + R_s), h_y y = u₁_star + ε_y * (y - 1 / 128)) ∧
      (∀ y ∈ Ioo (1 / 256) (3 / 256), h_y y ∈ Ioo (1 / 256) (3 / 256)) ∧
      B_push ⊆ swFinalGroupA4Usub ∧
      (∀ x : M, x ∉ Φ_sub '' B_push → Φ_push x = x) ∧
      MapsTo Φ_push (Φ_sub '' B_push) (Φ_sub '' B_push) ∧
      (∀ (s₁ z₂ : ℝ) (u : Euc 2), 19 / 16 ≤ z₂ → 1 / 64 ≤ ‖u‖ →
        WithLp.toLp 2 ![s₁, c₁ + u 0, z₂, u 1] ∈ swFinalGroupA4Usub →
        Φ_push (Φ_sub (WithLp.toLp 2 ![s₁, c₁ + u 0, z₂, u 1])) =
          Φ_sub (WithLp.toLp 2 ![s₁, c₁ + u 0, z₂, u 1])) ∧
      (∀ (u : Euc 2) (s₁ dv : ℝ), ‖u - cP‖ ≤ (1 + 1 / 512) * (17 / 16) * ρ_s →
        |s₁| ≤ 1 / 16 → |dv| ≤ 1 / 8192 →
        Φ_push (Φ_sub (WithLp.toLp 2 ![s₁, c₁ + u 0, 5 / 4 + dv, u 1])) =
          Φ_sub (WithLp.toLp 2 ![s₁, 1 / 2 - dv / 9, (u 0 - (9 / 2) * ρ_s) / ρ_s, u 1 / ρ_s])) ∧
      (∀ (u : Euc 2) (s₁ dv : ℝ), ‖u - cM‖ ≤ (1 + 1 / 512) * (17 / 16) * ρ_s →
        |s₁| ≤ 1 / 16 → |dv| ≤ 1 / 8192 →
        Φ_push (Φ_sub (WithLp.toLp 2 ![s₁, c₁ + u 0, 5 / 4 + dv, u 1])) =
          Φ_sub (WithLp.toLp 2 ![s₁, -(1 / 2) + dv / 9, -((u 0 + (9 / 2) * ρ_s) / ρ_s), u 1 / ρ_s])) ∧
      (∀ (s₁ : ℝ) (u : Euc 2), |s₁| ≤ 1 / 16 → ‖u‖ ≤ 1 / 64 →
        (17 / 16) * ρ_s ≤ ‖u - cP‖ → (17 / 16) * ρ_s ≤ ‖u - cM‖ →
        ∃ w ∈ swFinalGroupA4Usub, Φ_push (Φ_sub (WithLp.toLp 2 ![s₁, c₁ + u 0, 5 / 4, u 1])) = Φ_sub w ∧
          w 0 = s₁ ∧
          ((17 / 16) * ρ_s < ‖u - cP‖ → (17 / 16) * ρ_s < ‖u - cM‖ → (17 / 16 : ℝ) < ‖euc4SndCLM w‖) ∧
          (17 / 16 : ℝ) ≤ ‖euc4SndCLM w‖ ∧
          ¬(w 1 = c₁ ∧ w 3 = 0 ∧ 1 ≤ w 2) ∧
          ((3 / 8 ≤ |w 1| ∨ w 2 ≤ 0 ∨ |w 3| ≤ 1 / 2 ∨ |w 2| < |w 3|) ∨
            (|u 0| < 9 * ρ_s * (3 / 8) ∧ |u 1| ∈ Ioo (1 / 256) (3 / 256) ∧
              swA0B4Z2Drop (h_y (u 1)) ∈ Ioo (147 / 128) (148 / 128) ∧
              w = WithLp.toLp 2 ![s₁, u 0 / (9 * ρ_s), swA0B4Z2Drop (h_y (u 1)),
                h_y (u 1) / swA0B4DFade (swA0B4Z2Drop (h_y (u 1)))] ∧
              1 / 2 < |w 3| ∧ |w 3| ≤ w 2))) ∧
      (∀ (s₁ : ℝ) (u : Euc 2), |s₁| ≤ 1 / 16 → |u 0| ≤ 9 * ρ_s * (5 / 8) →
        |u 1| ∈ Ioo (1 / 256) (3 / 256) →
        swA0B4Z2Drop (h_y (u 1)) ∈ Icc (147 / 128) (149 / 128) →
        |h_y (u 1)| ≤ (5 / 4) * swA0B4DFade (swA0B4Z2Drop (h_y (u 1))) →
        Φ_push (Φ_sub (WithLp.toLp 2 ![s₁, c₁ + u 0, 5 / 4, u 1])) =
          Φ_sub (WithLp.toLp 2 ![s₁, u 0 / (9 * ρ_s), swA0B4Z2Drop (h_y (u 1)),
            h_y (u 1) / swA0B4DFade (swA0B4Z2Drop (h_y (u 1)))])) := by
  intro B_push ρ_s cP cM
  obtain ⟨h_y, ε_0, hε0_p, hε0_1, hhy_cd, hhy_der, hhy_odd, hhy_id, hhy_mid, hhy_Ioo⟩ :=
    swFinalGroupA0B4_1d_slowDiffeo hu_lo hu_hi hRs0 hRs_hi hε0 hε1 hlo_in hhi_in
  have hhy_Ioo_abs (t : ℝ) (ht : |t| ∈ Ioo (1 / 256) (3 / 256)) : |h_y t| ∈ Ioo (1 / 256) (3 / 256) := by
    rcases le_total 0 t with h0 | h0
    · rw [abs_of_nonneg h0] at ht
      have h := hhy_Ioo t ht; rw [abs_of_pos (by linarith [h.1])]; exact h
    · rw [abs_of_nonpos h0] at ht
      have h := hhy_Ioo (-t) ht; rw [hhy_odd t] at h
      rw [abs_of_neg (by linarith [h.1])]; exact ⟨by linarith [h.1], by linarith [h.2]⟩
  have hhy_bd16 (t : ℝ) (ht : |t| ≤ 1 / 64) : |h_y t| ≤ 1 / 64 := by
    by_cases h : |t| ∈ Ioo (1 / 256) (3 / 256)
    · linarith [(hhy_Ioo_abs t h).2]
    · rw [hhy_id t (by simp only [mem_Ioo, not_and_or, not_lt] at h; exact h)]; exact ht
  have hpC (k : Fin 4) : Continuous (fun z : Euc4 => |z k|) := (EuclideanSpace.proj (𝕜 := ℝ) k).continuous.abs
  have hU_open : IsOpen swFinalGroupA4Usub :=
    (isOpen_lt (hpC 0) continuous_const).inter ((isOpen_lt (hpC 1) continuous_const).inter
      (isOpen_lt euc4SndCLM.continuous.norm continuous_const))
  let K_push : Set Euc4 := {z : Euc4 | |z 0| ≤ 1 / 8 ∧ |z 1| ≤ 21 / 32 ∧ |z 2| ≤ 43 / 32 ∧ |z 3| ≤ 21 / 16}
  have hBK : B_push ⊆ K_push := fun _ h => ⟨h.1.le, h.2.1.le, h.2.2.1.le, h.2.2.2.le⟩
  have hKU : K_push ⊆ swFinalGroupA4Usub := fun z hz => by
    refine ⟨hz.1.trans_lt (by norm_num), hz.2.1.trans_lt (by norm_num), ?_⟩
    have hsq := swMultiGlue05_snd_norm_sq z
    have h2 : (z 2) ^ 2 ≤ (43 / 32 : ℝ) ^ 2 := by rw [← sq_abs]; nlinarith [abs_nonneg (z 2), hz.2.2.1]
    have h3 : (z 3) ^ 2 ≤ (21 / 16 : ℝ) ^ 2 := by rw [← sq_abs]; nlinarith [abs_nonneg (z 3), hz.2.2.2]
    nlinarith [norm_nonneg (euc4SndCLM z)]
  obtain ⟨Φ_tor, _, hTor_out, hTor_maps, hTor_P, hTor_M, hTor_flat, hTor_neck, hTor_fade⟩ :=
    swFinalGroupA0B_neckSafe_centered_torusDock_push Φ_sub hc1 hΦ_cd hΦ_bij hΦ_inj
  have hBtot_sub : {z : Euc4 | |z 0| < 1 / 8 ∧ |z 1| < 21 / 32 ∧ |z 2| < 75 / 64 ∧ |z 3| < 21 / 16} ⊆ B_push :=
    fun _ h => ⟨h.1, h.2.1, by linarith [h.2.2.1], h.2.2.2⟩
  let χ_s : Euc4 → ℝ := fun z =>
    swV3BGlue04Bump1D (-(1 / 16)) (1 / 16) (1 / 16) (z 0) *
      swV3BGlue04Bump1D (c₁ - 9 * ρ_s * (5 / 8)) (c₁ + 9 * ρ_s * (5 / 8)) (1 / 256) (z 1) *
      swV3BGlue04Bump1D (9 / 8) (21 / 16) (1 / 32) (z 2)
  have hproj (k : Fin 4) : ContDiff ℝ ∞ (fun z : Euc4 => z k) := (EuclideanSpace.proj (𝕜 := ℝ) k).contDiff
  have hχs_cd : ContDiff ℝ ∞ χ_s :=
    (((swV3BGlue04Bump1D_contDiff _ _ _).comp (hproj 0)).mul
      ((swV3BGlue04Bump1D_contDiff _ _ _).comp (hproj 1))).mul
      ((swV3BGlue04Bump1D_contDiff _ _ _).comp (hproj 2))
  have hχs_bd (z : Euc4) : 0 ≤ χ_s z ∧ χ_s z ≤ 1 := by
    have h0 := swV3BGlue04Bump1D_bounds (-(1 / 16)) (1 / 16) (1 / 16) (z 0)
    have h1 := swV3BGlue04Bump1D_bounds (c₁ - 9 * ρ_s * (5 / 8)) (c₁ + 9 * ρ_s * (5 / 8)) (1 / 256) (z 1)
    have h2 := swV3BGlue04Bump1D_bounds (9 / 8) (21 / 16) (1 / 32) (z 2)
    exact ⟨mul_nonneg (mul_nonneg h0.1 h1.1) h2.1,
      (mul_le_mul (mul_le_mul h0.2 h1.2 h1.1 zero_le_one) h2.2 h2.1 (by norm_num)).trans_eq (by norm_num)⟩
  let F_slow : Euc4 → Euc4 := fun z => WithLp.toLp 2 ![z 0, z 1, z 2, z 3 + χ_s z * (h_y (z 3) - z 3)]
  have hFs_cd : ContDiff ℝ ∞ F_slow :=
    (EuclideanSpace.equiv (Fin 4) ℝ).symm.toContinuousLinearEquiv.contDiff.comp (contDiff_pi.mpr fun i => by
      fin_cases i
      · exact hproj 0
      · exact hproj 1
      · exact hproj 2
      · exact (hproj 3).add (hχs_cd.mul ((hhy_cd.comp (hproj 3)).sub (hproj 3))))
  have hFs_oth (z : Euc4) (k : Fin 4) (hk : k ≠ 3) : F_slow z k = z k := by
    fin_cases k <;> first | rfl | exact (hk rfl).elim
  have hFs_der (z : Euc4) : ε_0 ≤ deriv (fun t : ℝ => F_slow (z + t • EuclideanSpace.single 3 (1 : ℝ)) 3) 0 := by
    have hEq : (fun t : ℝ => F_slow (z + t • EuclideanSpace.single 3 (1 : ℝ)) 3) =
        fun t : ℝ => (z 3 + t) + χ_s z * (h_y (z 3 + t) - (z 3 + t)) := by
      funext t; change (z + t • EuclideanSpace.single (3 : Fin 4) (1 : ℝ)) 3 +
        χ_s (z + t • EuclideanSpace.single (3 : Fin 4) (1 : ℝ)) * _ = _
      simp [χ_s, EuclideanSpace.single]
    rw [hEq]
    have hu : HasDerivAt (fun t : ℝ => z 3 + t) 1 0 := by simpa using (hasDerivAt_id (0 : ℝ)).const_add (z 3)
    have hhy_at : HasDerivAt h_y (deriv h_y (z 3)) (z 3 + 0) := by
      rw [add_zero]; exact (hhy_cd.differentiable (by simp) (z 3)).hasDerivAt
    have hhy' : HasDerivAt (fun t : ℝ => h_y (z 3 + t)) (deriv h_y (z 3)) 0 := by
      simpa [Function.comp_def] using hhy_at.comp (0 : ℝ) hu
    have hd := hu.fun_add ((hhy'.fun_sub hu).const_mul (χ_s z))
    rw [hd.deriv]; nlinarith [hχs_bd z, hhy_der (z 3)]
  obtain ⟨Φs, hΦs_eq, hΦs_cd, hΦs_inv⟩ := swBBPush_fiberwise_euc4_diffeo 3 hFs_cd hFs_oth hε0_p hFs_der
  let g_slow : SmoothEucDiffeo 4 := ⟨Φs.toEquiv, hΦs_cd, hΦs_inv⟩
  have hgslow_apply (z : Euc4) : g_slow.toEquiv z = F_slow z := hΦs_eq z
  have hgslow_id (z : Euc4) (hz : z ∉ B_push) : g_slow.toEquiv z = z := by
    rw [hgslow_apply]
    have hterm : χ_s z * (h_y (z 3) - z 3) = 0 := by
      by_cases h0 : |z 0| < 1 / 8
      · by_cases h1 : |z 1| < 21 / 32
        · by_cases h2 : |z 2| < 43 / 32
          · have h3 : 21 / 16 ≤ |z 3| := not_lt.mp fun h => hz ⟨h0, h1, h2, h⟩
            rw [hhy_id (z 3) (Or.inr (by linarith)), sub_self, mul_zero]
          · push Not at h2
            have hz2 : z 2 ≤ 9 / 8 - 1 / 32 ∨ 21 / 16 + 1 / 32 ≤ z 2 := by
              rcases le_abs.mp h2 with h | h <;> [right; left] <;> linarith
            dsimp only [χ_s]; rw [swV3BGlue04Bump1D_eq_zero (by norm_num : (0 : ℝ) < 1 / 32) hz2]; ring
        · push Not at h1
          have hz1 : z 1 ≤ (c₁ - 9 * ρ_s * (5 / 8)) - 1 / 256 ∨ (c₁ + 9 * ρ_s * (5 / 8)) + 1 / 256 ≤ z 1 := by
            rcases le_abs.mp h1 with h | h <;> [right; left] <;> dsimp [ρ_s] at * <;> linarith [(abs_le.mp hc1).1, (abs_le.mp hc1).2]
          dsimp only [χ_s]; rw [swV3BGlue04Bump1D_eq_zero (by norm_num : (0 : ℝ) < 1 / 256) hz1]; ring
      · push Not at h0
        have hz0 : z 0 ≤ -(1 / 16) - 1 / 16 ∨ (1 / 16) + 1 / 16 ≤ z 0 := by
          rcases le_abs.mp h0 with h | h <;> [right; left] <;> linarith
        dsimp only [χ_s]; rw [swV3BGlue04Bump1D_eq_zero (by norm_num : (0 : ℝ) < 1 / 16) hz0]; ring
    ext k; fin_cases k <;> simp [F_slow, hterm]
  let χ_d : Euc4 → ℝ := fun z =>
    swV3BGlue04Bump1D (-(1 / 16)) (1 / 16) (1 / 16) (z 0) *
      swV3BGlue04Bump1D (c₁ - 9 * ρ_s * (5 / 8)) (c₁ + 9 * ρ_s * (5 / 8)) (1 / 256) (z 1) *
      swA0B4PhiY (z 3)
  have hχd_cd : ContDiff ℝ ∞ χ_d :=
    (((swV3BGlue04Bump1D_contDiff _ _ _).comp (hproj 0)).mul
      ((swV3BGlue04Bump1D_contDiff _ _ _).comp (hproj 1))).mul
      ((swV3BGlue04Bump1D_contDiff _ _ _).comp (hproj 3))
  have hχd_bd (z : Euc4) : 0 ≤ χ_d z ∧ χ_d z ≤ 1 := by
    have h0 := swV3BGlue04Bump1D_bounds (-(1 / 16)) (1 / 16) (1 / 16) (z 0)
    have h1 := swV3BGlue04Bump1D_bounds (c₁ - 9 * ρ_s * (5 / 8)) (c₁ + 9 * ρ_s * (5 / 8)) (1 / 256) (z 1)
    have h3 := swV3BGlue04Bump1D_bounds (-(1 / 256)) (1 / 256) (1 / 128) (z 3)
    exact ⟨mul_nonneg (mul_nonneg h0.1 h1.1) h3.1,
      (mul_le_mul (mul_le_mul h0.2 h1.2 h1.1 zero_le_one) h3.2 h3.1 (by norm_num)).trans_eq (by norm_num)⟩
  obtain ⟨Φd, hΦd_cd, hΦd_inv, _, hΦd_fix, hΦd_lin⟩ :=
    swBBPush_kStep_coordShift4D 2 hχd_cd (fun z t => by simp [χ_d, swA0B4PhiY, EuclideanSpace.single])
      (fun z => by rw [abs_of_nonneg (hχd_bd z).1]; exact (hχd_bd z).2)
      (a := 161 / 128) (b := 162 / 128) (by norm_num) (by norm_num) (-(1 / 8 : ℝ))
  let g_drop : SmoothEucDiffeo 4 := ⟨Φd.toEquiv, hΦd_cd, hΦd_inv⟩
  have hgdrop_id (z : Euc4) (hz : z ∉ B_push) : g_drop.toEquiv z = z := (hΦd_fix z (by
    by_cases h0 : |z 0| < 1 / 8
    · by_cases h1 : |z 1| < 21 / 32
      · by_cases h2 : |z 2| < 43 / 32
        · have h3 : 21 / 16 ≤ |z 3| := not_lt.mp fun h => hz ⟨h0, h1, h2, h⟩
          left; dsimp only [χ_d, swA0B4PhiY]
          rw [swV3BGlue04Bump1D_eq_zero (by norm_num : (0 : ℝ) < 1 / 128)
            (show z 3 ≤ -(1 / 256) - 1 / 128 ∨ 1 / 256 + 1 / 128 ≤ z 3 by rcases le_abs.mp h3 with h | h <;> [right; left] <;> linarith)]; ring
        · right; push Not at h2; linarith
      · push Not at h1; left; dsimp only [χ_d]
        rw [swV3BGlue04Bump1D_eq_zero (by norm_num : (0 : ℝ) < 1 / 256)
          (show z 1 ≤ (c₁ - 9 * ρ_s * (5 / 8)) - 1 / 256 ∨ (c₁ + 9 * ρ_s * (5 / 8)) + 1 / 256 ≤ z 1 by
            rcases le_abs.mp h1 with h | h <;> [right; left] <;> dsimp [ρ_s] at * <;> linarith [(abs_le.mp hc1).1, (abs_le.mp hc1).2])]; ring
    · push Not at h0; left; dsimp only [χ_d]
      rw [swV3BGlue04Bump1D_eq_zero (by norm_num : (0 : ℝ) < 1 / 16)
        (show z 0 ≤ -(1 / 16) - 1 / 16 ∨ (1 / 16) + 1 / 16 ≤ z 0 by rcases le_abs.mp h0 with h | h <;> [right; left] <;> linarith)]; ring)).1
  let g_sd : SmoothEucDiffeo 4 := g_slow.trans g_drop
  have hgsd_id (z : Euc4) (hz : z ∉ B_push) : g_sd.toEquiv z = z := by
    change g_drop.toEquiv (g_slow.toEquiv z) = z; rw [hgslow_id z hz, hgdrop_id z hz]
  obtain ⟨Φ_sd, hΦsd_on, hΦsd_out, hΦsd_maps⟩ := exists_smoothDiffeo4D_of_compact_supported
    hU_open (swA0B_isOpen_box _ _ _ _) (swA0B_isCompact_box (by norm_num) (by norm_num) (by norm_num) (by norm_num))
    hBK hKU hΦ_cd hΦ_bij hΦ_inj g_sd hgsd_id
  let Φ_push : SmoothDiffeo4D M := Φ_sd.trans Φ_tor
  have hΦsd_on_U (z : Euc4) (hz : z ∈ swFinalGroupA4Usub) : Φ_sd (Φ_sub z) = Φ_sub (g_sd.toEquiv z) := by
    by_cases hzB : z ∈ B_push
    · exact hΦsd_on z (hBK hzB)
    · rw [hΦsd_out _ (by rintro ⟨w, hwB, hEq⟩; exact hzB (hΦ_inj (hKU (hBK hwB)) hz hEq ▸ hwB)), hgsd_id z hzB]
  have hTor_out_push (x : M) (hx : x ∉ Φ_sub '' B_push) : Φ_tor x = x :=
    hTor_out x fun h => hx (Set.image_mono hBtot_sub h)
  have hTor_maps_push : MapsTo Φ_tor (Φ_sub '' B_push) (Φ_sub '' B_push) := fun x hx => by
    by_cases hxt : x ∈ Φ_sub '' {z : Euc4 | |z 0| < 1 / 8 ∧ |z 1| < 21 / 32 ∧ |z 2| < 75 / 64 ∧ |z 3| < 21 / 16}
    · exact Set.image_mono hBtot_sub (hTor_maps hxt)
    · rw [hTor_out x hxt]; exact hx
  have hgsd_drop_eval (s₁ u₀ dv u₁ : ℝ) (hs₁ : |s₁| ≤ 1 / 16) (hdv : |dv| ≤ 1 / 8192)
      (hu₀ : |u₀| ≤ 9 * ρ_s * (5 / 8)) (_hu₁ : |u₁| ≤ 1 / 64) :
      g_sd.toEquiv (WithLp.toLp 2 ![s₁, c₁ + u₀, 5 / 4 + dv, u₁]) =
        WithLp.toLp 2 ![s₁, c₁ + u₀, swA0B4Z2Drop (h_y u₁) + dv, h_y u₁] := by
    let z0 : Euc4 := WithLp.toLp 2 ![s₁, c₁ + u₀, 5 / 4 + dv, u₁]
    have hχs1 : χ_s z0 = 1 := by
      dsimp only [χ_s]
      rw [show z0 0 = s₁ from rfl, show z0 1 = c₁ + u₀ from rfl, show z0 2 = 5 / 4 + dv from rfl,
        swV3BGlue04Bump1D_eq_one (by norm_num) (abs_le.mp hs₁).1 (abs_le.mp hs₁).2,
        swV3BGlue04Bump1D_eq_one (by norm_num) (by linarith [(abs_le.mp hu₀).1]) (by linarith [(abs_le.mp hu₀).2]),
        swV3BGlue04Bump1D_eq_one (by norm_num) (by linarith [(abs_le.mp hdv).1]) (by linarith [(abs_le.mp hdv).2])]; ring
    have h1 : g_slow.toEquiv z0 = WithLp.toLp 2 ![s₁, c₁ + u₀, 5 / 4 + dv, h_y u₁] := by
      rw [hgslow_apply]; ext k; fin_cases k <;> simp [F_slow, z0, hχs1]
    set z1 : Euc4 := WithLp.toLp 2 ![s₁, c₁ + u₀, 5 / 4 + dv, h_y u₁]
    have hχd1 : χ_d z1 = swA0B4PhiY (h_y u₁) := by
      dsimp only [χ_d]
      rw [show z1 0 = s₁ from rfl, show z1 1 = c₁ + u₀ from rfl, show z1 3 = h_y u₁ from rfl,
        swV3BGlue04Bump1D_eq_one (by norm_num) (abs_le.mp hs₁).1 (abs_le.mp hs₁).2,
        swV3BGlue04Bump1D_eq_one (by norm_num) (by linarith [(abs_le.mp hu₀).1]) (by linarith [(abs_le.mp hu₀).2])]; ring
    have h2 : Φd z1 = WithLp.toLp 2 ![s₁, c₁ + u₀, swA0B4Z2Drop (h_y u₁) + dv, h_y u₁] := by
      have hb := swV3BGlue04Bump1D_bounds (-(1 / 256)) (1 / 256) (1 / 128) (h_y u₁)
      have hlin := hΦd_lin z1
        (by change |5 / 4 + dv| ≤ 161 / 128; exact abs_le.mpr ⟨by linarith [(abs_le.mp hdv).1], by linarith [(abs_le.mp hdv).2]⟩)
        (by rw [hχd1]; change |5 / 4 + dv + -(1 / 8 : ℝ) * swA0B4PhiY (h_y u₁)| ≤ 161 / 128
            exact abs_le.mpr ⟨by unfold swA0B4PhiY; linarith [(abs_le.mp hdv).1, hb.2], by unfold swA0B4PhiY; linarith [(abs_le.mp hdv).2, hb.1]⟩)
      rw [hlin, hχd1]; ext k; fin_cases k <;> (simp [z1, swA0B4Z2Drop, EuclideanSpace.single]; try ring)
    change Φd (g_slow.toEquiv z0) = _; rw [h1, h2]
  have hcol_K (s₁ u₀ dv u₁ : ℝ) (hs₁ : |s₁| ≤ 1 / 16) (hdv : |dv| ≤ 1 / 8192) (hu₀ : |u₀| ≤ 1 / 64) (hu₁ : |u₁| ≤ 1 / 64) :
      WithLp.toLp 2 ![s₁, c₁ + u₀, 5 / 4 + dv, u₁] ∈ K_push :=
    ⟨hs₁.trans (by norm_num), (abs_add_le c₁ u₀).trans (by linarith),
      by change |5 / 4 + dv| ≤ 43 / 32; exact abs_le.mpr ⟨by linarith [(abs_le.mp hdv).1], by linarith [(abs_le.mp hdv).2]⟩,
      hu₁.trans (by norm_num)⟩
  refine ⟨h_y, Φ_push, hhy_cd, hhy_odd, hhy_id, hhy_mid, hhy_Ioo, hBK.trans hKU,
    fun x hx => by change Φ_tor (Φ_sd x) = x; rw [hΦsd_out x hx, hTor_out_push x hx],
    fun x hx => hTor_maps_push (hΦsd_maps hx), ?_, ?_, ?_, ?_, ?_⟩
  · intro s₁ z₂ u hz2 hu hzU
    let z0 : Euc4 := WithLp.toLp 2 ![s₁, c₁ + u 0, z₂, u 1]
    have hdisj : 9 * ρ_s * (5 / 8) + 1 / 256 ≤ |u 0| ∨ 3 / 256 ≤ |u 1| := by
      by_contra hnot; push Not at hnot
      have hsq : ‖u‖ ^ 2 = (u 0) ^ 2 + (u 1) ^ 2 := by rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; simp [Real.norm_eq_abs, sq_abs]
      have h0 : (u 0) ^ 2 < (1 / 128 : ℝ) ^ 2 := by rw [← sq_abs]; dsimp [ρ_s] at *; nlinarith [abs_nonneg (u 0), hnot.1]
      have h1 : (u 1) ^ 2 < (3 / 256 : ℝ) ^ 2 := by rw [← sq_abs]; nlinarith [abs_nonneg (u 1), hnot.2]
      nlinarith [norm_nonneg u]
    have hs_id : g_slow.toEquiv z0 = z0 := by
      rw [hgslow_apply]
      have ht : χ_s z0 * (h_y (z0 3) - z0 3) = 0 := by
        rcases hdisj with h0 | h1
        · have h0' : z0 1 ≤ (c₁ - 9 * ρ_s * (5 / 8)) - 1 / 256 ∨ (c₁ + 9 * ρ_s * (5 / 8)) + 1 / 256 ≤ z0 1 := by
            change c₁ + u 0 ≤ _ ∨ _ ≤ c₁ + u 0; rcases le_abs.mp h0 with h | h <;> [right; left] <;> linarith
          dsimp only [χ_s]; rw [swV3BGlue04Bump1D_eq_zero (by norm_num : (0 : ℝ) < 1 / 256) h0']; ring
        · rw [hhy_id (z0 3) (Or.inr h1), sub_self, mul_zero]
      ext k; fin_cases k <;> simp [F_slow, ht]
    have hd_id : g_drop.toEquiv z0 = z0 := (hΦd_fix z0 (Or.inl (by
      rcases hdisj with h0 | h1
      · have h0' : z0 1 ≤ (c₁ - 9 * ρ_s * (5 / 8)) - 1 / 256 ∨ (c₁ + 9 * ρ_s * (5 / 8)) + 1 / 256 ≤ z0 1 := by
          change c₁ + u 0 ≤ _ ∨ _ ≤ c₁ + u 0; rcases le_abs.mp h0 with h | h <;> [right; left] <;> linarith
        dsimp only [χ_d]; rw [swV3BGlue04Bump1D_eq_zero (by norm_num : (0 : ℝ) < 1 / 256) h0']; ring
      · dsimp only [χ_d, swA0B4PhiY]
        rw [swV3BGlue04Bump1D_eq_zero (by norm_num : (0 : ℝ) < 1 / 128)
          (show z0 3 ≤ -(1 / 256) - 1 / 128 ∨ 1 / 256 + 1 / 128 ≤ z0 3 by
            change u 1 ≤ _ ∨ _ ≤ u 1; rcases le_abs.mp h1 with h | h <;> [right; left] <;> linarith)]; ring))).1
    have hnot_tor : Φ_sub z0 ∉ Φ_sub '' {z : Euc4 | |z 0| < 1 / 8 ∧ |z 1| < 21 / 32 ∧ |z 2| < 75 / 64 ∧ |z 3| < 21 / 16} := by
      rintro ⟨w, hw, hEq⟩
      have hzw := hΦ_inj (hKU (hBK (hBtot_sub hw))) hzU hEq
      have h2 := hw.2.2.1; rw [hzw] at h2; change |z₂| < 75 / 64 at h2; rw [abs_of_pos (by linarith)] at h2; linarith
    change Φ_tor (Φ_sd (Φ_sub z0)) = Φ_sub z0
    rw [hΦsd_on_U z0 hzU, show g_sd.toEquiv z0 = z0 by change g_drop.toEquiv (g_slow.toEquiv z0) = z0; rw [hs_id, hd_id], hTor_out _ hnot_tor]
  · intro u s₁ dv hdu hs₁ hdv
    have hu0 : |u 0 - (9 / 2) * ρ_s| ≤ (1 + 1 / 512) * (17 / 16) * ρ_s :=
      (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le (u - cP) 0).trans hdu
    have hu1 : |u 1| ≤ (1 + 1 / 512) * (17 / 16) * ρ_s := by
      have h := (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le (u - cP) 1).trans hdu
      rwa [show (u - cP) 1 = u 1 by change u 1 - 0 = u 1; ring] at h
    have hu0_le : |u 0| ≤ 9 * ρ_s * (5 / 8) := abs_le.mpr ⟨by dsimp [ρ_s] at *; linarith [(abs_le.mp hu0).1], by dsimp [ρ_s] at *; linarith [(abs_le.mp hu0).2]⟩
    have hhy1 : h_y (u 1) = u 1 := hhy_id (u 1) (Or.inl (by dsimp [ρ_s] at *; linarith))
    have hdrop1 : swA0B4Z2Drop (u 1) = 9 / 8 := by
      unfold swA0B4Z2Drop swA0B4PhiY
      rw [swV3BGlue04Bump1D_eq_one (by norm_num) (by dsimp [ρ_s] at *; linarith [(abs_le.mp hu1).1]) (by dsimp [ρ_s] at *; linarith [(abs_le.mp hu1).2])]; norm_num
    change Φ_tor (Φ_sd (Φ_sub _)) = _
    rw [hΦsd_on _ (hcol_K s₁ (u 0) dv (u 1) hs₁ hdv (by dsimp [ρ_s] at *; linarith) (by dsimp [ρ_s] at *; linarith)),
      hgsd_drop_eval s₁ (u 0) dv (u 1) hs₁ hdv hu0_le (by dsimp [ρ_s] at *; linarith), hhy1, hdrop1]
    exact hTor_P u s₁ dv hdu hs₁ hdv
  · intro u s₁ dv hdu hs₁ hdv
    have hu0 : |u 0 + (9 / 2) * ρ_s| ≤ (1 + 1 / 512) * (17 / 16) * ρ_s := by
      have h := (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le (u - cM) 0).trans hdu
      rwa [show (u - cM) 0 = u 0 + (9 / 2) * ρ_s by change u 0 - -(9 / 2) * ρ_s = _; ring] at h
    have hu1 : |u 1| ≤ (1 + 1 / 512) * (17 / 16) * ρ_s := by
      have h := (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le (u - cM) 1).trans hdu
      rwa [show (u - cM) 1 = u 1 by change u 1 - 0 = u 1; ring] at h
    have hu0_le : |u 0| ≤ 9 * ρ_s * (5 / 8) := abs_le.mpr ⟨by dsimp [ρ_s] at *; linarith [(abs_le.mp hu0).1], by dsimp [ρ_s] at *; linarith [(abs_le.mp hu0).2]⟩
    have hhy1 : h_y (u 1) = u 1 := hhy_id (u 1) (Or.inl (by dsimp [ρ_s] at *; linarith))
    have hdrop1 : swA0B4Z2Drop (u 1) = 9 / 8 := by
      unfold swA0B4Z2Drop swA0B4PhiY
      rw [swV3BGlue04Bump1D_eq_one (by norm_num) (by dsimp [ρ_s] at *; linarith [(abs_le.mp hu1).1]) (by dsimp [ρ_s] at *; linarith [(abs_le.mp hu1).2])]; norm_num
    change Φ_tor (Φ_sd (Φ_sub _)) = _
    rw [hΦsd_on _ (hcol_K s₁ (u 0) dv (u 1) hs₁ hdv (by dsimp [ρ_s] at *; linarith) (by dsimp [ρ_s] at *; linarith)),
      hgsd_drop_eval s₁ (u 0) dv (u 1) hs₁ hdv hu0_le (by dsimp [ρ_s] at *; linarith), hhy1, hdrop1]
    exact hTor_M u s₁ dv hdu hs₁ hdv
  · intro s₁ u hs₁ hu hgeP hgeM
    have hu0_64 : |u 0| ≤ 1 / 64 := (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le u 0).trans hu
    have hu1_64 : |u 1| ≤ 1 / 64 := (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le u 1).trans hu
    let z0 : Euc4 := WithLp.toLp 2 ![s₁, c₁ + u 0, 5 / 4, u 1]
    have hzK : z0 ∈ K_push := by
      have h := hcol_K s₁ (u 0) 0 (u 1) hs₁ (by norm_num) hu0_64 hu1_64; rwa [add_zero] at h
    by_cases hu0 : |u 0| ≤ 9 * ρ_s * (5 / 8)
    · have hsd_eq : g_sd.toEquiv z0 = WithLp.toLp 2 ![s₁, c₁ + u 0, swA0B4Z2Drop (h_y (u 1)), h_y (u 1)] := by
        have h := hgsd_drop_eval s₁ (u 0) 0 (u 1) hs₁ (by norm_num) hu0 hu1_64; rwa [add_zero, add_zero] at h
      by_cases hu1_in : |u 1| ≤ 1 / 256
      · have hhy1 : h_y (u 1) = u 1 := hhy_id (u 1) (Or.inl hu1_in)
        have hdrop1 : swA0B4Z2Drop (u 1) = 9 / 8 := by
          unfold swA0B4Z2Drop swA0B4PhiY
          rw [swV3BGlue04Bump1D_eq_one (by norm_num) (abs_le.mp hu1_in).1 (abs_le.mp hu1_in).2]; norm_num
        obtain ⟨w, hwU, hwEq, hw0, hgt, hge, hcore, hclr⟩ := hTor_flat s₁ u hs₁ hu hgeP hgeM
        refine ⟨w, hwU, ?_, hw0, hgt, hge, hcore, Or.inl (by rcases hclr with h | h | h <;> [exact Or.inl h; exact Or.inr (Or.inl h); exact Or.inr (Or.inr (Or.inr h))])⟩
        change Φ_tor (Φ_sd (Φ_sub z0)) = Φ_sub w; rw [hΦsd_on z0 hzK, hsd_eq, hhy1, hdrop1]; exact hwEq
      · push Not at hu1_in
        let u' : Euc 2 := WithLp.toLp 2 ![u 0, h_y (u 1)]
        have hu'1_gt : 1 / 256 < |u' 1| := by
          change 1 / 256 < |h_y (u 1)|
          by_cases h3 : |u 1| < 3 / 256
          · exact (hhy_Ioo_abs (u 1) ⟨hu1_in, h3⟩).1
          · rw [hhy_id (u 1) (Or.inr (not_lt.mp h3))]; exact hu1_in
        have hu'1_64 : |u' 1| ≤ 1 / 64 := hhy_bd16 (u 1) hu1_64
        have hzd := swA0B4Z2Drop_bounds (h_y (u 1))
        obtain ⟨w, hwU, hwEq, hw0, hsnd, hcore, hdisj⟩ := hTor_neck s₁ (swA0B4Z2Drop (h_y (u 1))) u' hs₁ hzd.1
          (by have h1 : (u' 1) ^ 2 ≤ (1 / 64 : ℝ) ^ 2 := by rw [← sq_abs]; nlinarith [abs_nonneg (u' 1)]
              nlinarith [hzd.1, hzd.2])
          hu0_64 hu'1_64 (Or.inr (by dsimp [ρ_s] at *; linarith))
        refine ⟨w, hwU, ?_, hw0, fun _ _ => hsnd, hsnd.le, hcore, ?_⟩
        · change Φ_tor (Φ_sd (Φ_sub z0)) = Φ_sub w; rw [hΦsd_on z0 hzK, hsd_eq]; exact hwEq
        · rcases hdisj with hclr | ⟨hz_Ioo, hu0_lt, _, hw0, hw1, hw2, hw3, hw3_lo, hw3_le, _, _⟩
          · exact Or.inl hclr
          · have hu1_lt3 : |u 1| < 3 / 256 := by
              by_contra hge; push Not at hge
              have hhy3 : h_y (u 1) = u 1 := hhy_id (u 1) (Or.inr hge)
              have hzd54 : swA0B4Z2Drop (h_y (u 1)) = 5 / 4 := by
                rw [hhy3]; unfold swA0B4Z2Drop swA0B4PhiY
                rw [swV3BGlue04Bump1D_eq_zero (by norm_num) (show u 1 ≤ -(1 / 256) - 1 / 128 ∨ 1 / 256 + 1 / 128 ≤ u 1 by
                  rcases le_abs.mp hge with h | h <;> [right; left] <;> linarith)]; norm_num
              linarith [hz_Ioo.2]
            refine Or.inr ⟨hu0_lt, ⟨hu1_in, hu1_lt3⟩, hz_Ioo, ?_, hw3_lo, by rw [hw2]; exact hw3_le⟩
            ext k; fin_cases k <;> [exact hw0; exact hw1; exact hw2; exact hw3]
    · push Not at hu0
      set y1 := g_slow.toEquiv z0
      have hy1_eq : y1 = WithLp.toLp 2 ![s₁, c₁ + u 0, 5 / 4, u 1 + χ_s z0 * (h_y (u 1) - u 1)] := hgslow_apply z0
      set u1' := u 1 + χ_s z0 * (h_y (u 1) - u 1)
      have hu1'_64 : |u1'| ≤ 1 / 64 := by
        have hχ := hχs_bd z0; have hhy64 := hhy_bd16 (u 1) hu1_64
        have hEq : u1' = (1 - χ_s z0) * u 1 + χ_s z0 * h_y (u 1) := by dsimp only [u1']; ring
        rw [hEq]; exact (abs_add_le _ _).trans (by rw [abs_mul, abs_mul, abs_of_nonneg (by linarith), abs_of_nonneg hχ.1]; nlinarith)
      have hdrop_eq : g_drop.toEquiv y1 = WithLp.toLp 2 ![s₁, c₁ + u 0, 5 / 4 - (1 / 8 : ℝ) * χ_d y1, u1'] := by
        have hχd := hχd_bd y1
        have hy1_2 : y1 2 = 5 / 4 := by rw [hy1_eq]; rfl
        have hlin := hΦd_lin y1 (by rw [hy1_2]; norm_num)
          (by rw [hy1_2]; exact abs_le.mpr ⟨by linarith [hχd.2], by linarith [hχd.1]⟩)
        change Φd y1 = _; rw [hlin, hy1_eq]; ext k; fin_cases k <;> (simp [EuclideanSpace.single]; try ring)
      have hzd_lo : 9 / 8 ≤ 5 / 4 - (1 / 8 : ℝ) * χ_d y1 := by linarith [(hχd_bd y1).2]
      have hzd_hi : 5 / 4 - (1 / 8 : ℝ) * χ_d y1 ≤ 5 / 4 := by linarith [(hχd_bd y1).1]
      let u' : Euc 2 := WithLp.toLp 2 ![u 0, u1']
      obtain ⟨w, hwU, hwEq, hw0, hsnd, hcore, hdisj⟩ := hTor_neck s₁ (5 / 4 - (1 / 8 : ℝ) * χ_d y1) u' hs₁ hzd_lo
        (by have hu'1_bd : |u' 1| ≤ 1 / 64 := hu1'_64
            have h1 : (u' 1) ^ 2 ≤ (1 / 64 : ℝ) ^ 2 := by rw [← sq_abs]; nlinarith [abs_nonneg (u' 1)]
            nlinarith)
        hu0_64 hu1'_64 (Or.inl hu0)
      refine ⟨w, hwU, ?_, hw0, fun _ _ => hsnd, hsnd.le, hcore, ?_⟩
      · change Φ_tor (Φ_sd (Φ_sub z0)) = Φ_sub w; rw [hΦsd_on z0 hzK]; change Φ_tor (Φ_sub (g_drop.toEquiv y1)) = Φ_sub w; rw [hdrop_eq]; exact hwEq
      · rcases hdisj with hclr | ⟨_, hu0_lt, _⟩
        · exact Or.inl hclr
        · exfalso; change |u 0| < 9 * ρ_s * (3 / 8) at hu0_lt; dsimp [ρ_s] at *; linarith
  · intro s₁ u hs₁ hu0 hu1 hzd hbd
    have hu1_64 : |u 1| ≤ 1 / 64 := by linarith [hu1.2]
    have hsd_eq : g_sd.toEquiv (WithLp.toLp 2 ![s₁, c₁ + u 0, 5 / 4, u 1]) =
        WithLp.toLp 2 ![s₁, c₁ + u 0, swA0B4Z2Drop (h_y (u 1)), h_y (u 1)] := by
      have h := hgsd_drop_eval s₁ (u 0) 0 (u 1) hs₁ (by norm_num) hu0 hu1_64; rwa [add_zero, add_zero] at h
    have hzK : WithLp.toLp 2 ![s₁, c₁ + u 0, 5 / 4, u 1] ∈ K_push := by
      have h := hcol_K s₁ (u 0) 0 (u 1) hs₁ (by norm_num) (by dsimp [ρ_s] at *; linarith) hu1_64; rwa [add_zero] at h
    let u' : Euc 2 := WithLp.toLp 2 ![u 0, h_y (u 1)]
    change Φ_tor (Φ_sd (Φ_sub _)) = _
    rw [hΦsd_on _ hzK, hsd_eq]
    exact hTor_fade s₁ (swA0B4Z2Drop (h_y (u 1))) u' hs₁ hzd.1 hzd.2 hu0 (hhy_bd16 (u 1) hu1_64) hbd

end CartesianDropAndSlow

#print axioms Poincare4DModern.Core.swFinalGroupA0B4_cartesian_slowDrop_torPush

end Poincare4DModern.Core
