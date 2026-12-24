/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_SwFinal_GroupA0B6A1_RadialProfileDiffeo4D

set_option maxSynthPendingDepth 3

noncomputable section


/-!
# Endgame Group A0B6A: Curved 4D Back-Arc Swap Diffeomorphism on `Euc4` (`SwFinal_GroupA0B6A`)
(`BKKPR15_16Stage4_SwarmP1AF3_SwFinal_GroupA0B6A_BackSwapEuc4D`)

Constructs the explicit closed-form `SmoothEucDiffeo 4` `Θ_curved := R_down ≫ Θ_low ≫ R_down⁻¹`
for `#683` (`τ_u = true` back-arc meridian swap), parameterized by any half-span `L ≥ 1/4` and
arbitrarily thin back-arc height `δ ∈ (0, 1/64]`.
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

section BackSwapEuc4

/-- **Curved 4D Back-Arc Swap Diffeomorphism (`swFinalGroupA0B6A_curved_backSwap_euc4`)**. -/
theorem swFinalGroupA0B6A_curved_backSwap_euc4 {L δ : ℝ} (hL : 1 / 4 ≤ L) (hδ0 : 0 < δ) (hδ64 : δ ≤ 1 / 64) :
    let s_lo : ℝ := 1 + δ / 4
    let s_hi : ℝ := 2 * (1132 / 1000 : ℝ) - s_lo
    ∃ Θ : SmoothEucDiffeo 4,
      (∀ z : Euc4, (1 / 16 ≤ |z 0| ∨ L + 1 / 32 ≤ |z 1| ∨
        ‖euc4SndCLM z‖ ^ 2 ≤ s_lo ∨ s_hi ≤ ‖euc4SndCLM z‖ ^ 2) →
          Θ.toEquiv z = z ∧ Θ.toEquiv.symm z = z) ∧
      (∀ z : Euc4, |z 1| ≤ L - 5 / 32 → 1 + 2 * δ ≤ ‖euc4SndCLM z‖ ^ 2 →
        Θ.toEquiv z = z ∧ Θ.toEquiv.symm z = z) ∧
      (∀ z : Euc4, Θ.toEquiv z ≠ z →
        |z 0| < 1 / 16 ∧ |z 1| < L + 1 / 32 ∧ s_lo < ‖euc4SndCLM z‖ ^ 2 ∧ ‖euc4SndCLM z‖ ^ 2 < s_hi ∧
        |(Θ.toEquiv z) 0| < 1 / 16 ∧ |(Θ.toEquiv z) 1| < L + 1 / 32 ∧
        s_lo < ‖euc4SndCLM (Θ.toEquiv z)‖ ^ 2 ∧ ‖euc4SndCLM (Θ.toEquiv z)‖ ^ 2 < s_hi ∧
        (|(Θ.toEquiv z) 1| ≤ L - 5 / 32 → ‖euc4SndCLM (Θ.toEquiv z)‖ ^ 2 < 1 + 2 * δ)) ∧
      (∀ z : Euc4, L - 1 / 8 ≤ |(Θ.toEquiv z) 1| →
        ((17 / 16 : ℝ) ≤ ‖euc4SndCLM z‖ → (17 / 16 : ℝ) ≤ ‖euc4SndCLM (Θ.toEquiv z)‖) ∧
        ((17 / 16 : ℝ) < ‖euc4SndCLM z‖ → (17 / 16 : ℝ) < ‖euc4SndCLM (Θ.toEquiv z)‖)) ∧
      (∀ (s₁ t w₂ w₃ : ℝ), |s₁| ≤ 1 / 1024 → |t| ≤ 1 / 256 →
        (17 / 16 : ℝ) ≤ ‖euc4SndCLM (WithLp.toLp 2 ![s₁, -L + t, w₂, w₃])‖ →
        ‖euc4SndCLM (WithLp.toLp 2 ![s₁, -L + t, w₂, w₃])‖ ≤ (17 / 16 : ℝ) * (1 + 1 / 512) →
        Θ.toEquiv (WithLp.toLp 2 ![s₁, -L + t, w₂, w₃]) = WithLp.toLp 2 ![s₁, L + t, w₂, w₃] ∧
        Θ.toEquiv (WithLp.toLp 2 ![s₁, L + t, w₂, w₃]) = WithLp.toLp 2 ![s₁, -L + t, w₂, w₃]) := by
  intro s_lo s_hi
  obtain ⟨R_down, h_down, hhd_mono, hhd_comp, hRd01, _, hRd_id, hRd_end, hRd_min, hRd_ray⟩ :=
    swFinalGroupA0B6A1_radial_profile_diffeo hL hδ0 hδ64
  have hproj (k : Fin 4) : ContDiff ℝ ∞ (fun z : Euc4 => z k) := (EuclideanSpace.proj (𝕜 := ℝ) k).contDiff
  let χ_r : Euc4 → ℝ := fun z => swV3BGlue04Bump1D (1 + δ / 2) (1 + δ) (δ / 4) (‖euc4SndCLM z‖ ^ 2)
  have hχr_cd : ContDiff ℝ ∞ χ_r := (swV3BGlue04Bump1D_contDiff _ _ _).comp swA0B6_contDiff_sndSq
  have hχr_bd (z : Euc4) : 0 ≤ χ_r z ∧ χ_r z ≤ 1 := swV3BGlue04Bump1D_bounds _ _ _ _
  have hχr_one {z : Euc4} (h1 : 1 + δ / 2 ≤ ‖euc4SndCLM z‖ ^ 2) (h2 : ‖euc4SndCLM z‖ ^ 2 ≤ 1 + δ) : χ_r z = 1 :=
    swV3BGlue04Bump1D_eq_one (by linarith) h1 h2
  have hχr_zero {z : Euc4} (h : ‖euc4SndCLM z‖ ^ 2 ≤ s_lo ∨ 1 + 2 * δ ≤ ‖euc4SndCLM z‖ ^ 2) : χ_r z = 0 :=
    swV3BGlue04Bump1D_eq_zero (by linarith) (by rcases h with h | h; exact Or.inl (by dsimp only [s_lo] at h; linarith); exact Or.inr (by linarith))
  let χ₁ : Euc4 → ℝ := fun z => χ_r z *
    (swV3BGlue04Bump1D (-L - 1 / 256) (-L + 1 / 256) (1 / 128) (z 1) -
      swV3BGlue04Bump1D (L - 1 / 256) (L + 1 / 256) (1 / 128) (z 1))
  have hχ1_cd : ContDiff ℝ ∞ χ₁ :=
    hχr_cd.mul (((swV3BGlue04Bump1D_contDiff _ _ _).comp (hproj 1)).sub ((swV3BGlue04Bump1D_contDiff _ _ _).comp (hproj 1)))
  have hχ1_bd (z : Euc4) : |χ₁ z| ≤ 1 := by
    have hL_b := swV3BGlue04Bump1D_bounds (-L - 1 / 256) (-L + 1 / 256) (1 / 128) (z 1)
    have hR_b := swV3BGlue04Bump1D_bounds (L - 1 / 256) (L + 1 / 256) (1 / 128) (z 1)
    have hdif : |swV3BGlue04Bump1D (-L - 1 / 256) (-L + 1 / 256) (1 / 128) (z 1) -
        swV3BGlue04Bump1D (L - 1 / 256) (L + 1 / 256) (1 / 128) (z 1)| ≤ 1 := abs_le.mpr ⟨by linarith, by linarith⟩
    dsimp only [χ₁]; rw [abs_mul, abs_of_nonneg (hχr_bd z).1]
    exact (mul_le_mul (hχr_bd z).2 hdif (abs_nonneg _) zero_le_one).trans_eq (one_mul 1)
  have hχ1_indep (z : Euc4) (t : ℝ) : χ₁ (z + t • EuclideanSpace.single 0 (1 : ℝ)) = χ₁ z := by
    have hsq : ‖euc4SndCLM (z + t • EuclideanSpace.single 0 (1 : ℝ))‖ ^ 2 = ‖euc4SndCLM z‖ ^ 2 := by
      rw [swA0B6_snd_norm_sq, swA0B6_snd_norm_sq]; simp [EuclideanSpace.single]
    have h1 : (z + t • EuclideanSpace.single (0 : Fin 4) (1 : ℝ)) 1 = z 1 := by simp [EuclideanSpace.single]
    dsimp only [χ₁, χ_r]; rw [hsq, h1]
  obtain ⟨Φ₁, hΦ1_cd, hΦ1_inv, hΦ1_oth, hΦ1_fix, hΦ1_lin⟩ :=
    swBBPush_kStep_coordShift4D 0 hχ1_cd hχ1_indep hχ1_bd (a := 1 / 32) (b := 1 / 16) (by norm_num) (by norm_num) (1 / 128)
  let χ₂ : Euc4 → ℝ := fun z => χ_r z *
    (swV3BGlue04Bump1D (1 / 128 - 1 / 1024) (1 / 128 + 1 / 1024) (1 / 512) (z 0) -
      swV3BGlue04Bump1D (-(1 / 128) - 1 / 1024) (-(1 / 128) + 1 / 1024) (1 / 512) (z 0))
  have hχ2_cd : ContDiff ℝ ∞ χ₂ :=
    hχr_cd.mul (((swV3BGlue04Bump1D_contDiff _ _ _).comp (hproj 0)).sub ((swV3BGlue04Bump1D_contDiff _ _ _).comp (hproj 0)))
  have hχ2_bd (z : Euc4) : |χ₂ z| ≤ 1 := by
    have hP := swV3BGlue04Bump1D_bounds (1 / 128 - 1 / 1024) (1 / 128 + 1 / 1024) (1 / 512) (z 0)
    have hM := swV3BGlue04Bump1D_bounds (-(1 / 128) - 1 / 1024) (-(1 / 128) + 1 / 1024) (1 / 512) (z 0)
    have hdif : |swV3BGlue04Bump1D (1 / 128 - 1 / 1024) (1 / 128 + 1 / 1024) (1 / 512) (z 0) -
        swV3BGlue04Bump1D (-(1 / 128) - 1 / 1024) (-(1 / 128) + 1 / 1024) (1 / 512) (z 0)| ≤ 1 := abs_le.mpr ⟨by linarith, by linarith⟩
    dsimp only [χ₂]; rw [abs_mul, abs_of_nonneg (hχr_bd z).1]
    exact (mul_le_mul (hχr_bd z).2 hdif (abs_nonneg _) zero_le_one).trans_eq (one_mul 1)
  have hχ2_indep (z : Euc4) (t : ℝ) : χ₂ (z + t • EuclideanSpace.single 1 (1 : ℝ)) = χ₂ z := by
    have hsq : ‖euc4SndCLM (z + t • EuclideanSpace.single 1 (1 : ℝ))‖ ^ 2 = ‖euc4SndCLM z‖ ^ 2 := by
      rw [swA0B6_snd_norm_sq, swA0B6_snd_norm_sq]; simp [EuclideanSpace.single]
    have h0 : (z + t • EuclideanSpace.single (1 : Fin 4) (1 : ℝ)) 0 = z 0 := by simp [EuclideanSpace.single]
    dsimp only [χ₂, χ_r]; rw [hsq, h0]
  obtain ⟨Φ₂, hΦ2_cd, hΦ2_inv, hΦ2_oth, hΦ2_fix, hΦ2_lin⟩ :=
    swBBPush_kStep_coordShift4D 1 hχ2_cd hχ2_indep hχ2_bd (a := L + 1 / 256) (b := L + 1 / 32) (by linarith) (by linarith) (2 * L)
  let S₁ : SmoothEucDiffeo 4 := ⟨Φ₁.toEquiv, hΦ1_cd, hΦ1_inv⟩
  let S₂ : SmoothEucDiffeo 4 := ⟨Φ₂.toEquiv, hΦ2_cd, hΦ2_inv⟩
  let Θ_low : SmoothEucDiffeo 4 := S₁.trans (S₂.trans S₁)
  have hLow_snd (z : Euc4) : (Θ_low.toEquiv z) 2 = z 2 ∧ (Θ_low.toEquiv z) 3 = z 3 := by
    change (Φ₁ (Φ₂ (Φ₁ z))) 2 = z 2 ∧ (Φ₁ (Φ₂ (Φ₁ z))) 3 = z 3
    rw [hΦ1_oth _ 2 (by decide), hΦ2_oth _ 2 (by decide), hΦ1_oth _ 2 (by decide),
      hΦ1_oth _ 3 (by decide), hΦ2_oth _ 3 (by decide), hΦ1_oth _ 3 (by decide)]; exact ⟨rfl, rfl⟩
  have hLow_sndSq (z : Euc4) : ‖euc4SndCLM (Θ_low.toEquiv z)‖ ^ 2 = ‖euc4SndCLM z‖ ^ 2 := by
    rw [swA0B6_snd_norm_sq, swA0B6_snd_norm_sq, (hLow_snd z).1, (hLow_snd z).2]
  have hLow_id (z : Euc4) (hz : 1 / 16 ≤ |z 0| ∨ L + 1 / 32 ≤ |z 1| ∨
      ‖euc4SndCLM z‖ ^ 2 ≤ s_lo ∨ 1 + 2 * δ ≤ ‖euc4SndCLM z‖ ^ 2) :
      Θ_low.toEquiv z = z ∧ Θ_low.toEquiv.symm z = z := by
    have h12 : Φ₁ z = z ∧ Φ₁.symm z = z ∧ Φ₂ z = z ∧ Φ₂.symm z = z := by
      rcases hz with h0 | h1 | hs | hs
      · have h20 : χ₂ z = 0 := by
          have hP0 : swV3BGlue04Bump1D (1 / 128 - 1 / 1024) (1 / 128 + 1 / 1024) (1 / 512) (z 0) = 0 :=
            swV3BGlue04Bump1D_eq_zero (by norm_num) (by rcases le_abs.mp h0 with h | h <;> [right; left] <;> linarith)
          have hM0 : swV3BGlue04Bump1D (-(1 / 128) - 1 / 1024) (-(1 / 128) + 1 / 1024) (1 / 512) (z 0) = 0 :=
            swV3BGlue04Bump1D_eq_zero (by norm_num) (by rcases le_abs.mp h0 with h | h <;> [right; left] <;> linarith)
          dsimp only [χ₂]; rw [hP0, hM0]; ring
        exact ⟨(hΦ1_fix z (Or.inr h0)).1, (hΦ1_fix z (Or.inr h0)).2, (hΦ2_fix z (Or.inl h20)).1, (hΦ2_fix z (Or.inl h20)).2⟩
      · have h10 : χ₁ z = 0 := by
          have hL0 : swV3BGlue04Bump1D (-L - 1 / 256) (-L + 1 / 256) (1 / 128) (z 1) = 0 :=
            swV3BGlue04Bump1D_eq_zero (by norm_num) (by rcases le_abs.mp h1 with h | h <;> [right; left] <;> linarith)
          have hR0 : swV3BGlue04Bump1D (L - 1 / 256) (L + 1 / 256) (1 / 128) (z 1) = 0 :=
            swV3BGlue04Bump1D_eq_zero (by norm_num) (by rcases le_abs.mp h1 with h | h <;> [right; left] <;> linarith)
          dsimp only [χ₁]; rw [hL0, hR0]; ring
        exact ⟨(hΦ1_fix z (Or.inl h10)).1, (hΦ1_fix z (Or.inl h10)).2, (hΦ2_fix z (Or.inr h1)).1, (hΦ2_fix z (Or.inr h1)).2⟩
      · have hr0 : χ_r z = 0 := hχr_zero (Or.inl hs)
        exact ⟨(hΦ1_fix z (Or.inl (by simp [χ₁, hr0]))).1, (hΦ1_fix z (Or.inl (by simp [χ₁, hr0]))).2,
          (hΦ2_fix z (Or.inl (by simp [χ₂, hr0]))).1, (hΦ2_fix z (Or.inl (by simp [χ₂, hr0]))).2⟩
      · have hr0 : χ_r z = 0 := hχr_zero (Or.inr hs)
        exact ⟨(hΦ1_fix z (Or.inl (by simp [χ₁, hr0]))).1, (hΦ1_fix z (Or.inl (by simp [χ₁, hr0]))).2,
          (hΦ2_fix z (Or.inl (by simp [χ₂, hr0]))).1, (hΦ2_fix z (Or.inl (by simp [χ₂, hr0]))).2⟩
    exact ⟨by change Φ₁ (Φ₂ (Φ₁ z)) = z; rw [h12.1, h12.2.2.1, h12.1],
      by change Φ₁.symm (Φ₂.symm (Φ₁.symm z)) = z; rw [h12.2.1, h12.2.2.2, h12.2.1]⟩
  let Θ : SmoothEucDiffeo 4 := R_down.trans (Θ_low.trans R_down.symm)
  have hΘ_eq_id_of_low (z : Euc4) (h : Θ_low.toEquiv (R_down.toEquiv z) = R_down.toEquiv z) :
      Θ.toEquiv z = z ∧ Θ.toEquiv.symm z = z := by
    have h1 : Θ.toEquiv z = z := by
      change R_down.toEquiv.symm (Θ_low.toEquiv (R_down.toEquiv z)) = z
      rw [h]; exact R_down.toEquiv.symm_apply_apply z
    exact ⟨h1, by have := Θ.toEquiv.symm_apply_apply z; rwa [h1] at this⟩
  have hΘ_id (z : Euc4) (hz : 1 / 16 ≤ |z 0| ∨ L + 1 / 32 ≤ |z 1| ∨
      ‖euc4SndCLM z‖ ^ 2 ≤ s_lo ∨ s_hi ≤ ‖euc4SndCLM z‖ ^ 2) :
      Θ.toEquiv z = z ∧ Θ.toEquiv.symm z = z := by
    apply hΘ_eq_id_of_low; apply (hLow_id (R_down.toEquiv z) _).1
    rcases hz with h0 | h1 | hs | hs
    · exact Or.inl (by rw [(hRd01 z).1]; exact h0)
    · exact Or.inr (Or.inl (by rw [(hRd01 z).2]; exact h1))
    · rw [(hRd_id z (Or.inr (Or.inr (Or.inr (Or.inl hs))))).1]; exact Or.inr (Or.inr (Or.inl hs))
    · rw [(hRd_id z (Or.inr (Or.inr (Or.inr (Or.inr hs))))).1]
      exact Or.inr (Or.inr (Or.inr (by dsimp only [s_hi, s_lo] at hs; linarith)))
  have hΘ_mid_id (z : Euc4) (hy : |z 1| ≤ L - 5 / 32) (hs : 1 + 2 * δ ≤ ‖euc4SndCLM z‖ ^ 2) :
      Θ.toEquiv z = z ∧ Θ.toEquiv.symm z = z := by
    apply hΘ_eq_id_of_low
    rw [(hRd_id z (Or.inr (Or.inl hy))).1]
    exact (hLow_id z (Or.inr (Or.inr (Or.inr hs)))).1
  refine ⟨Θ, hΘ_id, hΘ_mid_id, ?_, ?_, ?_⟩
  · intro z hne
    have hnot : ¬(1 / 16 ≤ |z 0| ∨ L + 1 / 32 ≤ |z 1| ∨ ‖euc4SndCLM z‖ ^ 2 ≤ s_lo ∨ s_hi ≤ ‖euc4SndCLM z‖ ^ 2) :=
      fun h => hne (hΘ_id z h).1
    push Not at hnot
    have hne_i : Θ.toEquiv.symm (Θ.toEquiv z) ≠ Θ.toEquiv z := by
      rw [Θ.toEquiv.symm_apply_apply]; exact hne.symm
    have hnot_w : ¬(1 / 16 ≤ |(Θ.toEquiv z) 0| ∨ L + 1 / 32 ≤ |(Θ.toEquiv z) 1| ∨
        ‖euc4SndCLM (Θ.toEquiv z)‖ ^ 2 ≤ s_lo ∨ s_hi ≤ ‖euc4SndCLM (Θ.toEquiv z)‖ ^ 2) :=
      fun h => hne_i (hΘ_id (Θ.toEquiv z) h).2
    push Not at hnot_w
    refine ⟨hnot.1, hnot.2.1, hnot.2.2.1, hnot.2.2.2, hnot_w.1, hnot_w.2.1, hnot_w.2.2.1, hnot_w.2.2.2, fun hmid => ?_⟩
    by_contra hge; push Not at hge
    exact hne_i (hΘ_mid_id (Θ.toEquiv z) hmid hge).2
  · intro z hwy
    by_cases hfix : Θ.toEquiv z = z
    · rw [hfix]; exact ⟨id, id⟩
    · have hnot_w : ¬(1 / 16 ≤ |(Θ.toEquiv z) 0| ∨ L + 1 / 32 ≤ |(Θ.toEquiv z) 1| ∨
          ‖euc4SndCLM (Θ.toEquiv z)‖ ^ 2 ≤ s_lo ∨ s_hi ≤ ‖euc4SndCLM (Θ.toEquiv z)‖ ^ 2) :=
        fun h => hfix (by have := (hΘ_id (Θ.toEquiv z) h).2; rw [Θ.toEquiv.symm_apply_apply] at this; exact this.symm)
      push Not at hnot_w
      have hw_hd : ‖euc4SndCLM (R_down.toEquiv (Θ.toEquiv z))‖ ^ 2 = h_down (‖euc4SndCLM (Θ.toEquiv z)‖ ^ 2) :=
        hRd_end (Θ.toEquiv z) hnot_w.1.le hwy hnot_w.2.1.le
      have hsq_eq : h_down (‖euc4SndCLM (Θ.toEquiv z)‖ ^ 2) = ‖euc4SndCLM (R_down.toEquiv z)‖ ^ 2 := by
        rw [← hw_hd]; change ‖euc4SndCLM (R_down.toEquiv (R_down.toEquiv.symm (Θ_low.toEquiv (R_down.toEquiv z))))‖ ^ 2 = _
        rw [R_down.toEquiv.apply_symm_apply, hLow_sndSq]
      have hhd_le : h_down ((17 / 16 : ℝ) ^ 2) ≤ 1 + δ := (hhd_comp _ ⟨le_rfl, by norm_num⟩).2
      constructor
      · intro hge
        have hsq : (17 / 16 : ℝ) ^ 2 ≤ ‖euc4SndCLM z‖ ^ 2 := by nlinarith [norm_nonneg (euc4SndCLM z)]
        have h1 : h_down ((17 / 16 : ℝ) ^ 2) ≤ h_down (‖euc4SndCLM (Θ.toEquiv z)‖ ^ 2) := by
          rw [hsq_eq]; exact (le_min (by linarith) (hhd_mono.monotone hsq)).trans (hRd_min z)
        have h2 : (17 / 16 : ℝ) ^ 2 ≤ ‖euc4SndCLM (Θ.toEquiv z)‖ ^ 2 := hhd_mono.le_iff_le.mp h1
        nlinarith [norm_nonneg (euc4SndCLM (Θ.toEquiv z))]
      · intro hgt
        have hsq : (17 / 16 : ℝ) ^ 2 < ‖euc4SndCLM z‖ ^ 2 := by nlinarith [norm_nonneg (euc4SndCLM z)]
        have h1 : h_down ((17 / 16 : ℝ) ^ 2) < h_down (‖euc4SndCLM (Θ.toEquiv z)‖ ^ 2) := by
          rw [hsq_eq]; exact (lt_min (by linarith) (hhd_mono hsq)).trans_le (hRd_min z)
        have h2 : (17 / 16 : ℝ) ^ 2 < ‖euc4SndCLM (Θ.toEquiv z)‖ ^ 2 := hhd_mono.lt_iff_lt.mp h1
        nlinarith [norm_nonneg (euc4SndCLM (Θ.toEquiv z))]
  · intro s₁ t w₂ w₃ hs1 ht hlo hhi
    have hsq_in : w₂ ^ 2 + w₃ ^ 2 ∈ Icc ((17 / 16 : ℝ) ^ 2) (((17 / 16 : ℝ) * (1 + 1 / 512)) ^ 2) := by
      have h1 := swA0B6_snd_norm_sq (WithLp.toLp 2 ![s₁, -L + t, w₂, w₃])
      change ‖euc4SndCLM (WithLp.toLp 2 ![s₁, -L + t, w₂, w₃])‖ ^ 2 = w₂ ^ 2 + w₃ ^ 2 at h1
      exact ⟨by nlinarith [norm_nonneg (euc4SndCLM (WithLp.toLp 2 ![s₁, -L + t, w₂, w₃]))],
        by nlinarith [norm_nonneg (euc4SndCLM (WithLp.toLp 2 ![s₁, -L + t, w₂, w₃]))]⟩
    have hsq_gt : s_lo < w₂ ^ 2 + w₃ ^ 2 := lt_of_lt_of_le (by dsimp only [s_lo]; linarith) hsq_in.1
    have hhd_in := hhd_comp (w₂ ^ 2 + w₃ ^ 2) hsq_in
    have hLyM : L - 1 / 8 ≤ |-L + t| ∧ |-L + t| ≤ L + 1 / 32 := by
      rw [abs_of_neg (by linarith [(abs_le.mp ht).2])]; exact ⟨by linarith [(abs_le.mp ht).2], by linarith [(abs_le.mp ht).1]⟩
    have hLyP : L - 1 / 8 ≤ |L + t| ∧ |L + t| ≤ L + 1 / 32 := by
      rw [abs_of_pos (by linarith [(abs_le.mp ht).1])]; exact ⟨by linarith [(abs_le.mp ht).1], by linarith [(abs_le.mp ht).2]⟩
    obtain ⟨μM, hμM0, hRM, hμM2⟩ := hRd_ray s₁ (-L + t) w₂ w₃ (hs1.trans (by norm_num)) hLyM.1 hLyM.2 (by rwa [swA0B6_snd_norm_sq])
    obtain ⟨μP, hμP0, hRP, hμP2⟩ := hRd_ray s₁ (L + t) w₂ w₃ (hs1.trans (by norm_num)) hLyP.1 hLyP.2 (by rwa [swA0B6_snd_norm_sq])
    have hμ_eq : μM = μP := by nlinarith [hμM0, hμP0, hμM2, hμP2]
    subst hμ_eq
    have hμ_snd (x y : ℝ) : ‖euc4SndCLM (WithLp.toLp 2 ![x, y, μM * w₂, μM * w₃])‖ ^ 2 = h_down (w₂ ^ 2 + w₃ ^ 2) := by
      rw [swA0B6_snd_norm_sq]; change (μM * w₂) ^ 2 + (μM * w₃) ^ 2 = _
      rw [show (μM * w₂) ^ 2 + (μM * w₃) ^ 2 = μM ^ 2 * (w₂ ^ 2 + w₃ ^ 2) by ring, hμM2, div_mul_cancel₀ _ (by linarith [hsq_in.1])]
    have hSwap_low (sgn : Bool) :
        Θ_low.toEquiv (WithLp.toLp 2 ![s₁, (if sgn then -L else L) + t, μM * w₂, μM * w₃]) =
          WithLp.toLp 2 ![s₁, (if sgn then L else -L) + t, μM * w₂, μM * w₃] := by
      let y0 : ℝ := (if sgn then -L else L) + t
      let y1 : ℝ := (if sgn then L else -L) + t
      let d0 : ℝ := if sgn then 1 / 128 else -(1 / 128)
      let p0 : Euc4 := WithLp.toLp 2 ![s₁, y0, μM * w₂, μM * w₃]
      let p1 : Euc4 := WithLp.toLp 2 ![s₁ + d0, y0, μM * w₂, μM * w₃]
      let p2 : Euc4 := WithLp.toLp 2 ![s₁ + d0, y1, μM * w₂, μM * w₃]
      let p3 : Euc4 := WithLp.toLp 2 ![s₁, y1, μM * w₂, μM * w₃]
      have hχr0 : χ_r p0 = 1 := hχr_one (by rw [hμ_snd]; exact hhd_in.1) (by rw [hμ_snd]; exact hhd_in.2)
      have hχr1 : χ_r p1 = 1 := hχr_one (by rw [hμ_snd]; exact hhd_in.1) (by rw [hμ_snd]; exact hhd_in.2)
      have hχr2 : χ_r p2 = 1 := hχr_one (by rw [hμ_snd]; exact hhd_in.1) (by rw [hμ_snd]; exact hhd_in.2)
      have hχ1_p0 : χ₁ p0 = if sgn then 1 else -1 := by
        dsimp only [χ₁]; rw [hχr0, one_mul]; cases sgn <;> simp only [p0, y0, Bool.false_eq_true, ↓reduceIte, Matrix.cons_val_one, Matrix.cons_val_zero]
        · rw [swV3BGlue04Bump1D_eq_zero (by norm_num) (Or.inr (by linarith [(abs_le.mp ht).1])),
            swV3BGlue04Bump1D_eq_one (by norm_num) (by linarith [(abs_le.mp ht).1]) (by linarith [(abs_le.mp ht).2])]; norm_num
        · rw [swV3BGlue04Bump1D_eq_one (by norm_num) (by linarith [(abs_le.mp ht).1]) (by linarith [(abs_le.mp ht).2]),
            swV3BGlue04Bump1D_eq_zero (by norm_num) (Or.inl (by linarith [(abs_le.mp ht).2]))]; norm_num
      have hχ2_p1 : χ₂ p1 = if sgn then 1 else -1 := by
        dsimp only [χ₂]; rw [hχr1, one_mul]; cases sgn <;> simp only [p1, d0, Bool.false_eq_true, ↓reduceIte, Matrix.cons_val_zero]
        · rw [swV3BGlue04Bump1D_eq_zero (by norm_num) (Or.inl (by linarith [(abs_le.mp hs1).2])),
            swV3BGlue04Bump1D_eq_one (by norm_num) (by linarith [(abs_le.mp hs1).1]) (by linarith [(abs_le.mp hs1).2])]; norm_num
        · rw [swV3BGlue04Bump1D_eq_one (by norm_num) (by linarith [(abs_le.mp hs1).1]) (by linarith [(abs_le.mp hs1).2]),
            swV3BGlue04Bump1D_eq_zero (by norm_num) (Or.inr (by linarith [(abs_le.mp hs1).1]))]; norm_num
      have hχ1_p2 : χ₁ p2 = if sgn then -1 else 1 := by
        dsimp only [χ₁]; rw [hχr2, one_mul]; cases sgn <;> simp only [p2, y1, Bool.false_eq_true, ↓reduceIte, Matrix.cons_val_one, Matrix.cons_val_zero]
        · rw [swV3BGlue04Bump1D_eq_one (by norm_num) (by linarith [(abs_le.mp ht).1]) (by linarith [(abs_le.mp ht).2]),
            swV3BGlue04Bump1D_eq_zero (by norm_num) (Or.inl (by linarith [(abs_le.mp ht).2]))]; norm_num
        · rw [swV3BGlue04Bump1D_eq_zero (by norm_num) (Or.inr (by linarith [(abs_le.mp ht).1])),
            swV3BGlue04Bump1D_eq_one (by norm_num) (by linarith [(abs_le.mp ht).1]) (by linarith [(abs_le.mp ht).2])]; norm_num
      have hstep1 : Φ₁ p0 = p1 := by
        have h := hΦ1_lin p0 (by change |s₁| ≤ _; linarith) (by
          change |s₁ + (1 / 128 : ℝ) * χ₁ p0| ≤ 1 / 32; rw [hχ1_p0]; cases sgn <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> rw [abs_le] <;> constructor <;> linarith [(abs_le.mp hs1).1, (abs_le.mp hs1).2])
        rw [h, hχ1_p0]; ext k; fin_cases k <;> cases sgn <;> simp [p0, p1, d0, EuclideanSpace.single]
      have hstep2 : Φ₂ p1 = p2 := by
        have h := hΦ2_lin p1 (by
          change |y0| ≤ L + 1 / 256; cases sgn <;> simp only [y0, Bool.false_eq_true, ↓reduceIte] <;>
            rw [abs_le] <;> constructor <;> linarith [(abs_le.mp ht).1, (abs_le.mp ht).2])
          (by
          change |y0 + 2 * L * χ₂ p1| ≤ L + 1 / 256; rw [hχ2_p1]; cases sgn <;> simp only [y0, Bool.false_eq_true, ↓reduceIte] <;>
            rw [abs_le] <;> constructor <;> linarith [(abs_le.mp ht).1, (abs_le.mp ht).2])
        rw [h, hχ2_p1]; ext k; fin_cases k <;> cases sgn <;> simp [p1, p2, y0, y1, EuclideanSpace.single] <;> ring
      have hstep3 : Φ₁ p2 = p3 := by
        have h := hΦ1_lin p2 (by
          change |s₁ + d0| ≤ 1 / 32; cases sgn <;> simp only [d0, Bool.false_eq_true, ↓reduceIte] <;>
            rw [abs_le] <;> constructor <;> linarith [(abs_le.mp hs1).1, (abs_le.mp hs1).2])
          (by
          change |s₁ + d0 + (1 / 128 : ℝ) * χ₁ p2| ≤ 1 / 32; rw [hχ1_p2]; cases sgn <;> simp only [d0, Bool.false_eq_true, ↓reduceIte] <;>
            rw [abs_le] <;> constructor <;> linarith [(abs_le.mp hs1).1, (abs_le.mp hs1).2])
        rw [h, hχ1_p2]; ext k; fin_cases k <;> cases sgn <;> simp [p2, p3, d0, EuclideanSpace.single]
      change Φ₁ (Φ₂ (Φ₁ p0)) = p3; rw [hstep1, hstep2, hstep3]
    constructor
    · change R_down.toEquiv.symm (Θ_low.toEquiv (R_down.toEquiv (WithLp.toLp 2 ![s₁, -L + t, w₂, w₃]))) = _
      rw [hRM, show Θ_low.toEquiv (WithLp.toLp 2 ![s₁, -L + t, μM * w₂, μM * w₃]) = WithLp.toLp 2 ![s₁, L + t, μM * w₂, μM * w₃] from hSwap_low true, ← hRP]
      exact R_down.toEquiv.symm_apply_apply _
    · change R_down.toEquiv.symm (Θ_low.toEquiv (R_down.toEquiv (WithLp.toLp 2 ![s₁, L + t, w₂, w₃]))) = _
      rw [hRP, show Θ_low.toEquiv (WithLp.toLp 2 ![s₁, L + t, μM * w₂, μM * w₃]) = WithLp.toLp 2 ![s₁, -L + t, μM * w₂, μM * w₃] from hSwap_low false, ← hRM]
      exact R_down.toEquiv.symm_apply_apply _

end BackSwapEuc4

#print axioms Poincare4DModern.Core.swFinalGroupA0B6A_curved_backSwap_euc4
