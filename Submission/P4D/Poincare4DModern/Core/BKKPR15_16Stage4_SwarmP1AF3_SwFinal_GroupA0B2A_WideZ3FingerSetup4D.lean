/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_SwMultiGlue_05A_UnshearedModel2HitFinger4D

set_option maxSynthPendingDepth 3

noncomputable section


/-!
# Endgame Group A0B2A: Wide-`z₃` (`[19/16, 5/4]` Fade) Model 2-Hit Finger Setup (`SwFinal_GroupA0B2A`)
(`BKKPR15_16Stage4_SwarmP1AF3_SwFinal_GroupA0B2A_WideZ3FingerSetup4D`)

Builds the 6 elementary diffeomorphisms `(σ, Φ_st, τp0, τn0, ψ_uPos, ψ_uNeg)` with `χ₁`'s `z₃`-fade
widened to `[19/16, 5/4]`, plus their smoothness, support, and flank invariance lemmas.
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

section WideZ3FingerSetup

def swA0B2Chi1 (z : Euc4) : ℝ :=
  swBBPushPlateau1D (1 / 16) (1 / 8) (z 0) * swBBPushS2Bump (1 / 72) (z 1) *
    swBBPushPlateau1D (19 / 16) (5 / 4) (z 3)

def swA0B2FlCut (s : ℝ) : ℝ :=
  swBBPushPlateau1D (35 / 288) (1 / 8) (s - 1 / 2) + swBBPushPlateau1D (35 / 288) (1 / 8) (s + 1 / 2)

def swA0B2Beta2 (z : Euc4) : ℝ :=
  swBBPushPlateau1D (1 / 16) (1 / 8) (z 0) * swA0B2FlCut (z 1) * swBBPushPlateau1D (9 / 8) (73 / 64) (z 2)

def swA0B2ChiP0 (z : Euc4) : ℝ :=
  swBBPushPlateau1D (1 / 16) (1 / 8) (z 0) * swBBPushPlateau1D (35 / 32) (73 / 64) (z 2) *
    swBBPushPlateau1D (9 / 8) (19 / 16) (z 3) * (z 2 / (73 / 64))

def swA0B2MkUChi (s₀ : ℝ) (z : Euc4) : ℝ :=
  swBBPushPlateau1D (1 / 16) (1 / 8) (z 0) * swBBPushPlateau1D (1 / 8192) (1 / 4096) (z 1 - s₀) *
    swBBPushPlateau1D (9 / 8) (19 / 16) (z 3) * (4096 * (z 1 - s₀))

def swA0B2MkShift (c : ℝ) : Euc4 ≃ₜ Euc4 where
  toFun := fun z => z + c • EuclideanSpace.single (1 : Fin 4) (1 : ℝ)
  invFun := fun z => z - c • EuclideanSpace.single (1 : Fin 4) (1 : ℝ)
  left_inv := fun z => by simp
  right_inv := fun z => by simp
  continuous_toFun := continuous_id.add continuous_const
  continuous_invFun := continuous_id.sub continuous_const

lemma swA0B2Chi1_bounds (z : Euc4) : 0 ≤ swA0B2Chi1 z ∧ swA0B2Chi1 z ≤ 1 := by
  have h0 := swBBPushPlateau1D_bounds (1 / 16) (1 / 8) (z 0)
  have h1 := swBBPushS2Bump_bounds (by norm_num : (0 : ℝ) < 1 / 72) (by norm_num) (z 1)
  have h3 := swBBPushPlateau1D_bounds (19 / 16) (5 / 4) (z 3)
  exact ⟨mul_nonneg (mul_nonneg h0.1 h1.1) h3.1,
    (mul_le_mul (mul_le_mul h0.2 h1.2 h1.1 zero_le_one) h3.2 h3.1 (by norm_num)).trans_eq (by norm_num)⟩

lemma swA0B2MkUChi_abs_le (s₀ : ℝ) (z : Euc4) : |swA0B2MkUChi s₀ z| ≤ 1 := by
  by_cases h1 : 1 / 4096 ≤ |z 1 - s₀|
  · dsimp only [swA0B2MkUChi]
    rw [swBBPushPlateau1D_zero_of_ge (by norm_num : (0 : ℝ) ≤ 1 / 8192) (by norm_num) h1]; norm_num
  · push Not at h1
    have h0 := swBBPushPlateau1D_bounds (1 / 16) (1 / 8) (z 0)
    have ha := swBBPushPlateau1D_bounds (1 / 8192) (1 / 4096) (z 1 - s₀)
    have h3 := swBBPushPlateau1D_bounds (9 / 8) (19 / 16) (z 3)
    have hmul : |4096 * (z 1 - s₀)| ≤ 1 := by rw [abs_mul, abs_of_pos (by norm_num)]; linarith
    dsimp only [swA0B2MkUChi]; rw [abs_mul, abs_of_nonneg (mul_nonneg (mul_nonneg h0.1 ha.1) h3.1)]
    exact (mul_le_mul ((mul_le_mul (mul_le_mul h0.2 ha.2 ha.1 zero_le_one) h3.2 h3.1 (by norm_num)).trans_eq
      (by norm_num)) hmul (abs_nonneg _) zero_le_one).trans_eq (by norm_num)

lemma swA0B2_unshear_preserves_gt
    {ψ : Euc4 ≃ₜ Euc4} {χ : Euc4 → ℝ} {sh : ℝ}
    (hoth : ∀ (z : Euc4) (k : Fin 4), k ≠ 2 → ψ z k = z k)
    (hχ_indep : ∀ (z : Euc4) (t : ℝ), χ (z + t • EuclideanSpace.single (2 : Fin 4) (1 : ℝ)) = χ z)
    (hχ_bd : ∀ z : Euc4, |χ z| ≤ 1) (hsh : |sh| ≤ 9 / 4096)
    (hlin : ∀ z : Euc4, |z 2| ≤ 137 / 128 → |z 2 + sh * χ z| ≤ 137 / 128 →
      ψ z = z + (sh * χ z) • EuclideanSpace.single (2 : Fin 4) (1 : ℝ))
    (z : Euc4) (hbig : (35 / 32 : ℝ) ^ 2 < (z 2) ^ 2 + (z 3) ^ 2) :
    (17 / 16 : ℝ) ^ 2 < (ψ z 2) ^ 2 + (ψ z 3) ^ 2 := by
  have hshχ : |sh * χ z| ≤ 9 / 4096 := by
    rw [abs_mul]; exact (mul_le_of_le_one_right (abs_nonneg sh) (hχ_bd z)).trans hsh
  have h3 : ψ z 3 = z 3 := hoth z 3 (by decide)
  by_cases hA : |z 2| ≤ 137 / 128 ∧ |z 2 + sh * χ z| ≤ 137 / 128
  · have h2 : ψ z 2 = z 2 + sh * χ z := by rw [hlin z hA.1 hA.2]; simp [EuclideanSpace.single]
    rw [h2, h3]
    have hcross : |(2 * z 2) * (sh * χ z)| ≤ 2 * (137 / 128) * (9 / 4096) := by
      rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
      nlinarith [abs_nonneg (z 2), abs_nonneg (sh * χ z), hA.1]
    nlinarith [(abs_le.mp hcross).1, sq_nonneg (sh * χ z)]
  · have hgt : (17 / 16 : ℝ) < |ψ z 2| := by
      by_contra hle; push Not at hle
      let w : Euc4 := z + (ψ z 2 - sh * χ z - z 2) • EuclideanSpace.single (2 : Fin 4) (1 : ℝ)
      have hwχ : χ w = χ z := hχ_indep z _
      have hw2 : w 2 = ψ z 2 - sh * χ z := by simp [w, EuclideanSpace.single]
      have hw2_le : |w 2| ≤ 137 / 128 := by rw [hw2]; have := abs_sub (ψ z 2) (sh * χ z); linarith
      have hw2_sh : |w 2 + sh * χ w| ≤ 137 / 128 := by rw [hwχ, hw2, sub_add_cancel]; linarith
      have hψw : ψ w = ψ z := by
        rw [hlin w hw2_le hw2_sh, hwχ]; ext k
        by_cases hk : k = 2
        · subst hk; simp [w, EuclideanSpace.single]
        · rw [hoth z k hk]; simp [w, EuclideanSpace.single, hk]
      have hz2_eq : z 2 = ψ z 2 - sh * χ z := by
        calc z 2 = w 2 := by rw [ψ.injective hψw]
          _ = ψ z 2 - sh * χ z := hw2
      exact hA ⟨by rw [hz2_eq]; have := abs_sub (ψ z 2) (sh * χ z); linarith,
        by rw [hz2_eq, sub_add_cancel]; linarith⟩
    rw [h3]
    have hsq : (17 / 16 : ℝ) ^ 2 < (ψ z 2) ^ 2 := by rw [← sq_abs (ψ z 2)]; nlinarith [abs_nonneg (ψ z 2)]
    nlinarith [sq_nonneg (z 3)]

/-- Bundled 6-factor wide-`z₃` model 2-hit finger data. -/
structure SwFinalGroupA0BWideZ3Core where
  σ : Euc4 ≃ₜ Euc4
  Φ_st : Euc4 ≃ₜ Euc4
  τp0 : Euc4 ≃ₜ Euc4
  τn0 : Euc4 ≃ₜ Euc4
  ψ_uPos : Euc4 ≃ₜ Euc4
  ψ_uNeg : Euc4 ≃ₜ Euc4
  hσ_oth : ∀ (z : Euc4) (k : Fin 4), k ≠ 2 → σ z k = z k
  hσ_fix : ∀ z : Euc4, swA0B2Chi1 z = 0 ∨ (73 / 64 : ℝ) ≤ |z 2| → σ z = z ∧ σ.symm z = z
  hσ_lin : ∀ z : Euc4, |z 2| ≤ 145 / 128 → |z 2 + -(9 / 4 : ℝ) * swA0B2Chi1 z| ≤ 145 / 128 →
    σ z = z + (-(9 / 4 : ℝ) * swA0B2Chi1 z) • EuclideanSpace.single (2 : Fin 4) (1 : ℝ)
  hst_oth : ∀ (z : Euc4) (k : Fin 4), k ≠ 3 → Φ_st z k = z k
  hst_fix : ∀ z : Euc4, swA0B2Beta2 z = 0 ∨ (19 / 16 : ℝ) ≤ |z 3| → Φ_st z = z ∧ Φ_st.symm z = z
  hst_lin : ∀ z : Euc4, swA0B2Beta2 z = 1 → |z 3| ≤ (1 / 9 : ℝ) * (9 / 8) →
    Φ_st z = z + (((1 / 9 : ℝ)⁻¹ - 1) * z 3) • EuclideanSpace.single (3 : Fin 4) (1 : ℝ)
  hτp0_oth : ∀ (z : Euc4) (k : Fin 4), k ≠ 1 → τp0 z k = z k
  hτp0_fix : ∀ z : Euc4, swA0B2ChiP0 z = 0 ∨ (1 / 8 : ℝ) ≤ |z 1| → τp0 z = z ∧ τp0.symm z = z
  hτp0_lin : ∀ z : Euc4, |z 1| ≤ 35 / 288 → |z 1 + -(73 / 576 : ℝ) * swA0B2ChiP0 z| ≤ 35 / 288 →
    τp0 z = z + (-(73 / 576 : ℝ) * swA0B2ChiP0 z) • EuclideanSpace.single (1 : Fin 4) (1 : ℝ)
  hτn0_oth : ∀ (z : Euc4) (k : Fin 4), k ≠ 1 → τn0 z k = z k
  hτn0_fix : ∀ z : Euc4, swA0B2ChiP0 z = 0 ∨ (1 / 8 : ℝ) ≤ |z 1| → τn0 z = z ∧ τn0.symm z = z
  hτn0_lin : ∀ z : Euc4, |z 1| ≤ 35 / 288 → |z 1 + (73 / 576 : ℝ) * swA0B2ChiP0 z| ≤ 35 / 288 →
    τn0 z = z + ((73 / 576 : ℝ) * swA0B2ChiP0 z) • EuclideanSpace.single (1 : Fin 4) (1 : ℝ)
  huP_oth : ∀ (z : Euc4) (k : Fin 4), k ≠ 2 → ψ_uPos z k = z k
  huP_fix : ∀ z : Euc4, swA0B2MkUChi (1 / 2) z = 0 ∨ (35 / 32 : ℝ) ≤ |z 2| → ψ_uPos z = z ∧ ψ_uPos.symm z = z
  huP_lin : ∀ z : Euc4, |z 2| ≤ 137 / 128 → |z 2 + (9 / 4096 : ℝ) * swA0B2MkUChi (1 / 2) z| ≤ 137 / 128 →
    ψ_uPos z = z + ((9 / 4096 : ℝ) * swA0B2MkUChi (1 / 2) z) • EuclideanSpace.single (2 : Fin 4) (1 : ℝ)
  huN_oth : ∀ (z : Euc4) (k : Fin 4), k ≠ 2 → ψ_uNeg z k = z k
  huN_fix : ∀ z : Euc4, swA0B2MkUChi (-(1 / 2)) z = 0 ∨ (35 / 32 : ℝ) ≤ |z 2| → ψ_uNeg z = z ∧ ψ_uNeg.symm z = z
  huN_lin : ∀ z : Euc4, |z 2| ≤ 137 / 128 → |z 2 + -(9 / 4096 : ℝ) * swA0B2MkUChi (-(1 / 2)) z| ≤ 137 / 128 →
    ψ_uNeg z = z + (-(9 / 4096 : ℝ) * swA0B2MkUChi (-(1 / 2)) z) • EuclideanSpace.single (2 : Fin 4) (1 : ℝ)
  hΦ_cd : ContDiff ℝ ∞ (((((σ.trans Φ_st).trans (((swA0B2MkShift (-(1 / 2))).trans τp0).trans (swA0B2MkShift (-(1 / 2))).symm)).trans
    (((swA0B2MkShift (1 / 2)).trans τn0).trans (swA0B2MkShift (1 / 2)).symm)).trans ψ_uPos).trans ψ_uNeg)
  hΦ_symm : ContDiff ℝ ∞ (((((σ.trans Φ_st).trans (((swA0B2MkShift (-(1 / 2))).trans τp0).trans (swA0B2MkShift (-(1 / 2))).symm)).trans
    (((swA0B2MkShift (1 / 2)).trans τn0).trans (swA0B2MkShift (1 / 2)).symm)).trans ψ_uPos).trans ψ_uNeg).symm

def SwFinalGroupA0BWideZ3Core.τ_pos (C : SwFinalGroupA0BWideZ3Core) : Euc4 ≃ₜ Euc4 :=
  ((swA0B2MkShift (-(1 / 2))).trans C.τp0).trans (swA0B2MkShift (-(1 / 2))).symm

def SwFinalGroupA0BWideZ3Core.τ_neg (C : SwFinalGroupA0BWideZ3Core) : Euc4 ≃ₜ Euc4 :=
  ((swA0B2MkShift (1 / 2)).trans C.τn0).trans (swA0B2MkShift (1 / 2)).symm

def SwFinalGroupA0BWideZ3Core.Φ_pre (C : SwFinalGroupA0BWideZ3Core) : Euc4 ≃ₜ Euc4 :=
  ((C.σ.trans C.Φ_st).trans C.τ_pos).trans C.τ_neg

def SwFinalGroupA0BWideZ3Core.Φ (C : SwFinalGroupA0BWideZ3Core) : Euc4 ≃ₜ Euc4 :=
  (C.Φ_pre.trans C.ψ_uPos).trans C.ψ_uNeg

theorem swFinalGroupA0B2A_exists_core : Nonempty SwFinalGroupA0BWideZ3Core := by
  have hproj (k : Fin 4) : ContDiff ℝ ∞ (fun z : Euc4 => z k) := (EuclideanSpace.proj (𝕜 := ℝ) k).contDiff
  have hχ₁_cd : ContDiff ℝ ∞ swA0B2Chi1 :=
    (((swBBPushPlateau1D_contDiff _ _).comp (hproj 0)).mul
      ((swBBPushS2Bump_contDiff _).comp (hproj 1))).mul ((swBBPushPlateau1D_contDiff _ _).comp (hproj 3))
  have hχ₁_bd (z : Euc4) : |swA0B2Chi1 z| ≤ 1 := by
    rw [abs_of_nonneg (swA0B2Chi1_bounds z).1]; exact (swA0B2Chi1_bounds z).2
  obtain ⟨σ, hσ_cd, hσ_symm, hσ_oth, hσ_fix, hσ_lin⟩ :=
    swBBPush_kStep_coordShift4D 2 hχ₁_cd (fun z t => by simp [swA0B2Chi1, EuclideanSpace.single]) hχ₁_bd
      (a := 145 / 128) (b := 73 / 64) (by norm_num) (by norm_num) (-(9 / 4 : ℝ))
  have hflCut_bd (s : ℝ) : 0 ≤ swA0B2FlCut s ∧ swA0B2FlCut s ≤ 1 := by
    have hp := swBBPushPlateau1D_bounds (35 / 288) (1 / 8) (s - 1 / 2)
    have hn := swBBPushPlateau1D_bounds (35 / 288) (1 / 8) (s + 1 / 2)
    refine ⟨add_nonneg hp.1 hn.1, ?_⟩
    by_cases h : |s - 1 / 2| < 1 / 8
    · have h2 : (1 / 8 : ℝ) ≤ |s + 1 / 2| := by have := (abs_lt.mp h).1; rw [abs_of_pos (by linarith)]; linarith
      dsimp only [swA0B2FlCut]; rw [swBBPushPlateau1D_zero_of_ge (by norm_num : (0 : ℝ) ≤ 35 / 288) (by norm_num) h2, add_zero]; exact hp.2
    · dsimp only [swA0B2FlCut]; rw [swBBPushPlateau1D_zero_of_ge (by norm_num : (0 : ℝ) ≤ 35 / 288) (by norm_num) (not_lt.mp h), zero_add]; exact hn.2
  have hβ₂_cd : ContDiff ℝ ∞ swA0B2Beta2 :=
    (((swBBPushPlateau1D_contDiff _ _).comp (hproj 0)).mul
      (((swBBPushPlateau1D_contDiff _ _).comp ((hproj 1).sub contDiff_const)).add
        ((swBBPushPlateau1D_contDiff _ _).comp ((hproj 1).add contDiff_const)))).mul
      ((swBBPushPlateau1D_contDiff _ _).comp (hproj 2))
  have hβ₂_bd (z : Euc4) : 0 ≤ swA0B2Beta2 z ∧ swA0B2Beta2 z ≤ 1 := by
    have h0 := swBBPushPlateau1D_bounds (1 / 16) (1 / 8) (z 0)
    have h1 := hflCut_bd (z 1)
    have h2 := swBBPushPlateau1D_bounds (9 / 8) (73 / 64) (z 2)
    exact ⟨mul_nonneg (mul_nonneg h0.1 h1.1) h2.1,
      (mul_le_mul (mul_le_mul h0.2 h1.2 h1.1 zero_le_one) h2.2 h2.1 (by norm_num)).trans_eq (by norm_num)⟩
  obtain ⟨Φ_st, hst_cd, hst_symm, hst_oth, hst_fix, hst_lin⟩ :=
    swBBPush_v2Stretch4D hβ₂_cd (fun z t => by simp [swA0B2Beta2, EuclideanSpace.single]) hβ₂_bd
      (lam := 1 / 9) (R_b := 9 / 8) (R_c := 19 / 16) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hχp0_cd : ContDiff ℝ ∞ swA0B2ChiP0 :=
    ((((swBBPushPlateau1D_contDiff _ _).comp (hproj 0)).mul
      ((swBBPushPlateau1D_contDiff _ _).comp (hproj 2))).mul
      ((swBBPushPlateau1D_contDiff _ _).comp (hproj 3))).mul ((hproj 2).div_const _)
  have hχp0_bd (z : Euc4) : |swA0B2ChiP0 z| ≤ 1 := by
    by_cases h2 : 73 / 64 ≤ |z 2|
    · simp [swA0B2ChiP0, swBBPushPlateau1D_zero_of_ge (by norm_num : (0 : ℝ) ≤ 35 / 32) (by norm_num) h2]
    · push Not at h2
      have h0 := swBBPushPlateau1D_bounds (1 / 16) (1 / 8) (z 0)
      have h1 := swBBPushPlateau1D_bounds (35 / 32) (73 / 64) (z 2)
      have h3 := swBBPushPlateau1D_bounds (9 / 8) (19 / 16) (z 3)
      have hdiv : |z 2 / (73 / 64)| ≤ 1 := by rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 73 / 64)]; linarith
      dsimp only [swA0B2ChiP0]; rw [abs_mul, abs_of_nonneg (mul_nonneg (mul_nonneg h0.1 h1.1) h3.1)]
      exact (mul_le_mul ((mul_le_mul (mul_le_mul h0.2 h1.2 h1.1 zero_le_one) h3.2 h3.1 (by norm_num)).trans_eq
        (by norm_num)) hdiv (abs_nonneg _) zero_le_one).trans_eq (by norm_num)
  obtain ⟨τp0, hτp0_cd, hτp0_symm, hτp0_oth, hτp0_fix, hτp0_lin⟩ :=
    swBBPush_kStep_coordShift4D 1 hχp0_cd (fun z t => by simp [swA0B2ChiP0, EuclideanSpace.single]) hχp0_bd
      (a := 35 / 288) (b := 1 / 8) (by norm_num) (by norm_num) (-(73 / 576 : ℝ))
  obtain ⟨τn0, hτn0_cd, hτn0_symm, hτn0_oth, hτn0_fix, hτn0_lin⟩ :=
    swBBPush_kStep_coordShift4D 1 hχp0_cd (fun z t => by simp [swA0B2ChiP0, EuclideanSpace.single]) hχp0_bd
      (a := 35 / 288) (b := 1 / 8) (by norm_num) (by norm_num) (73 / 576 : ℝ)
  have hmkUChi_cd (s₀ : ℝ) : ContDiff ℝ ∞ (swA0B2MkUChi s₀) :=
    ((((swBBPushPlateau1D_contDiff _ _).comp (hproj 0)).mul
      ((swBBPushPlateau1D_contDiff _ _).comp ((hproj 1).sub contDiff_const))).mul
      ((swBBPushPlateau1D_contDiff _ _).comp (hproj 3))).mul (contDiff_const.mul ((hproj 1).sub contDiff_const))
  obtain ⟨ψ_uPos, huP_cd, huP_symm, huP_oth, huP_fix, huP_lin⟩ :=
    swBBPush_kStep_coordShift4D 2 (hmkUChi_cd (1 / 2)) (fun z t => by simp [swA0B2MkUChi, EuclideanSpace.single])
      (swA0B2MkUChi_abs_le (1 / 2)) (a := 137 / 128) (b := 35 / 32) (by norm_num) (by norm_num) (9 / 4096 : ℝ)
  obtain ⟨ψ_uNeg, huN_cd, huN_symm, huN_oth, huN_fix, huN_lin⟩ :=
    swBBPush_kStep_coordShift4D 2 (hmkUChi_cd (-(1 / 2))) (fun z t => by simp [swA0B2MkUChi, EuclideanSpace.single])
      (swA0B2MkUChi_abs_le (-(1 / 2))) (a := 137 / 128) (b := 35 / 32) (by norm_num) (by norm_num) (-(9 / 4096 : ℝ))
  have hT_cd (c : ℝ) : ContDiff ℝ ∞ (swA0B2MkShift c) := contDiff_id.add contDiff_const
  have hT_symm (c : ℝ) : ContDiff ℝ ∞ (swA0B2MkShift c).symm := contDiff_id.sub contDiff_const
  have hPre_cd : ContDiff ℝ ∞ (((σ.trans Φ_st).trans (((swA0B2MkShift (-(1 / 2))).trans τp0).trans (swA0B2MkShift (-(1 / 2))).symm)).trans
      (((swA0B2MkShift (1 / 2)).trans τn0).trans (swA0B2MkShift (1 / 2)).symm)) :=
    ((hT_symm _).comp (hτn0_cd.comp (hT_cd _))).comp (((hT_symm _).comp (hτp0_cd.comp (hT_cd _))).comp (hst_cd.comp hσ_cd))
  have hPre_symm : ContDiff ℝ ∞ ((((σ.trans Φ_st).trans (((swA0B2MkShift (-(1 / 2))).trans τp0).trans (swA0B2MkShift (-(1 / 2))).symm)).trans
      (((swA0B2MkShift (1 / 2)).trans τn0).trans (swA0B2MkShift (1 / 2)).symm))).symm :=
    hσ_symm.comp (hst_symm.comp (((hT_symm _).comp (hτp0_symm.comp (hT_cd _))).comp ((hT_symm _).comp (hτn0_symm.comp (hT_cd _)))))
  exact ⟨⟨σ, Φ_st, τp0, τn0, ψ_uPos, ψ_uNeg, hσ_oth, hσ_fix, hσ_lin, hst_oth, hst_fix, hst_lin,
    hτp0_oth, hτp0_fix, hτp0_lin, hτn0_oth, hτn0_fix, hτn0_lin, huP_oth, huP_fix, huP_lin,
    huN_oth, huN_fix, huN_lin, huN_cd.comp (huP_cd.comp hPre_cd), hPre_symm.comp (huP_symm.comp huN_symm)⟩⟩

lemma SwFinalGroupA0BWideZ3Core.hτp_fix (C : SwFinalGroupA0BWideZ3Core) (z : Euc4)
    (hz : 1 / 8 ≤ |z 0| ∨ 1 / 8 ≤ |z 1 - 1 / 2| ∨ 73 / 64 ≤ |z 2| ∨ 19 / 16 ≤ |z 3|) :
    C.τ_pos z = z ∧ C.τ_pos.symm z = z := by
  let T := swA0B2MkShift (-(1 / 2 : ℝ))
  have h0 : (T z) 0 = z 0 := by simp [T, swA0B2MkShift, EuclideanSpace.single]
  have h1 : (T z) 1 = z 1 - 1 / 2 := by simp [T, swA0B2MkShift, EuclideanSpace.single]; ring
  have h2 : (T z) 2 = z 2 := by simp [T, swA0B2MkShift, EuclideanSpace.single]
  have h3 : (T z) 3 = z 3 := by simp [T, swA0B2MkShift, EuclideanSpace.single]
  obtain ⟨ha, hb⟩ := C.hτp0_fix (T z) (by
    rcases hz with h | h | h | h
    · left; dsimp only [swA0B2ChiP0]; rw [h0, swBBPushPlateau1D_zero_of_ge (by norm_num : (0 : ℝ) ≤ 1 / 16) (by norm_num) h]; ring
    · right; rwa [h1]
    · left; dsimp only [swA0B2ChiP0]; rw [h2, swBBPushPlateau1D_zero_of_ge (by norm_num : (0 : ℝ) ≤ 35 / 32) (by norm_num) h]; ring
    · left; dsimp only [swA0B2ChiP0]; rw [h3, swBBPushPlateau1D_zero_of_ge (by norm_num : (0 : ℝ) ≤ 9 / 8) (by norm_num) h]; ring)
  exact ⟨by change T.symm (C.τp0 (T z)) = z; rw [ha, T.symm_apply_apply],
         by change T.symm (C.τp0.symm (T z)) = z; rw [hb, T.symm_apply_apply]⟩

lemma SwFinalGroupA0BWideZ3Core.hτn_fix (C : SwFinalGroupA0BWideZ3Core) (z : Euc4)
    (hz : 1 / 8 ≤ |z 0| ∨ 1 / 8 ≤ |z 1 + 1 / 2| ∨ 73 / 64 ≤ |z 2| ∨ 19 / 16 ≤ |z 3|) :
    C.τ_neg z = z ∧ C.τ_neg.symm z = z := by
  let T := swA0B2MkShift (1 / 2 : ℝ)
  have h0 : (T z) 0 = z 0 := by simp [T, swA0B2MkShift, EuclideanSpace.single]
  have h1 : (T z) 1 = z 1 + 1 / 2 := by simp [T, swA0B2MkShift, EuclideanSpace.single]
  have h2 : (T z) 2 = z 2 := by simp [T, swA0B2MkShift, EuclideanSpace.single]
  have h3 : (T z) 3 = z 3 := by simp [T, swA0B2MkShift, EuclideanSpace.single]
  obtain ⟨ha, hb⟩ := C.hτn0_fix (T z) (by
    rcases hz with h | h | h | h
    · left; dsimp only [swA0B2ChiP0]; rw [h0, swBBPushPlateau1D_zero_of_ge (by norm_num : (0 : ℝ) ≤ 1 / 16) (by norm_num) h]; ring
    · right; rwa [h1]
    · left; dsimp only [swA0B2ChiP0]; rw [h2, swBBPushPlateau1D_zero_of_ge (by norm_num : (0 : ℝ) ≤ 35 / 32) (by norm_num) h]; ring
    · left; dsimp only [swA0B2ChiP0]; rw [h3, swBBPushPlateau1D_zero_of_ge (by norm_num : (0 : ℝ) ≤ 9 / 8) (by norm_num) h]; ring)
  exact ⟨by change T.symm (C.τn0 (T z)) = z; rw [ha, T.symm_apply_apply],
         by change T.symm (C.τn0.symm (T z)) = z; rw [hb, T.symm_apply_apply]⟩

lemma SwFinalGroupA0BWideZ3Core.hτ_keep (C : SwFinalGroupA0BWideZ3Core) (z : Euc4) (k : Fin 4) (hk : k ≠ 1) :
    (C.τ_neg (C.τ_pos z)) k = z k := by
  have h1 (w : Euc4) : (C.τ_pos w) k = w k := by
    change (C.τp0 (swA0B2MkShift (-(1 / 2 : ℝ)) w) - (-(1 / 2 : ℝ)) • EuclideanSpace.single (1 : Fin 4) (1 : ℝ)) k = w k
    rw [PiLp.sub_apply, C.hτp0_oth _ k hk]; simp [swA0B2MkShift, EuclideanSpace.single, hk]
  have h2 (w : Euc4) : (C.τ_neg w) k = w k := by
    change (C.τn0 (swA0B2MkShift (1 / 2 : ℝ) w) - (1 / 2 : ℝ) • EuclideanSpace.single (1 : Fin 4) (1 : ℝ)) k = w k
    rw [PiLp.sub_apply, C.hτn0_oth _ k hk]; simp [swA0B2MkShift, EuclideanSpace.single, hk]
  rw [h2, h1]

lemma SwFinalGroupA0BWideZ3Core.huP_fix' (C : SwFinalGroupA0BWideZ3Core) (z : Euc4)
    (hz : 1 / 8 ≤ |z 0| ∨ 1 / 4096 ≤ |z 1 - 1 / 2| ∨ 35 / 32 ≤ |z 2| ∨ 19 / 16 ≤ |z 3|) :
    C.ψ_uPos z = z ∧ C.ψ_uPos.symm z = z := C.huP_fix z (by
  rcases hz with h | h | h | h
  · left; dsimp only [swA0B2MkUChi]; rw [swBBPushPlateau1D_zero_of_ge (by norm_num : (0 : ℝ) ≤ 1 / 16) (by norm_num) h]; ring
  · left; dsimp only [swA0B2MkUChi]; rw [swBBPushPlateau1D_zero_of_ge (by norm_num : (0 : ℝ) ≤ 1 / 8192) (by norm_num) h]; ring
  · right; exact h
  · left; dsimp only [swA0B2MkUChi]; rw [swBBPushPlateau1D_zero_of_ge (by norm_num : (0 : ℝ) ≤ 9 / 8) (by norm_num) h]; ring)

lemma SwFinalGroupA0BWideZ3Core.huN_fix' (C : SwFinalGroupA0BWideZ3Core) (z : Euc4)
    (hz : 1 / 8 ≤ |z 0| ∨ 1 / 4096 ≤ |z 1 + 1 / 2| ∨ 35 / 32 ≤ |z 2| ∨ 19 / 16 ≤ |z 3|) :
    C.ψ_uNeg z = z ∧ C.ψ_uNeg.symm z = z := C.huN_fix z (by
  rcases hz with h | h | h | h
  · left; dsimp only [swA0B2MkUChi]; rw [swBBPushPlateau1D_zero_of_ge (by norm_num : (0 : ℝ) ≤ 1 / 16) (by norm_num) h]; ring
  · left; dsimp only [swA0B2MkUChi]; rw [show z 1 - -(1 / 2 : ℝ) = z 1 + 1 / 2 by ring,
      swBBPushPlateau1D_zero_of_ge (by norm_num : (0 : ℝ) ≤ 1 / 8192) (by norm_num) h]; ring
  · right; exact h
  · left; dsimp only [swA0B2MkUChi]; rw [swBBPushPlateau1D_zero_of_ge (by norm_num : (0 : ℝ) ≤ 9 / 8) (by norm_num) h]; ring)

lemma SwFinalGroupA0BWideZ3Core.hσ_sheet (C : SwFinalGroupA0BWideZ3Core)
    (s₁ s₂ dv v₂ : ℝ) (hs₁ : |s₁| ≤ 1 / 16) (hdv : |dv| ≤ 1 / 8192) (hv₂ : |v₂| ≤ 19 / 16) :
    C.σ (WithLp.toLp 2 ![s₁, s₂, 9 / 8 + dv, v₂]) =
      WithLp.toLp 2 ![s₁, s₂, (9 / 8 + dv) - (9 / 4 : ℝ) * swBBPushS2Bump (1 / 72) s₂, v₂] := by
  let z0 : Euc4 := WithLp.toLp 2 ![s₁, s₂, 9 / 8 + dv, v₂]
  have hχ : swA0B2Chi1 z0 = swBBPushS2Bump (1 / 72) s₂ := by
    have hp0 := swBBPushPlateau1D_one_of_le (a := 1 / 16) (b := 1 / 8) (by norm_num) (by norm_num) hs₁
    have hp3 := swBBPushPlateau1D_one_of_le (a := 19 / 16) (b := 5 / 4) (by norm_num) (by norm_num) hv₂
    dsimp only [swA0B2Chi1]; rw [show z0 0 = s₁ from rfl, show z0 1 = s₂ from rfl, show z0 3 = v₂ from rfl, hp0, hp3, one_mul, mul_one]
  have hb := swBBPushS2Bump_bounds (by norm_num : (0 : ℝ) < 1 / 72) (by norm_num) s₂
  have hlin := C.hσ_lin z0
    (by change |9 / 8 + dv| ≤ 145 / 128; exact abs_le.mpr ⟨by linarith [(abs_le.mp hdv).1], by linarith [(abs_le.mp hdv).2]⟩)
    (by rw [hχ]; change |9 / 8 + dv + -(9 / 4 : ℝ) * swBBPushS2Bump (1 / 72) s₂| ≤ 145 / 128
        exact abs_le.mpr ⟨by linarith [(abs_le.mp hdv).1, hb.2], by linarith [(abs_le.mp hdv).2, hb.1]⟩)
  rw [hlin, hχ]; ext k; fin_cases k <;> (simp [z0, EuclideanSpace.single]; try ring)

lemma SwFinalGroupA0BWideZ3Core.hΦ_fix (C : SwFinalGroupA0BWideZ3Core) (z : Euc4)
    (hz : 1 / 8 ≤ |z 0| ∨ 5 / 8 ≤ |z 1| ∨ 73 / 64 ≤ |z 2| ∨ 5 / 4 ≤ |z 3|) :
    C.Φ z = z ∧ C.Φ.symm z = z := by
  have h1 := C.hσ_fix z (by
    rcases hz with h | h | h | h
    · left; dsimp only [swA0B2Chi1]; rw [swBBPushPlateau1D_zero_of_ge (by norm_num : (0 : ℝ) ≤ 1 / 16) (by norm_num) h]; ring
    · left; dsimp only [swA0B2Chi1]; rw [swBBPushS2Bump_zero_of_ge (by norm_num : (0 : ℝ) < 1 / 72) (by norm_num) h]; ring
    · right; exact h
    · left; dsimp only [swA0B2Chi1]; rw [swBBPushPlateau1D_zero_of_ge (a := 19 / 16) (b := 5 / 4) (by norm_num) (by norm_num) h]; ring)
  have h2 := C.hst_fix z (by
    rcases hz with h | h | h | h
    · left; dsimp only [swA0B2Beta2]; rw [swBBPushPlateau1D_zero_of_ge (by norm_num : (0 : ℝ) ≤ 1 / 16) (by norm_num) h]; ring
    · left
      have hp : (1 / 8 : ℝ) ≤ |z 1 - 1 / 2| := by rcases le_abs.mp h with h' | h' <;> [rw [abs_of_nonneg (by linarith)]; rw [abs_of_neg (by linarith)]] <;> linarith
      have hn : (1 / 8 : ℝ) ≤ |z 1 + 1 / 2| := by rcases le_abs.mp h with h' | h' <;> [rw [abs_of_nonneg (by linarith)]; rw [abs_of_neg (by linarith)]] <;> linarith
      dsimp only [swA0B2Beta2, swA0B2FlCut]; rw [swBBPushPlateau1D_zero_of_ge (by norm_num : (0 : ℝ) ≤ 35 / 288) (by norm_num) hp,
        swBBPushPlateau1D_zero_of_ge (by norm_num : (0 : ℝ) ≤ 35 / 288) (by norm_num) hn]; ring
    · left; dsimp only [swA0B2Beta2]; rw [swBBPushPlateau1D_zero_of_ge (by norm_num : (0 : ℝ) ≤ 9 / 8) (by norm_num) h]; ring
    · right; linarith)
  have h3 := C.hτp_fix z (by
    rcases hz with h | h | h | h
    · exact Or.inl h
    · refine Or.inr (Or.inl ?_); rcases le_abs.mp h with h' | h' <;> [rw [abs_of_nonneg (by linarith)]; rw [abs_of_neg (by linarith)]] <;> linarith
    · exact Or.inr (Or.inr (Or.inl h))
    · exact Or.inr (Or.inr (Or.inr (by linarith))))
  have h4 := C.hτn_fix z (by
    rcases hz with h | h | h | h
    · exact Or.inl h
    · refine Or.inr (Or.inl ?_); rcases le_abs.mp h with h' | h' <;> [rw [abs_of_nonneg (by linarith)]; rw [abs_of_neg (by linarith)]] <;> linarith
    · exact Or.inr (Or.inr (Or.inl h))
    · exact Or.inr (Or.inr (Or.inr (by linarith))))
  have h5 := C.huP_fix' z (by
    rcases hz with h | h | h | h
    · exact Or.inl h
    · refine Or.inr (Or.inl ?_); rcases le_abs.mp h with h' | h' <;> [rw [abs_of_nonneg (by linarith)]; rw [abs_of_neg (by linarith)]] <;> linarith
    · exact Or.inr (Or.inr (Or.inl (by linarith)))
    · exact Or.inr (Or.inr (Or.inr (by linarith))))
  have h6 := C.huN_fix' z (by
    rcases hz with h | h | h | h
    · exact Or.inl h
    · refine Or.inr (Or.inl ?_); rcases le_abs.mp h with h' | h' <;> [rw [abs_of_nonneg (by linarith)]; rw [abs_of_neg (by linarith)]] <;> linarith
    · exact Or.inr (Or.inr (Or.inl (by linarith)))
    · exact Or.inr (Or.inr (Or.inr (by linarith))))
  exact ⟨by change C.ψ_uNeg (C.ψ_uPos (C.τ_neg (C.τ_pos (C.Φ_st (C.σ z))))) = z; rw [h1.1, h2.1, h3.1, h4.1, h5.1, h6.1],
         by change C.σ.symm (C.Φ_st.symm (C.τ_pos.symm (C.τ_neg.symm (C.ψ_uPos.symm (C.ψ_uNeg.symm z))))) = z
            rw [h6.2, h5.2, h4.2, h3.2, h2.2, h1.2]⟩

lemma SwFinalGroupA0BWideZ3Core.hflP_inv (C : SwFinalGroupA0BWideZ3Core) (z : Euc4) (hz : |z 1 - 1 / 2| < 1 / 8) :
    |C.Φ z 1 - 1 / 2| < 1 / 8 := by
  have h1 : (C.Φ z) 1 = (C.Φ_pre z) 1 := by
    change (C.ψ_uNeg (C.ψ_uPos (C.Φ_pre z))) 1 = _; rw [C.huN_oth _ 1 (by decide), C.huP_oth _ 1 (by decide)]
  rw [h1]; set w := C.Φ_st (C.σ z)
  have hw1 : w 1 = z 1 := (C.hst_oth _ 1 (by decide)).trans (C.hσ_oth z 1 (by decide))
  have hwp : |C.τ_pos w 1 - 1 / 2| < 1 / 8 := by
    by_contra! hge; have hfix := (C.hτp_fix (C.τ_pos w) (Or.inr (Or.inl hge))).2
    rw [C.τ_pos.symm_apply_apply] at hfix; rw [← hfix, hw1] at hge; linarith
  have hwn : (1 / 8 : ℝ) ≤ |C.τ_pos w 1 + 1 / 2| := by have := (abs_lt.mp hwp).1; rw [abs_of_pos (by linarith)]; linarith
  change |C.τ_neg (C.τ_pos w) 1 - 1 / 2| < 1 / 8; rw [(C.hτn_fix _ (Or.inr (Or.inl hwn))).1]; exact hwp

lemma SwFinalGroupA0BWideZ3Core.hflN_inv (C : SwFinalGroupA0BWideZ3Core) (z : Euc4) (hz : |z 1 + 1 / 2| < 1 / 8) :
    |C.Φ z 1 + 1 / 2| < 1 / 8 := by
  have h1 : (C.Φ z) 1 = (C.Φ_pre z) 1 := by
    change (C.ψ_uNeg (C.ψ_uPos (C.Φ_pre z))) 1 = _; rw [C.huN_oth _ 1 (by decide), C.huP_oth _ 1 (by decide)]
  rw [h1]; set w := C.Φ_st (C.σ z)
  have hw1 : w 1 = z 1 := (C.hst_oth _ 1 (by decide)).trans (C.hσ_oth z 1 (by decide))
  have hwp_ge : (1 / 8 : ℝ) ≤ |w 1 - 1 / 2| := by
    have := (abs_lt.mp (hw1.symm ▸ hz)).2; rw [abs_of_neg (by linarith)]; linarith
  change |C.τ_neg (C.τ_pos w) 1 + 1 / 2| < 1 / 8; rw [(C.hτp_fix w (Or.inr (Or.inl hwp_ge))).1]
  by_contra! hge; have hfix := (C.hτn_fix (C.τ_neg w) (Or.inr (Or.inl hge))).2
  rw [C.τ_neg.symm_apply_apply] at hfix; rw [← hfix, hw1] at hge; linarith

end WideZ3FingerSetup

#print axioms Poincare4DModern.Core.swFinalGroupA0B2A_exists_core

end Poincare4DModern.Core
