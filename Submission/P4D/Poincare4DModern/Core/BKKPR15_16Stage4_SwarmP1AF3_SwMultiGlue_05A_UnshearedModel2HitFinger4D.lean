/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_SwBBPush_01_Model2HitFingerAndFiberInv4D

set_option maxSynthPendingDepth 3

noncomputable section


/-!
# Path Alpha Multi-Crossing Glue Module 05A: Flank-Safe Unsheared Conformal 2-Hit Finger (`SwMultiGlue_05A`)
(`BKKPR15_16Stage4_SwarmP1AF3_SwMultiGlue_05A_UnshearedModel2HitFinger4D`)

Pure-Euclidean (`Euc4`) flank-safe unsheared conformal 2-hit finger diffeomorphism
`swMultiGlue05_flankSafe_unsheared_model2HitFinger` cancelling the normal-fiber `dv`-shear
algebraically to zero on both puncture collars (`ε_p = 1/512`).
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

section UnshearedModel2HitFinger

lemma swMultiGlue05_snd_norm_sq (z : Euc4) :
    ‖euc4SndCLM z‖ ^ 2 = (z 2) ^ 2 + (z 3) ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
  have h0 : (euc4SndCLM z) 0 = z 2 := rfl
  have h1 : (euc4SndCLM z) 1 = z 3 := rfl
  rw [h0, h1]; simp only [Real.norm_eq_abs, sq_abs]

lemma swMultiGlue05_fst_norm_sq (z : Euc4) :
    ‖euc4FstCLM z‖ ^ 2 = (z 0) ^ 2 + (z 1) ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
  have h0 : (euc4FstCLM z) 0 = z 0 := rfl
  have h1 : (euc4FstCLM z) 1 = z 1 := rfl
  rw [h0, h1]; simp only [Real.norm_eq_abs, sq_abs]

private lemma swMultiGlue05_unshear_preserves_gt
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
  · have hEq := hlin z hA.1 hA.2
    have h2 : ψ z 2 = z 2 + sh * χ z := by rw [hEq]; simp [EuclideanSpace.single]
    rw [h2, h3]
    have h2b : |z 2| ≤ 137 / 128 := hA.1
    have hcross : |(2 * z 2) * (sh * χ z)| ≤ 2 * (137 / 128) * (9 / 4096) := by
      rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
      nlinarith [abs_nonneg (z 2), abs_nonneg (sh * χ z)]
    have h1 := (abs_le.mp hcross).1
    nlinarith [sq_nonneg (sh * χ z)]
  · -- Injectivity barrier: `17/16 < |ψ z 2|` whenever `|z 2| > 137/128 ∨ |z 2 + sh * χ z| > 137/128`!
    have hgt : (17 / 16 : ℝ) < |ψ z 2| := by
      by_contra hle; push Not at hle
      let w : Euc4 := z + (ψ z 2 - sh * χ z - z 2) • EuclideanSpace.single (2 : Fin 4) (1 : ℝ)
      have hwχ : χ w = χ z := hχ_indep z _
      have hw2 : w 2 = ψ z 2 - sh * χ z := by simp [w, EuclideanSpace.single]
      have hw2_le : |w 2| ≤ 137 / 128 := by
        rw [hw2]; have := abs_sub (ψ z 2) (sh * χ z); linarith
      have hw2_sh : |w 2 + sh * χ w| ≤ 137 / 128 := by
        rw [hwχ, hw2, sub_add_cancel]; linarith
      have hψw : ψ w = ψ z := by
        rw [hlin w hw2_le hw2_sh, hwχ]
        ext k
        by_cases hk : k = 2
        · subst hk; simp [w, EuclideanSpace.single]
        · rw [hoth z k hk]; simp [w, EuclideanSpace.single, hk]
      have hwz : w = z := ψ.injective hψw
      have hz2_eq : z 2 = ψ z 2 - sh * χ z := by calc z 2 = w 2 := by rw [hwz]
        _ = ψ z 2 - sh * χ z := hw2
      have h1 : |z 2| ≤ 137 / 128 := by rw [hz2_eq]; have := abs_sub (ψ z 2) (sh * χ z); linarith
      have h2 : |z 2 + sh * χ z| ≤ 137 / 128 := by rw [hz2_eq, sub_add_cancel]; linarith
      exact hA ⟨h1, h2⟩
    rw [h3]
    have hsq : (17 / 16 : ℝ) ^ 2 < (ψ z 2) ^ 2 := by
      rw [← sq_abs (ψ z 2)]; nlinarith [abs_nonneg (ψ z 2)]
    nlinarith [sq_nonneg (z 3)]

/-- **Flank-Safe Unsheared Conformal 2-Hit Finger Diffeomorphism (`swMultiGlue05_flankSafe_unsheared_model2HitFinger`)**:
Builds `Φ : Euc4 ≃ₜ Euc4` supported in `B_supp = {|z 0| < 1/8, |z 1| < 5/8, |z 2| < 73/64, |z 3| < 19/16}`
with exact unsheared full-4D-fiber meridian collars on `|s₁| ≤ 1/16, |dv| ≤ 1/8192, |s₂ ∓ 1/2| ≤ 17/144 + 1/2048,
|v₂| ≤ 17/144 + 1/2048`, exact middle plateau `z 2 ↦ -(9/8) + dv`, flank-strip invariance, AND
`17/16 < ‖euc4SndCLM (Φ z)‖` + `(3/8 ≤ |Φ z 1| ≤ 5/8 ∨ |Φ z 3| ≤ 1/8)` + `(Φ z 2 = -(9/8) ∨ 3/8 < |Φ z 1|)`
everywhere on the kept 2D sheet outside the two excised discs! -/
theorem swMultiGlue05_flankSafe_unsheared_model2HitFinger :
    ∃ Φ : Euc4 ≃ₜ Euc4,
      ContDiff ℝ ∞ Φ ∧
      ContDiff ℝ ∞ Φ.symm ∧
      (∀ z : Euc4, (1 / 8 ≤ |z 0| ∨ 5 / 8 ≤ |z 1| ∨ 73 / 64 ≤ |z 2| ∨ 19 / 16 ≤ |z 3|) →
        Φ z = z ∧ Φ.symm z = z) ∧
      (∀ z : Euc4, |z 1 - 1 / 2| < 1 / 8 → |Φ z 1 - 1 / 2| < 1 / 8) ∧
      (∀ z : Euc4, |z 1 + 1 / 2| < 1 / 8 → |Φ z 1 + 1 / 2| < 1 / 8) ∧
      (∀ s₁ s₂ dv v₂ : ℝ, |s₁| ≤ 1 / 16 → |s₂| ≤ 3 / 8 → |dv| ≤ 1 / 8192 → |v₂| ≤ 1 / 8 →
        Φ (WithLp.toLp 2 ![s₁, s₂, 9 / 8 + dv, v₂]) = WithLp.toLp 2 ![s₁, s₂, -(9 / 8) + dv, v₂]) ∧
      -- Exact unsheared full-4D-fiber positive flank collar:
      (∀ s₁ s₂ dv v₂ : ℝ, |s₁| ≤ 1 / 16 → |dv| ≤ 1 / 8192 →
        |s₂ - 1 / 2| ≤ 17 / 144 + 1 / 2048 → |v₂| ≤ 17 / 144 + 1 / 2048 →
        Φ (WithLp.toLp 2 ![s₁, s₂, 9 / 8 + dv, v₂]) =
          WithLp.toLp 2 ![s₁, 1 / 2 - dv / 9, 9 * (s₂ - 1 / 2), 9 * v₂]) ∧
      -- Exact unsheared full-4D-fiber negative flank collar:
      (∀ s₁ s₂ dv v₂ : ℝ, |s₁| ≤ 1 / 16 → |dv| ≤ 1 / 8192 →
        |s₂ + 1 / 2| ≤ 17 / 144 + 1 / 2048 → |v₂| ≤ 17 / 144 + 1 / 2048 →
        Φ (WithLp.toLp 2 ![s₁, s₂, 9 / 8 + dv, v₂]) =
          WithLp.toLp 2 ![s₁, -(1 / 2) + dv / 9, -(9 * (s₂ + 1 / 2)), 9 * v₂]) ∧
      -- Kept 2D core (`s₁ = 0, dv = 0`) outside the two excised `(17/16)` discs:
      (∀ s₂ v₂ : ℝ, |v₂| ≤ 1 / 8 →
        (17 / 144 < |s₂ - 1 / 2| ∨ (17 / 16 : ℝ) ^ 2 < (9 * (s₂ - 1 / 2)) ^ 2 + (9 * v₂) ^ 2) →
        (17 / 144 < |s₂ + 1 / 2| ∨ (17 / 16 : ℝ) ^ 2 < (9 * (s₂ + 1 / 2)) ^ 2 + (9 * v₂) ^ 2) →
        let w := Φ (WithLp.toLp 2 ![(0 : ℝ), s₂, 9 / 8, v₂])
        (17 / 16 : ℝ) < ‖euc4SndCLM w‖ ∧
        ((3 / 8 ≤ |w 1| ∧ |w 1| ≤ 5 / 8) ∨ |w 3| ≤ 1 / 8) ∧
        (w 2 = -(9 / 8) ∨ 3 / 8 < |w 1|)) := by
  have hproj (k : Fin 4) : ContDiff ℝ ∞ (fun z : Euc4 => z k) := (EuclideanSpace.proj (𝕜 := ℝ) k).contDiff
  -- Step 1: `z 2`-push `σ` (`r_a = 1/8, r₀ = 1/4`, `a = 145/128, b = 73/64`, `shift = -(9/4)`).
  let χ₁ : Euc4 → ℝ := fun z =>
    swBBPushPlateau1D (1 / 16) (1 / 8) (z 0) * swBBPushS2Bump (1 / 72) (z 1) *
      swBBPushPlateau1D (1 / 8) (1 / 4) (z 3)
  have hχ₁_cd : ContDiff ℝ ∞ χ₁ :=
    (((swBBPushPlateau1D_contDiff _ _).comp (hproj 0)).mul
      ((swBBPushS2Bump_contDiff _).comp (hproj 1))).mul ((swBBPushPlateau1D_contDiff _ _).comp (hproj 3))
  have hχ₁_bd (z : Euc4) : |χ₁ z| ≤ 1 := by
    have h0 := swBBPushPlateau1D_bounds (1 / 16) (1 / 8) (z 0)
    have h1 := swBBPushS2Bump_bounds (by norm_num : (0 : ℝ) < 1 / 72) (by norm_num) (z 1)
    have h3 := swBBPushPlateau1D_bounds (1 / 8) (1 / 4) (z 3)
    rw [abs_of_nonneg (mul_nonneg (mul_nonneg h0.1 h1.1) h3.1)]
    exact (mul_le_mul (mul_le_mul h0.2 h1.2 h1.1 zero_le_one) h3.2 h3.1 (by norm_num)).trans_eq (by norm_num)
  obtain ⟨σ, hσ_cd, hσ_symm, hσ_oth, hσ_fix, hσ_lin⟩ :=
    swBBPush_kStep_coordShift4D 2 hχ₁_cd (fun z t => by simp [χ₁, EuclideanSpace.single]) hχ₁_bd
      (a := 145 / 128) (b := 73 / 64) (by norm_num) (by norm_num) (-(9 / 4 : ℝ))
  -- Step 2: Conformal `z 3`-stretch `Φ_st` on both flanks (`lam = 1/9, R_b = 9/8, R_c = 19/16`).
  let flCut : ℝ → ℝ := fun s =>
    swBBPushPlateau1D (35 / 288) (1 / 8) (s - 1 / 2) + swBBPushPlateau1D (35 / 288) (1 / 8) (s + 1 / 2)
  have hflCut_bd (s : ℝ) : 0 ≤ flCut s ∧ flCut s ≤ 1 := by
    have hp := swBBPushPlateau1D_bounds (35 / 288) (1 / 8) (s - 1 / 2)
    have hn := swBBPushPlateau1D_bounds (35 / 288) (1 / 8) (s + 1 / 2)
    refine ⟨add_nonneg hp.1 hn.1, ?_⟩
    by_cases h : |s - 1 / 2| < 1 / 8
    · have h2 : (1 / 8 : ℝ) ≤ |s + 1 / 2| := by
        have := (abs_lt.mp h).1; rw [abs_of_pos (by linarith)]; linarith
      dsimp only [flCut]
      rw [swBBPushPlateau1D_zero_of_ge (by norm_num : (0 : ℝ) ≤ 35 / 288) (by norm_num) h2, add_zero]; exact hp.2
    · dsimp only [flCut]
      rw [swBBPushPlateau1D_zero_of_ge (by norm_num : (0 : ℝ) ≤ 35 / 288) (by norm_num) (not_lt.mp h), zero_add]; exact hn.2
  let β₂ : Euc4 → ℝ := fun z =>
    swBBPushPlateau1D (1 / 16) (1 / 8) (z 0) * flCut (z 1) * swBBPushPlateau1D (9 / 8) (73 / 64) (z 2)
  have hβ₂_cd : ContDiff ℝ ∞ β₂ :=
    (((swBBPushPlateau1D_contDiff _ _).comp (hproj 0)).mul
      (((swBBPushPlateau1D_contDiff _ _).comp ((hproj 1).sub contDiff_const)).add
        ((swBBPushPlateau1D_contDiff _ _).comp ((hproj 1).add contDiff_const)))).mul
      ((swBBPushPlateau1D_contDiff _ _).comp (hproj 2))
  have hβ₂_bd (z : Euc4) : 0 ≤ β₂ z ∧ β₂ z ≤ 1 := by
    have h0 := swBBPushPlateau1D_bounds (1 / 16) (1 / 8) (z 0)
    have h1 := hflCut_bd (z 1)
    have h2 := swBBPushPlateau1D_bounds (9 / 8) (73 / 64) (z 2)
    exact ⟨mul_nonneg (mul_nonneg h0.1 h1.1) h2.1,
      (mul_le_mul (mul_le_mul h0.2 h1.2 h1.1 zero_le_one) h2.2 h2.1 (by norm_num)).trans_eq (by norm_num)⟩
  obtain ⟨Φ_st, hst_cd, hst_symm, hst_oth, hst_fix, hst_lin⟩ :=
    swBBPush_v2Stretch4D hβ₂_cd (fun z t => by simp [β₂, EuclideanSpace.single]) hβ₂_bd
      (lam := 1 / 9) (R_b := 9 / 8) (R_c := 19 / 16)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  -- Step 3: Flank `z 1`-straightening shears `τ_pos, τ_neg` (`a = 35/288, b = 1/8, shift = ∓73/576`).
  let χ_p0 : Euc4 → ℝ := fun z =>
    swBBPushPlateau1D (1 / 16) (1 / 8) (z 0) * swBBPushPlateau1D (35 / 32) (73 / 64) (z 2) *
      swBBPushPlateau1D (9 / 8) (19 / 16) (z 3) * (z 2 / (73 / 64))
  have hχp0_cd : ContDiff ℝ ∞ χ_p0 :=
    ((((swBBPushPlateau1D_contDiff _ _).comp (hproj 0)).mul
      ((swBBPushPlateau1D_contDiff _ _).comp (hproj 2))).mul
      ((swBBPushPlateau1D_contDiff _ _).comp (hproj 3))).mul ((hproj 2).div_const _)
  have hχp0_bd (z : Euc4) : |χ_p0 z| ≤ 1 := by
    by_cases h2 : 73 / 64 ≤ |z 2|
    · simp [χ_p0, swBBPushPlateau1D_zero_of_ge (by norm_num : (0 : ℝ) ≤ 35 / 32) (by norm_num) h2]
    · push Not at h2
      have h0 := swBBPushPlateau1D_bounds (1 / 16) (1 / 8) (z 0)
      have h1 := swBBPushPlateau1D_bounds (35 / 32) (73 / 64) (z 2)
      have h3 := swBBPushPlateau1D_bounds (9 / 8) (19 / 16) (z 3)
      have hdiv : |z 2 / (73 / 64)| ≤ 1 := by
        rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 73 / 64)]; linarith
      dsimp only [χ_p0]
      rw [abs_mul, abs_of_nonneg (mul_nonneg (mul_nonneg h0.1 h1.1) h3.1)]
      exact (mul_le_mul ((mul_le_mul (mul_le_mul h0.2 h1.2 h1.1 zero_le_one) h3.2 h3.1 (by norm_num)).trans_eq
        (by norm_num)) hdiv (abs_nonneg _) zero_le_one).trans_eq (by norm_num)
  obtain ⟨τp0, hτp0_cd, hτp0_symm, hτp0_oth, hτp0_fix, hτp0_lin⟩ :=
    swBBPush_kStep_coordShift4D 1 hχp0_cd (fun z t => by simp [χ_p0, EuclideanSpace.single]) hχp0_bd
      (a := 35 / 288) (b := 1 / 8) (by norm_num) (by norm_num) (-(73 / 576 : ℝ))
  obtain ⟨τn0, hτn0_cd, hτn0_symm, hτn0_oth, hτn0_fix, hτn0_lin⟩ :=
    swBBPush_kStep_coordShift4D 1 hχp0_cd (fun z t => by simp [χ_p0, EuclideanSpace.single]) hχp0_bd
      (a := 35 / 288) (b := 1 / 8) (by norm_num) (by norm_num) (73 / 576 : ℝ)
  let mkShift : ℝ → (Euc4 ≃ₜ Euc4) := fun c =>
    { toFun := fun z => z + c • EuclideanSpace.single (1 : Fin 4) (1 : ℝ)
      invFun := fun z => z - c • EuclideanSpace.single (1 : Fin 4) (1 : ℝ)
      left_inv := fun z => by simp
      right_inv := fun z => by simp
      continuous_toFun := continuous_id.add continuous_const
      continuous_invFun := continuous_id.sub continuous_const }
  let T_pos := mkShift (-(1 / 2 : ℝ)); let T_neg := mkShift (1 / 2 : ℝ)
  let τ_pos : Euc4 ≃ₜ Euc4 := (T_pos.trans τp0).trans T_pos.symm
  let τ_neg : Euc4 ≃ₜ Euc4 := (T_neg.trans τn0).trans T_neg.symm
  -- Step 4: Two tiny `z 2`-unshear diffeos `ψ_uPos, ψ_uNeg` (`|z 1 ∓ 1/2| < 1/4096`, `a = 137/128, b = 35/32`).
  let mkUChi : ℝ → Euc4 → ℝ := fun s₀ z =>
    swBBPushPlateau1D (1 / 16) (1 / 8) (z 0) * swBBPushPlateau1D (1 / 8192) (1 / 4096) (z 1 - s₀) *
      swBBPushPlateau1D (9 / 8) (19 / 16) (z 3) * (4096 * (z 1 - s₀))
  have hmkUChi_cd (s₀ : ℝ) : ContDiff ℝ ∞ (mkUChi s₀) :=
    ((((swBBPushPlateau1D_contDiff _ _).comp (hproj 0)).mul
      ((swBBPushPlateau1D_contDiff _ _).comp ((hproj 1).sub contDiff_const))).mul
      ((swBBPushPlateau1D_contDiff _ _).comp (hproj 3))).mul (contDiff_const.mul ((hproj 1).sub contDiff_const))
  have hmkUChi_bd (s₀ : ℝ) (z : Euc4) : |mkUChi s₀ z| ≤ 1 := by
    by_cases h1 : 1 / 4096 ≤ |z 1 - s₀|
    · dsimp only [mkUChi]
      rw [swBBPushPlateau1D_zero_of_ge (by norm_num : (0 : ℝ) ≤ 1 / 8192) (by norm_num) h1]
      norm_num
    · push Not at h1
      have h0 := swBBPushPlateau1D_bounds (1 / 16) (1 / 8) (z 0)
      have ha := swBBPushPlateau1D_bounds (1 / 8192) (1 / 4096) (z 1 - s₀)
      have h3 := swBBPushPlateau1D_bounds (9 / 8) (19 / 16) (z 3)
      have hmul : |4096 * (z 1 - s₀)| ≤ 1 := by rw [abs_mul, abs_of_pos (by norm_num)]; linarith
      dsimp only [mkUChi]
      rw [abs_mul, abs_of_nonneg (mul_nonneg (mul_nonneg h0.1 ha.1) h3.1)]
      exact (mul_le_mul ((mul_le_mul (mul_le_mul h0.2 ha.2 ha.1 zero_le_one) h3.2 h3.1 (by norm_num)).trans_eq
        (by norm_num)) hmul (abs_nonneg _) zero_le_one).trans_eq (by norm_num)
  obtain ⟨ψ_uPos, huP_cd, huP_symm, huP_oth, huP_fix, huP_lin⟩ :=
    swBBPush_kStep_coordShift4D 2 (hmkUChi_cd (1 / 2)) (fun z t => by simp [mkUChi, EuclideanSpace.single])
      (hmkUChi_bd (1 / 2)) (a := 137 / 128) (b := 35 / 32) (by norm_num) (by norm_num) (9 / 4096 : ℝ)
  obtain ⟨ψ_uNeg, huN_cd, huN_symm, huN_oth, huN_fix, huN_lin⟩ :=
    swBBPush_kStep_coordShift4D 2 (hmkUChi_cd (-(1 / 2))) (fun z t => by simp [mkUChi, EuclideanSpace.single])
      (hmkUChi_bd (-(1 / 2))) (a := 137 / 128) (b := 35 / 32) (by norm_num) (by norm_num) (-(9 / 4096 : ℝ))
  let Φ_pre : Euc4 ≃ₜ Euc4 := ((σ.trans Φ_st).trans τ_pos).trans τ_neg
  let Φ : Euc4 ≃ₜ Euc4 := (Φ_pre.trans ψ_uPos).trans ψ_uNeg
  have hT_cd (c : ℝ) : ContDiff ℝ ∞ (mkShift c) := contDiff_id.add contDiff_const
  have hT_symm (c : ℝ) : ContDiff ℝ ∞ (mkShift c).symm := contDiff_id.sub contDiff_const
  have hτp_fix (z : Euc4) (hz : 1 / 8 ≤ |z 0| ∨ 1 / 8 ≤ |z 1 - 1 / 2| ∨ 73 / 64 ≤ |z 2| ∨ 19 / 16 ≤ |z 3|) :
      τ_pos z = z ∧ τ_pos.symm z = z := by
    have hcond : χ_p0 (T_pos z) = 0 ∨ (1 / 8 : ℝ) ≤ |(T_pos z) 1| := by
      have h0 : (T_pos z) 0 = z 0 := by simp [T_pos, mkShift, EuclideanSpace.single]
      have h1 : (T_pos z) 1 = z 1 - 1 / 2 := by simp [T_pos, mkShift, EuclideanSpace.single]; ring
      have h2 : (T_pos z) 2 = z 2 := by simp [T_pos, mkShift, EuclideanSpace.single]
      have h3 : (T_pos z) 3 = z 3 := by simp [T_pos, mkShift, EuclideanSpace.single]
      rcases hz with h | h | h | h
      · left; dsimp only [χ_p0]; rw [h0, swBBPushPlateau1D_zero_of_ge (by norm_num : (0 : ℝ) ≤ 1 / 16) (by norm_num) h]; ring
      · right; rwa [h1]
      · left; dsimp only [χ_p0]; rw [h2, swBBPushPlateau1D_zero_of_ge (by norm_num : (0 : ℝ) ≤ 35 / 32) (by norm_num) h]; ring
      · left; dsimp only [χ_p0]; rw [h3, swBBPushPlateau1D_zero_of_ge (by norm_num : (0 : ℝ) ≤ 9 / 8) (by norm_num) h]; ring
    obtain ⟨h1, h2⟩ := hτp0_fix (T_pos z) hcond
    exact ⟨by change T_pos.symm (τp0 (T_pos z)) = z; rw [h1, T_pos.symm_apply_apply],
           by change T_pos.symm (τp0.symm (T_pos z)) = z; rw [h2, T_pos.symm_apply_apply]⟩
  have hτn_fix (z : Euc4) (hz : 1 / 8 ≤ |z 0| ∨ 1 / 8 ≤ |z 1 + 1 / 2| ∨ 73 / 64 ≤ |z 2| ∨ 19 / 16 ≤ |z 3|) :
      τ_neg z = z ∧ τ_neg.symm z = z := by
    have hcond : χ_p0 (T_neg z) = 0 ∨ (1 / 8 : ℝ) ≤ |(T_neg z) 1| := by
      have h0 : (T_neg z) 0 = z 0 := by simp [T_neg, mkShift, EuclideanSpace.single]
      have h1 : (T_neg z) 1 = z 1 + 1 / 2 := by simp [T_neg, mkShift, EuclideanSpace.single]
      have h2 : (T_neg z) 2 = z 2 := by simp [T_neg, mkShift, EuclideanSpace.single]
      have h3 : (T_neg z) 3 = z 3 := by simp [T_neg, mkShift, EuclideanSpace.single]
      rcases hz with h | h | h | h
      · left; dsimp only [χ_p0]; rw [h0, swBBPushPlateau1D_zero_of_ge (by norm_num : (0 : ℝ) ≤ 1 / 16) (by norm_num) h]; ring
      · right; rwa [h1]
      · left; dsimp only [χ_p0]; rw [h2, swBBPushPlateau1D_zero_of_ge (by norm_num : (0 : ℝ) ≤ 35 / 32) (by norm_num) h]; ring
      · left; dsimp only [χ_p0]; rw [h3, swBBPushPlateau1D_zero_of_ge (by norm_num : (0 : ℝ) ≤ 9 / 8) (by norm_num) h]; ring
    obtain ⟨h1, h2⟩ := hτn0_fix (T_neg z) hcond
    exact ⟨by change T_neg.symm (τn0 (T_neg z)) = z; rw [h1, T_neg.symm_apply_apply],
           by change T_neg.symm (τn0.symm (T_neg z)) = z; rw [h2, T_neg.symm_apply_apply]⟩
  have hτ_keep (z : Euc4) (k : Fin 4) (hk : k ≠ 1) : (τ_neg (τ_pos z)) k = z k := by
    have h1 (w : Euc4) : (τ_pos w) k = w k := by
      change (τp0 (T_pos w) - (-(1 / 2 : ℝ)) • EuclideanSpace.single (1 : Fin 4) (1 : ℝ)) k = w k
      rw [PiLp.sub_apply, hτp0_oth _ k hk]; simp [T_pos, mkShift, EuclideanSpace.single, hk]
    have h2 (w : Euc4) : (τ_neg w) k = w k := by
      change (τn0 (T_neg w) - (1 / 2 : ℝ) • EuclideanSpace.single (1 : Fin 4) (1 : ℝ)) k = w k
      rw [PiLp.sub_apply, hτn0_oth _ k hk]; simp [T_neg, mkShift, EuclideanSpace.single, hk]
    rw [h2, h1]
  have huP_fix' (z : Euc4) (hz : 1 / 8 ≤ |z 0| ∨ 1 / 4096 ≤ |z 1 - 1 / 2| ∨ 35 / 32 ≤ |z 2| ∨ 19 / 16 ≤ |z 3|) :
      ψ_uPos z = z ∧ ψ_uPos.symm z = z := huP_fix z (by
    rcases hz with h | h | h | h
    · left; dsimp only [mkUChi]; rw [swBBPushPlateau1D_zero_of_ge (by norm_num : (0 : ℝ) ≤ 1 / 16) (by norm_num) h]; ring
    · left; dsimp only [mkUChi]; rw [swBBPushPlateau1D_zero_of_ge (by norm_num : (0 : ℝ) ≤ 1 / 8192) (by norm_num) h]; ring
    · right; exact h
    · left; dsimp only [mkUChi]; rw [swBBPushPlateau1D_zero_of_ge (by norm_num : (0 : ℝ) ≤ 9 / 8) (by norm_num) h]; ring)
  have huN_fix' (z : Euc4) (hz : 1 / 8 ≤ |z 0| ∨ 1 / 4096 ≤ |z 1 + 1 / 2| ∨ 35 / 32 ≤ |z 2| ∨ 19 / 16 ≤ |z 3|) :
      ψ_uNeg z = z ∧ ψ_uNeg.symm z = z := huN_fix z (by
    rcases hz with h | h | h | h
    · left; dsimp only [mkUChi]; rw [swBBPushPlateau1D_zero_of_ge (by norm_num : (0 : ℝ) ≤ 1 / 16) (by norm_num) h]; ring
    · left; dsimp only [mkUChi]; rw [show z 1 - -(1 / 2 : ℝ) = z 1 + 1 / 2 by ring,
        swBBPushPlateau1D_zero_of_ge (by norm_num : (0 : ℝ) ≤ 1 / 8192) (by norm_num) h]; ring
    · right; exact h
    · left; dsimp only [mkUChi]; rw [swBBPushPlateau1D_zero_of_ge (by norm_num : (0 : ℝ) ≤ 9 / 8) (by norm_num) h]; ring)
  have hσ_sheet (s₁ s₂ dv v₂ : ℝ) (hs₁ : |s₁| ≤ 1 / 16) (hdv : |dv| ≤ 1 / 8192) (hv₂ : |v₂| ≤ 1 / 8) :
      σ (WithLp.toLp 2 ![s₁, s₂, 9 / 8 + dv, v₂]) =
        WithLp.toLp 2 ![s₁, s₂, (9 / 8 + dv) - (9 / 4 : ℝ) * swBBPushS2Bump (1 / 72) s₂, v₂] := by
    let z0 : Euc4 := WithLp.toLp 2 ![s₁, s₂, 9 / 8 + dv, v₂]
    have hχ : χ₁ z0 = swBBPushS2Bump (1 / 72) s₂ := by
      have hp0 := swBBPushPlateau1D_one_of_le (a := 1 / 16) (b := 1 / 8) (by norm_num) (by norm_num) hs₁
      have hp3 := swBBPushPlateau1D_one_of_le (a := 1 / 8) (b := 1 / 4) (by norm_num) (by norm_num) hv₂
      have h0 : z0 0 = s₁ := rfl; have h1 : z0 1 = s₂ := rfl; have h3 : z0 3 = v₂ := rfl
      dsimp only [χ₁]; rw [h0, h1, h3, hp0, hp3, one_mul, mul_one]
    have hb := swBBPushS2Bump_bounds (by norm_num : (0 : ℝ) < 1 / 72) (by norm_num) s₂
    have hlin := hσ_lin z0 (by
      change |9 / 8 + dv| ≤ 145 / 128; exact abs_le.mpr ⟨by linarith [(abs_le.mp hdv).1], by linarith [(abs_le.mp hdv).2]⟩)
      (by rw [hχ]; change |9 / 8 + dv + -(9 / 4 : ℝ) * swBBPushS2Bump (1 / 72) s₂| ≤ 145 / 128
          exact abs_le.mpr ⟨by linarith [(abs_le.mp hdv).1, hb.2], by linarith [(abs_le.mp hdv).2, hb.1]⟩)
    rw [hlin, hχ]; ext k; fin_cases k <;> (simp [z0, EuclideanSpace.single]; try ring)
  have hΦ_pre_cd : ContDiff ℝ ∞ Φ_pre :=
    ((hT_symm _).comp (hτn0_cd.comp (hT_cd _))).comp (((hT_symm _).comp (hτp0_cd.comp (hT_cd _))).comp (hst_cd.comp hσ_cd))
  have hΦ_pre_symm : ContDiff ℝ ∞ Φ_pre.symm :=
    hσ_symm.comp (hst_symm.comp (((hT_symm _).comp (hτp0_symm.comp (hT_cd _))).comp ((hT_symm _).comp (hτn0_symm.comp (hT_cd _)))))
  have hflP_inv (z : Euc4) (hz : |z 1 - 1 / 2| < 1 / 8) : |Φ z 1 - 1 / 2| < 1 / 8 := by
    have h1 : (Φ z) 1 = (Φ_pre z) 1 := by
      change (ψ_uNeg (ψ_uPos (Φ_pre z))) 1 = _; rw [huN_oth _ 1 (by decide), huP_oth _ 1 (by decide)]
    rw [h1]
    set w := Φ_st (σ z)
    have hw1 : w 1 = z 1 := (hst_oth _ 1 (by decide)).trans (hσ_oth z 1 (by decide))
    have hwp : |τ_pos w 1 - 1 / 2| < 1 / 8 := by
      by_contra! hge
      have hfix := (hτp_fix (τ_pos w) (Or.inr (Or.inl hge))).2
      rw [τ_pos.symm_apply_apply] at hfix; rw [← hfix, hw1] at hge; linarith
    have hwn : (1 / 8 : ℝ) ≤ |τ_pos w 1 + 1 / 2| := by
      have := (abs_lt.mp hwp).1; rw [abs_of_pos (by linarith)]; linarith
    change |τ_neg (τ_pos w) 1 - 1 / 2| < 1 / 8
    rw [(hτn_fix _ (Or.inr (Or.inl hwn))).1]; exact hwp
  have hflN_inv (z : Euc4) (hz : |z 1 + 1 / 2| < 1 / 8) : |Φ z 1 + 1 / 2| < 1 / 8 := by
    have h1 : (Φ z) 1 = (Φ_pre z) 1 := by
      change (ψ_uNeg (ψ_uPos (Φ_pre z))) 1 = _; rw [huN_oth _ 1 (by decide), huP_oth _ 1 (by decide)]
    rw [h1]
    set w := Φ_st (σ z)
    have hw1 : w 1 = z 1 := (hst_oth _ 1 (by decide)).trans (hσ_oth z 1 (by decide))
    have hwp_ge : (1 / 8 : ℝ) ≤ |w 1 - 1 / 2| := by
      have := (abs_lt.mp (hw1.symm ▸ hz)).2; rw [abs_of_neg (by linarith)]; linarith
    have hτp_id : τ_pos w = w := (hτp_fix w (Or.inr (Or.inl hwp_ge))).1
    change |τ_neg (τ_pos w) 1 + 1 / 2| < 1 / 8; rw [hτp_id]
    by_contra! hge
    have hfix := (hτn_fix (τ_neg w) (Or.inr (Or.inl hge))).2
    rw [τ_neg.symm_apply_apply] at hfix; rw [← hfix, hw1] at hge; linarith
  have hmid_eq (s₁ s₂ dv v₂ : ℝ) (hs₁ : |s₁| ≤ 1 / 16) (hs₂ : |s₂| ≤ 3 / 8)
      (hdv : |dv| ≤ 1 / 8192) (hv₂ : |v₂| ≤ 1 / 8) :
      Φ (WithLp.toLp 2 ![s₁, s₂, 9 / 8 + dv, v₂]) = WithLp.toLp 2 ![s₁, s₂, -(9 / 8) + dv, v₂] := by
    have hb1 : swBBPushS2Bump (1 / 72) s₂ = 1 :=
      swBBPushS2Bump_one_of_le (by norm_num : (0 : ℝ) < 1 / 72) (by norm_num) hs₂
    have h1 : σ (WithLp.toLp 2 ![s₁, s₂, 9 / 8 + dv, v₂]) = WithLp.toLp 2 ![s₁, s₂, -(9 / 8) + dv, v₂] := by
      rw [hσ_sheet s₁ s₂ dv v₂ hs₁ hdv hv₂, hb1]; congr 1; ext k; fin_cases k <;> (simp; try ring)
    have hp : (1 / 8 : ℝ) ≤ |s₂ - 1 / 2| := by
      rw [abs_of_neg (by linarith [(abs_le.mp hs₂).2])]; linarith [(abs_le.mp hs₂).2]
    have hn : (1 / 8 : ℝ) ≤ |s₂ + 1 / 2| := by
      rw [abs_of_nonneg (by linarith [(abs_le.mp hs₂).1])]; linarith [(abs_le.mp hs₂).1]
    set z1 : Euc4 := WithLp.toLp 2 ![s₁, s₂, -(9 / 8) + dv, v₂]
    have h2 : Φ_st z1 = z1 := (hst_fix z1 (Or.inl (by
      dsimp only [β₂, flCut]
      rw [show z1 1 = s₂ from rfl,
        swBBPushPlateau1D_zero_of_ge (by norm_num : (0 : ℝ) ≤ 35 / 288) (by norm_num) hp,
        swBBPushPlateau1D_zero_of_ge (by norm_num : (0 : ℝ) ≤ 35 / 288) (by norm_num) hn]; ring))).1
    have h3 : τ_pos z1 = z1 := (hτp_fix z1 (Or.inr (Or.inl hp))).1
    have h4 : τ_neg z1 = z1 := (hτn_fix z1 (Or.inr (Or.inl hn))).1
    have h5 : ψ_uPos z1 = z1 := (huP_fix' z1 (Or.inr (Or.inl (by change 1 / 4096 ≤ |s₂ - 1 / 2|; linarith)))).1
    have h6 : ψ_uNeg z1 = z1 := (huN_fix' z1 (Or.inr (Or.inl (by change 1 / 4096 ≤ |s₂ + 1 / 2|; linarith)))).1
    change ψ_uNeg (ψ_uPos (τ_neg (τ_pos (Φ_st (σ _))))) = z1
    rw [h1, h2, h3, h4, h5, h6]
  have hFlP_exact (s₁ s₂ dv v₂ : ℝ) (hs₁ : |s₁| ≤ 1 / 16) (hdv : |dv| ≤ 1 / 8192)
      (hs₂ : |s₂ - 1 / 2| ≤ 17 / 144 + 1 / 2048) (hv₂ : |v₂| ≤ 17 / 144 + 1 / 2048) :
      Φ (WithLp.toLp 2 ![s₁, s₂, 9 / 8 + dv, v₂]) =
        WithLp.toLp 2 ![s₁, 1 / 2 - dv / 9, 9 * (s₂ - 1 / 2), 9 * v₂] := by
    have hs₂_fl : |s₂ - 1 / 2| ≤ 35 / 288 := hs₂.trans (by norm_num)
    have hv₂_8 : |v₂| ≤ 1 / 8 := hv₂.trans (by norm_num)
    have hbump : swBBPushS2Bump (1 / 72) s₂ = 1 / 2 - 4 * (s₂ - 1 / 2) :=
      swBBPushS2Bump_linear_pos (by norm_num) (by norm_num) (by linarith : |s₂ - 1 / 2| ≤ (1 - 2 * (1 / 72)) / 8)
    have h1 : σ (WithLp.toLp 2 ![s₁, s₂, 9 / 8 + dv, v₂]) =
        WithLp.toLp 2 ![s₁, s₂, 9 * (s₂ - 1 / 2) + dv, v₂] := by
      rw [hσ_sheet s₁ s₂ dv v₂ hs₁ hdv hv₂_8, hbump]; ext k; fin_cases k <;> (simp; try ring)
    have hv1_le : |9 * (s₂ - 1 / 2) + dv| ≤ 137 / 128 := by
      have htri := abs_add_le (9 * (s₂ - 1 / 2)) dv
      rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 9)] at htri; linarith
    have hfl_n : (1 / 8 : ℝ) ≤ |s₂ + 1 / 2| := by
      have := (abs_le.mp hs₂_fl).1; rw [abs_of_nonneg (by linarith)]; linarith
    have hβ : β₂ (WithLp.toLp 2 ![s₁, s₂, 9 * (s₂ - 1 / 2) + dv, v₂]) = 1 := by
      have hp0 := swBBPushPlateau1D_one_of_le (a := 1 / 16) (b := 1 / 8) (by norm_num) (by norm_num) hs₁
      have hp1 := swBBPushPlateau1D_one_of_le (a := 35 / 288) (b := 1 / 8) (by norm_num) (by norm_num) hs₂_fl
      have hp2 := swBBPushPlateau1D_zero_of_ge (a := 35 / 288) (b := 1 / 8) (by norm_num) (by norm_num) hfl_n
      have hp3 := swBBPushPlateau1D_one_of_le (a := 9 / 8) (b := 73 / 64) (by norm_num) (by norm_num) (hv1_le.trans (by norm_num))
      dsimp only [β₂, flCut]; simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Matrix.tail_cons, hp0, hp1, hp2, hp3, add_zero, mul_one]
    let z2 : Euc4 := WithLp.toLp 2 ![s₁, s₂, 9 * (s₂ - 1 / 2) + dv, 9 * v₂]
    have h2 : Φ_st (WithLp.toLp 2 ![s₁, s₂, 9 * (s₂ - 1 / 2) + dv, v₂]) = z2 := by
      rw [hst_lin _ hβ (by change |v₂| ≤ (1 / 9 : ℝ) * (9 / 8); linarith)]
      ext k; fin_cases k <;> (simp [z2, EuclideanSpace.single]; try ring)
    have h9v2 : |9 * v₂| ≤ 9 / 8 := by rw [abs_mul, abs_of_pos (by norm_num)]; linarith
    have hχp : χ_p0 (T_pos z2) = (9 * (s₂ - 1 / 2) + dv) / (73 / 64) := by
      have h0 : (T_pos z2) 0 = s₁ := by simp [T_pos, mkShift, z2, EuclideanSpace.single]
      have h2' : (T_pos z2) 2 = 9 * (s₂ - 1 / 2) + dv := by simp [T_pos, mkShift, z2, EuclideanSpace.single]
      have h3' : (T_pos z2) 3 = 9 * v₂ := by simp [T_pos, mkShift, z2, EuclideanSpace.single]
      have hp0 := swBBPushPlateau1D_one_of_le (a := 1 / 16) (b := 1 / 8) (by norm_num) (by norm_num) hs₁
      have hp2 := swBBPushPlateau1D_one_of_le (a := 35 / 32) (b := 73 / 64) (by norm_num) (by norm_num) (hv1_le.trans (by norm_num))
      have hp3 := swBBPushPlateau1D_one_of_le (a := 9 / 8) (b := 19 / 16) (by norm_num) (by norm_num) h9v2
      dsimp only [χ_p0]; rw [h0, h2', h3', hp0, hp2, hp3]; ring
    have hsh_p : (-(73 / 576 : ℝ)) * χ_p0 (T_pos z2) = -(s₂ - 1 / 2) - dv / 9 := by rw [hχp]; ring
    let z3 : Euc4 := WithLp.toLp 2 ![s₁, 1 / 2 - dv / 9, 9 * (s₂ - 1 / 2) + dv, 9 * v₂]
    have h3 : τ_pos z2 = z3 := by
      have hTz1 : (T_pos z2) 1 = s₂ - 1 / 2 := by simp [T_pos, mkShift, z2, EuclideanSpace.single]; ring
      have hlin := hτp0_lin (T_pos z2) (by rw [hTz1]; exact hs₂_fl)
        (by rw [hTz1, hsh_p]; change |s₂ - 1 / 2 + (-(s₂ - 1 / 2) - dv / 9)| ≤ 35 / 288
            rw [show s₂ - 1 / 2 + (-(s₂ - 1 / 2) - dv / 9) = -(dv / 9) by ring, abs_neg, abs_div,
              abs_of_pos (by norm_num : (0 : ℝ) < 9)]; linarith)
      change T_pos.symm (τp0 (T_pos z2)) = z3
      rw [hlin, hsh_p, Homeomorph.symm_apply_eq]
      ext k; fin_cases k <;> (simp [T_pos, mkShift, z2, z3, EuclideanSpace.single]; try ring)
    have h4 : τ_neg z3 = z3 := (hτn_fix z3 (Or.inr (Or.inl (by
      change (1 / 8 : ℝ) ≤ |(1 / 2 - dv / 9) + 1 / 2|
      rw [abs_of_pos (by linarith [(abs_le.mp hdv).2])]; linarith [(abs_le.mp hdv).2])))).1
    have hχuP : mkUChi (1 / 2) z3 = 4096 * (-(dv / 9)) := by
      have h0 : z3 0 = s₁ := rfl; have h1' : z3 1 - 1 / 2 = -(dv / 9) := by change 1 / 2 - dv / 9 - 1 / 2 = _; ring
      have h3' : z3 3 = 9 * v₂ := rfl
      have hdv9 : |-(dv / 9)| ≤ 1 / 8192 := by rw [abs_neg, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 9)]; linarith
      have hp0 := swBBPushPlateau1D_one_of_le (a := 1 / 16) (b := 1 / 8) (by norm_num) (by norm_num) hs₁
      have hp1 := swBBPushPlateau1D_one_of_le (a := 1 / 8192) (b := 1 / 4096) (by norm_num) (by norm_num) hdv9
      have hp3 := swBBPushPlateau1D_one_of_le (a := 9 / 8) (b := 19 / 16) (by norm_num) (by norm_num) h9v2
      dsimp only [mkUChi]; rw [h0, h1', h3', hp0, hp1, hp3]; ring
    let z4 : Euc4 := WithLp.toLp 2 ![s₁, 1 / 2 - dv / 9, 9 * (s₂ - 1 / 2), 9 * v₂]
    have h5 : ψ_uPos z3 = z4 := by
      have hlin := huP_lin z3 hv1_le (by
        rw [hχuP]; change |9 * (s₂ - 1 / 2) + dv + (9 / 4096) * (4096 * -(dv / 9))| ≤ 137 / 128
        rw [show 9 * (s₂ - 1 / 2) + dv + (9 / 4096) * (4096 * -(dv / 9)) = 9 * (s₂ - 1 / 2) by ring,
          abs_mul, abs_of_pos (by norm_num)]; linarith)
      rw [hlin, hχuP]; ext k; fin_cases k <;> (simp [z3, z4, EuclideanSpace.single]; try ring)
    have h6 : ψ_uNeg z4 = z4 := (huN_fix' z4 (Or.inr (Or.inl (by
      change (1 / 4096 : ℝ) ≤ |(1 / 2 - dv / 9) + 1 / 2|
      rw [abs_of_pos (by linarith [(abs_le.mp hdv).2])]; linarith [(abs_le.mp hdv).2])))).1
    change ψ_uNeg (ψ_uPos (τ_neg (τ_pos (Φ_st (σ _))))) = z4
    rw [h1, h2, h3, h4, h5, h6]
  have hFlN_exact (s₁ s₂ dv v₂ : ℝ) (hs₁ : |s₁| ≤ 1 / 16) (hdv : |dv| ≤ 1 / 8192)
      (hs₂ : |s₂ + 1 / 2| ≤ 17 / 144 + 1 / 2048) (hv₂ : |v₂| ≤ 17 / 144 + 1 / 2048) :
      Φ (WithLp.toLp 2 ![s₁, s₂, 9 / 8 + dv, v₂]) =
        WithLp.toLp 2 ![s₁, -(1 / 2) + dv / 9, -(9 * (s₂ + 1 / 2)), 9 * v₂] := by
    have hs₂_fl : |s₂ + 1 / 2| ≤ 35 / 288 := hs₂.trans (by norm_num)
    have hv₂_8 : |v₂| ≤ 1 / 8 := hv₂.trans (by norm_num)
    have hbump : swBBPushS2Bump (1 / 72) s₂ = 1 / 2 + 4 * (s₂ + 1 / 2) :=
      swBBPushS2Bump_linear_neg (by norm_num) (by norm_num) (by linarith : |s₂ + 1 / 2| ≤ (1 - 2 * (1 / 72)) / 8)
    have h1 : σ (WithLp.toLp 2 ![s₁, s₂, 9 / 8 + dv, v₂]) =
        WithLp.toLp 2 ![s₁, s₂, -(9 * (s₂ + 1 / 2)) + dv, v₂] := by
      rw [hσ_sheet s₁ s₂ dv v₂ hs₁ hdv hv₂_8, hbump]; ext k; fin_cases k <;> (simp; try ring)
    have hv1_le : |-(9 * (s₂ + 1 / 2)) + dv| ≤ 137 / 128 := by
      have htri := abs_add_le (-(9 * (s₂ + 1 / 2))) dv
      rw [abs_neg, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 9)] at htri; linarith
    have hfl_p : (1 / 8 : ℝ) ≤ |s₂ - 1 / 2| := by
      have := (abs_le.mp hs₂_fl).2; rw [abs_of_neg (by linarith)]; linarith
    have hβ : β₂ (WithLp.toLp 2 ![s₁, s₂, -(9 * (s₂ + 1 / 2)) + dv, v₂]) = 1 := by
      have hp0 := swBBPushPlateau1D_one_of_le (a := 1 / 16) (b := 1 / 8) (by norm_num) (by norm_num) hs₁
      have hp1 := swBBPushPlateau1D_zero_of_ge (a := 35 / 288) (b := 1 / 8) (by norm_num) (by norm_num) hfl_p
      have hp2 := swBBPushPlateau1D_one_of_le (a := 35 / 288) (b := 1 / 8) (by norm_num) (by norm_num) hs₂_fl
      have hp3 := swBBPushPlateau1D_one_of_le (a := 9 / 8) (b := 73 / 64) (by norm_num) (by norm_num) (hv1_le.trans (by norm_num))
      dsimp only [β₂, flCut]; simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Matrix.tail_cons, hp0, hp1, hp2, hp3, zero_add, mul_one]
    let z2 : Euc4 := WithLp.toLp 2 ![s₁, s₂, -(9 * (s₂ + 1 / 2)) + dv, 9 * v₂]
    have h2 : Φ_st (WithLp.toLp 2 ![s₁, s₂, -(9 * (s₂ + 1 / 2)) + dv, v₂]) = z2 := by
      rw [hst_lin _ hβ (by change |v₂| ≤ (1 / 9 : ℝ) * (9 / 8); linarith)]
      ext k; fin_cases k <;> (simp [z2, EuclideanSpace.single]; try ring)
    have h3 : τ_pos z2 = z2 := (hτp_fix z2 (Or.inr (Or.inl hfl_p))).1
    have h9v2 : |9 * v₂| ≤ 9 / 8 := by rw [abs_mul, abs_of_pos (by norm_num)]; linarith
    have hχn : χ_p0 (T_neg z2) = (-(9 * (s₂ + 1 / 2)) + dv) / (73 / 64) := by
      have h0 : (T_neg z2) 0 = s₁ := by simp [T_neg, mkShift, z2, EuclideanSpace.single]
      have h2' : (T_neg z2) 2 = -(9 * (s₂ + 1 / 2)) + dv := by simp [T_neg, mkShift, z2, EuclideanSpace.single]
      have h3' : (T_neg z2) 3 = 9 * v₂ := by simp [T_neg, mkShift, z2, EuclideanSpace.single]
      have hp0 := swBBPushPlateau1D_one_of_le (a := 1 / 16) (b := 1 / 8) (by norm_num) (by norm_num) hs₁
      have hp2 := swBBPushPlateau1D_one_of_le (a := 35 / 32) (b := 73 / 64) (by norm_num) (by norm_num) (hv1_le.trans (by norm_num))
      have hp3 := swBBPushPlateau1D_one_of_le (a := 9 / 8) (b := 19 / 16) (by norm_num) (by norm_num) h9v2
      dsimp only [χ_p0]; rw [h0, h2', h3', hp0, hp2, hp3]; ring
    have hsh_n : (73 / 576 : ℝ) * χ_p0 (T_neg z2) = -(s₂ + 1 / 2) + dv / 9 := by rw [hχn]; ring
    let z3 : Euc4 := WithLp.toLp 2 ![s₁, -(1 / 2) + dv / 9, -(9 * (s₂ + 1 / 2)) + dv, 9 * v₂]
    have h4 : τ_neg z2 = z3 := by
      have hTz1 : (T_neg z2) 1 = s₂ + 1 / 2 := by simp [T_neg, mkShift, z2, EuclideanSpace.single]
      have hlin := hτn0_lin (T_neg z2) (by rw [hTz1]; exact hs₂_fl)
        (by rw [hTz1, hsh_n]; change |s₂ + 1 / 2 + (-(s₂ + 1 / 2) + dv / 9)| ≤ 35 / 288
            rw [show s₂ + 1 / 2 + (-(s₂ + 1 / 2) + dv / 9) = dv / 9 by ring, abs_div,
              abs_of_pos (by norm_num : (0 : ℝ) < 9)]; linarith)
      change T_neg.symm (τn0 (T_neg z2)) = z3
      rw [hlin, hsh_n, Homeomorph.symm_apply_eq]
      ext k; fin_cases k <;> (simp [T_neg, mkShift, z2, z3, EuclideanSpace.single]; try ring)
    have h5 : ψ_uPos z3 = z3 := (huP_fix' z3 (Or.inr (Or.inl (by
      change (1 / 4096 : ℝ) ≤ |(-(1 / 2) + dv / 9) - 1 / 2|
      rw [abs_of_neg (by linarith [(abs_le.mp hdv).2])]; linarith [(abs_le.mp hdv).2])))).1
    have hχuN : mkUChi (-(1 / 2)) z3 = 4096 * (dv / 9) := by
      have h0 : z3 0 = s₁ := rfl
      have h1' : z3 1 - -(1 / 2 : ℝ) = dv / 9 := by change -(1 / 2) + dv / 9 - -(1 / 2) = _; ring
      have h3' : z3 3 = 9 * v₂ := rfl
      have hdv9 : |dv / 9| ≤ 1 / 8192 := by rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 9)]; linarith
      have hp0 := swBBPushPlateau1D_one_of_le (a := 1 / 16) (b := 1 / 8) (by norm_num) (by norm_num) hs₁
      have hp1 := swBBPushPlateau1D_one_of_le (a := 1 / 8192) (b := 1 / 4096) (by norm_num) (by norm_num) hdv9
      have hp3 := swBBPushPlateau1D_one_of_le (a := 9 / 8) (b := 19 / 16) (by norm_num) (by norm_num) h9v2
      dsimp only [mkUChi]; rw [h0, h1', h3', hp0, hp1, hp3]; ring
    let z4 : Euc4 := WithLp.toLp 2 ![s₁, -(1 / 2) + dv / 9, -(9 * (s₂ + 1 / 2)), 9 * v₂]
    have h6 : ψ_uNeg z3 = z4 := by
      have hlin := huN_lin z3 hv1_le (by
        rw [hχuN]; change |-(9 * (s₂ + 1 / 2)) + dv + -(9 / 4096) * (4096 * (dv / 9))| ≤ 137 / 128
        rw [show -(9 * (s₂ + 1 / 2)) + dv + -(9 / 4096) * (4096 * (dv / 9)) = -(9 * (s₂ + 1 / 2)) by ring,
          abs_neg, abs_mul, abs_of_pos (by norm_num)]; linarith)
      rw [hlin, hχuN]; ext k; fin_cases k <;> (simp [z3, z4, EuclideanSpace.single]; try ring)
    change ψ_uNeg (ψ_uPos (τ_neg (τ_pos (Φ_st (σ _))))) = z4
    rw [h1, h2, h3, h4, h5, h6]
  refine ⟨Φ, huN_cd.comp (huP_cd.comp hΦ_pre_cd), hΦ_pre_symm.comp (huP_symm.comp huN_symm),
    ?_, hflP_inv, hflN_inv, hmid_eq, hFlP_exact, hFlN_exact, ?_⟩
  · -- Support outside `B_supp = {|z 0| < 1/8, |z 1| < 5/8, |z 2| < 73/64, |z 3| < 19/16}`:
    intro z hz
    have h1 := hσ_fix z (by
      rcases hz with h | h | h | h
      · left; dsimp only [χ₁]; rw [swBBPushPlateau1D_zero_of_ge (by norm_num : (0 : ℝ) ≤ 1 / 16) (by norm_num) h]; ring
      · left; dsimp only [χ₁]; rw [swBBPushS2Bump_zero_of_ge (by norm_num : (0 : ℝ) < 1 / 72) (by norm_num) h]; ring
      · right; exact h
      · left; dsimp only [χ₁]; rw [swBBPushPlateau1D_zero_of_ge (a := 1 / 8) (b := 1 / 4) (by norm_num) (by norm_num) (by linarith)]; ring)
    have h2 := hst_fix z (by
      rcases hz with h | h | h | h
      · left; dsimp only [β₂]; rw [swBBPushPlateau1D_zero_of_ge (by norm_num : (0 : ℝ) ≤ 1 / 16) (by norm_num) h]; ring
      · left
        have hp : (1 / 8 : ℝ) ≤ |z 1 - 1 / 2| := by
          rcases le_abs.mp h with h' | h'; · rw [abs_of_nonneg (by linarith)]; linarith
          · rw [abs_of_neg (by linarith)]; linarith
        have hn : (1 / 8 : ℝ) ≤ |z 1 + 1 / 2| := by
          rcases le_abs.mp h with h' | h'; · rw [abs_of_nonneg (by linarith)]; linarith
          · rw [abs_of_neg (by linarith)]; linarith
        dsimp only [β₂, flCut]
        rw [swBBPushPlateau1D_zero_of_ge (by norm_num : (0 : ℝ) ≤ 35 / 288) (by norm_num) hp,
          swBBPushPlateau1D_zero_of_ge (by norm_num : (0 : ℝ) ≤ 35 / 288) (by norm_num) hn]; ring
      · left; dsimp only [β₂]; rw [swBBPushPlateau1D_zero_of_ge (by norm_num : (0 : ℝ) ≤ 9 / 8) (by norm_num) h]; ring
      · right; exact h)
    have h3 := hτp_fix z (by
      rcases hz with h | h | h | h
      · exact Or.inl h
      · refine Or.inr (Or.inl ?_); rcases le_abs.mp h with h' | h'
        · rw [abs_of_nonneg (by linarith)]; linarith
        · rw [abs_of_neg (by linarith)]; linarith
      · exact Or.inr (Or.inr (Or.inl h))
      · exact Or.inr (Or.inr (Or.inr h)))
    have h4 := hτn_fix z (by
      rcases hz with h | h | h | h
      · exact Or.inl h
      · refine Or.inr (Or.inl ?_); rcases le_abs.mp h with h' | h'
        · rw [abs_of_nonneg (by linarith)]; linarith
        · rw [abs_of_neg (by linarith)]; linarith
      · exact Or.inr (Or.inr (Or.inl h))
      · exact Or.inr (Or.inr (Or.inr h)))
    have h5 := huP_fix' z (by
      rcases hz with h | h | h | h
      · exact Or.inl h
      · refine Or.inr (Or.inl ?_); rcases le_abs.mp h with h' | h'
        · rw [abs_of_nonneg (by linarith)]; linarith
        · rw [abs_of_neg (by linarith)]; linarith
      · exact Or.inr (Or.inr (Or.inl (by linarith)))
      · exact Or.inr (Or.inr (Or.inr h)))
    have h6 := huN_fix' z (by
      rcases hz with h | h | h | h
      · exact Or.inl h
      · refine Or.inr (Or.inl ?_); rcases le_abs.mp h with h' | h'
        · rw [abs_of_nonneg (by linarith)]; linarith
        · rw [abs_of_neg (by linarith)]; linarith
      · exact Or.inr (Or.inr (Or.inl (by linarith)))
      · exact Or.inr (Or.inr (Or.inr h)))
    exact ⟨by change ψ_uNeg (ψ_uPos (τ_neg (τ_pos (Φ_st (σ z))))) = z; rw [h1.1, h2.1, h3.1, h4.1, h5.1, h6.1],
           by change σ.symm (Φ_st.symm (τ_pos.symm (τ_neg.symm (ψ_uPos.symm (ψ_uNeg.symm z))))) = z
              rw [h6.2, h5.2, h4.2, h3.2, h2.2, h1.2]⟩
  · -- Kept 2D core (`s₁ = 0, dv = 0`) outside the two excised `(17/16)` discs:
    intro s₂ v₂ hv₂ houtP houtN
    let z0 : Euc4 := WithLp.toLp 2 ![(0 : ℝ), s₂, 9 / 8, v₂]
    dsimp only
    by_cases hmid : |s₂| ≤ 3 / 8
    · have heq := hmid_eq 0 s₂ 0 v₂ (by norm_num) hmid (by norm_num) hv₂
      simp only [add_zero] at heq; rw [heq]
      refine ⟨?_, Or.inr hv₂, Or.inl rfl⟩
      have hsq := swMultiGlue05_snd_norm_sq (WithLp.toLp 2 ![(0 : ℝ), s₂, -(9 / 8), v₂])
      change ‖euc4SndCLM _‖ ^ 2 = (-(9 / 8)) ^ 2 + v₂ ^ 2 at hsq
      nlinarith [norm_nonneg (euc4SndCLM (WithLp.toLp 2 ![(0 : ℝ), s₂, -(9 / 8), v₂])), sq_nonneg v₂]
    · by_cases hout : 5 / 8 ≤ |s₂|
      · have hfix : Φ z0 = z0 := by
          have h1 := hσ_fix z0 (Or.inl (by dsimp only [χ₁]; rw [show z0 1 = s₂ from rfl,
            swBBPushS2Bump_zero_of_ge (by norm_num : (0 : ℝ) < 1 / 72) (by norm_num) hout]; ring))
          have hp : (1 / 8 : ℝ) ≤ |s₂ - 1 / 2| := by
            rcases le_abs.mp hout with h' | h'; · rw [abs_of_nonneg (by linarith)]; linarith
            · rw [abs_of_neg (by linarith)]; linarith
          have hn : (1 / 8 : ℝ) ≤ |s₂ + 1 / 2| := by
            rcases le_abs.mp hout with h' | h'; · rw [abs_of_nonneg (by linarith)]; linarith
            · rw [abs_of_neg (by linarith)]; linarith
          have h2 := hst_fix z0 (Or.inl (by dsimp only [β₂, flCut]; rw [show z0 1 = s₂ from rfl,
            swBBPushPlateau1D_zero_of_ge (by norm_num : (0 : ℝ) ≤ 35 / 288) (by norm_num) hp,
            swBBPushPlateau1D_zero_of_ge (by norm_num : (0 : ℝ) ≤ 35 / 288) (by norm_num) hn]; ring))
          have h3 := hτp_fix z0 (Or.inr (Or.inl hp))
          have h4 := hτn_fix z0 (Or.inr (Or.inl hn))
          have h5 := huP_fix' z0 (Or.inr (Or.inl (by change 1 / 4096 ≤ |s₂ - 1 / 2|; linarith)))
          have h6 := huN_fix' z0 (Or.inr (Or.inl (by change 1 / 4096 ≤ |s₂ + 1 / 2|; linarith)))
          change ψ_uNeg (ψ_uPos (τ_neg (τ_pos (Φ_st (σ z0))))) = z0
          rw [h1.1, h2.1, h3.1, h4.1, h5.1, h6.1]
        rw [hfix]
        refine ⟨?_, Or.inr hv₂, Or.inr (by change 3 / 8 < |s₂|; linarith)⟩
        have hsq := swMultiGlue05_snd_norm_sq z0
        change ‖euc4SndCLM z0‖ ^ 2 = (9 / 8) ^ 2 + v₂ ^ 2 at hsq
        nlinarith [norm_nonneg (euc4SndCLM z0), sq_nonneg v₂]
      · push Not at hmid hout
        -- Inside one of the two flank strips `3/8 < |s₂| < 5/8`:
        have hfl_band : 3 / 8 < |Φ z0 1| ∧ |Φ z0 1| < 5 / 8 := by
          rcases lt_or_ge (0 : ℝ) s₂ with hp | hn
          · rw [abs_of_pos hp] at hmid hout
            have h := abs_lt.mp (hflP_inv z0 (abs_lt.mpr ⟨by change -(1 / 8) < s₂ - 1 / 2; linarith, by change s₂ - 1 / 2 < 1 / 8; linarith⟩))
            rw [abs_of_pos (by linarith)]; exact ⟨by linarith, by linarith⟩
          · rw [abs_of_nonpos hn] at hmid hout
            have h := abs_lt.mp (hflN_inv z0 (abs_lt.mpr ⟨by change -(1 / 8) < s₂ + 1 / 2; linarith, by change s₂ + 1 / 2 < 1 / 8; linarith⟩))
            rw [abs_of_neg (by linarith)]; exact ⟨by linarith, by linarith⟩
        refine ⟨?_, Or.inl ⟨hfl_band.1.le, hfl_band.2.le⟩, Or.inr hfl_band.1⟩
        -- Prove `17/16 < ‖euc4SndCLM (Φ z0)‖`:
        by_cases hP_in : |s₂ - 1 / 2| ≤ 17 / 144 + 1 / 2048 ∧ |v₂| ≤ 17 / 144 + 1 / 2048
        · have heq := hFlP_exact 0 s₂ 0 v₂ (by norm_num) (by norm_num) hP_in.1 hP_in.2
          simp only [add_zero, zero_div, sub_zero] at heq; rw [heq]
          have hsq := swMultiGlue05_snd_norm_sq (WithLp.toLp 2 ![(0 : ℝ), 1 / 2, 9 * (s₂ - 1 / 2), 9 * v₂])
          change ‖euc4SndCLM _‖ ^ 2 = (9 * (s₂ - 1 / 2)) ^ 2 + (9 * v₂) ^ 2 at hsq
          have hgt : (17 / 16 : ℝ) ^ 2 < (9 * (s₂ - 1 / 2)) ^ 2 + (9 * v₂) ^ 2 := by
            rcases houtP with h | h
            · have : (17 / 16 : ℝ) ^ 2 < (9 * (s₂ - 1 / 2)) ^ 2 := by
                rw [← sq_abs (9 * (s₂ - 1 / 2)), abs_mul, abs_of_pos (by norm_num)]; nlinarith [abs_nonneg (s₂ - 1 / 2)]
              nlinarith [sq_nonneg (9 * v₂)]
            · exact h
          nlinarith [norm_nonneg (euc4SndCLM (WithLp.toLp 2 ![(0 : ℝ), 1 / 2, 9 * (s₂ - 1 / 2), 9 * v₂]))]
        · by_cases hN_in : |s₂ + 1 / 2| ≤ 17 / 144 + 1 / 2048 ∧ |v₂| ≤ 17 / 144 + 1 / 2048
          · have heq := hFlN_exact 0 s₂ 0 v₂ (by norm_num) (by norm_num) hN_in.1 hN_in.2
            simp only [add_zero, zero_div] at heq; rw [heq]
            have hsq := swMultiGlue05_snd_norm_sq (WithLp.toLp 2 ![(0 : ℝ), -(1 / 2), -(9 * (s₂ + 1 / 2)), 9 * v₂])
            change ‖euc4SndCLM _‖ ^ 2 = (-(9 * (s₂ + 1 / 2))) ^ 2 + (9 * v₂) ^ 2 at hsq
            have hgt : (17 / 16 : ℝ) ^ 2 < (-(9 * (s₂ + 1 / 2))) ^ 2 + (9 * v₂) ^ 2 := by
              rw [neg_sq]; rcases houtN with h | h
              · have : (17 / 16 : ℝ) ^ 2 < (9 * (s₂ + 1 / 2)) ^ 2 := by
                  rw [← sq_abs (9 * (s₂ + 1 / 2)), abs_mul, abs_of_pos (by norm_num)]; nlinarith [abs_nonneg (s₂ + 1 / 2)]
                nlinarith [sq_nonneg (9 * v₂)]
              · exact h
            nlinarith [norm_nonneg (euc4SndCLM (WithLp.toLp 2 ![(0 : ℝ), -(1 / 2), -(9 * (s₂ + 1 / 2)), 9 * v₂]))]
          · -- Outside both unsheared collars: prove `(35/32)^2 < (Φ_pre z0 2)^2 + (Φ_pre z0 3)^2` OR direct `z 1 = ±1/2`!
            have hpre_v1 : (Φ_pre z0) 2 = 9 / 8 - (9 / 4 : ℝ) * swBBPushS2Bump (1 / 72) s₂ := by
              change (τ_neg (τ_pos (Φ_st (σ z0)))) 2 = _
              rw [hτ_keep _ 2 (by decide), hst_oth _ 2 (by decide)]
              have hσ := hσ_sheet 0 s₂ 0 v₂ (by norm_num) (by norm_num) hv₂
              simp only [add_zero] at hσ; rw [hσ]; rfl
            -- Check whether `ψ_uPos`/`ψ_uNeg` preserves `(17/16)^2 < snd^2`:
            have hUn_step : ∀ w : Euc4, (35 / 32 : ℝ) ^ 2 < (w 2) ^ 2 + (w 3) ^ 2 →
                (17 / 16 : ℝ) < ‖euc4SndCLM (ψ_uNeg (ψ_uPos w))‖ := fun w hw => by
              have hsq := swMultiGlue05_snd_norm_sq (ψ_uNeg (ψ_uPos w))
              by_cases hP1 : |w 1 - 1 / 2| < 1 / 4096
              · have hN1 : (1 / 4096 : ℝ) ≤ |(ψ_uPos w) 1 + 1 / 2| := by
                  rw [huP_oth w 1 (by decide)]
                  have := (abs_lt.mp hP1).1; rw [abs_of_pos (by linarith)]; linarith
                rw [(huN_fix' _ (Or.inr (Or.inl hN1))).1] at hsq ⊢
                have hgt := swMultiGlue05_unshear_preserves_gt huP_oth
                  (fun x t => by simp [mkUChi, EuclideanSpace.single]) (hmkUChi_bd (1 / 2)) (by norm_num) huP_lin w hw
                nlinarith [norm_nonneg (euc4SndCLM (ψ_uPos w))]
              · rw [(huP_fix' w (Or.inr (Or.inl (not_lt.mp hP1)))).1] at hsq ⊢
                have hgt := swMultiGlue05_unshear_preserves_gt huN_oth
                  (fun x t => by simp [mkUChi, EuclideanSpace.single]) (hmkUChi_bd (-(1 / 2))) (by norm_num) huN_lin w hw
                nlinarith [norm_nonneg (euc4SndCLM (ψ_uNeg w))]
            -- Now prove `(35/32)^2 < (Φ_pre z0 2)^2 + (Φ_pre z0 3)^2` OR direct `z 1 = ±1/2` (so unshear = id):
            by_cases hflP : |s₂ - 1 / 2| ≤ 35 / 288
            · have hv1_eq : (Φ_pre z0) 2 = 9 * (s₂ - 1 / 2) := by
                rw [hpre_v1, swBBPushS2Bump_linear_pos (by norm_num) (by norm_num) (by linarith : |s₂ - 1 / 2| ≤ (1 - 2 * (1 / 72)) / 8)]; ring
              have hfl_n : (1 / 8 : ℝ) ≤ |s₂ + 1 / 2| := by
                have := (abs_le.mp hflP).1; rw [abs_of_nonneg (by linarith)]; linarith
              have hv1_le : |9 * (s₂ - 1 / 2)| ≤ 9 / 8 := by
                rw [abs_mul, abs_of_pos (by norm_num)]; linarith
              have hβ : β₂ (WithLp.toLp 2 ![(0 : ℝ), s₂, 9 * (s₂ - 1 / 2), v₂]) = 1 := by
                have hp0 := swBBPushPlateau1D_one_of_le (a := 1 / 16) (b := 1 / 8) (by norm_num) (by norm_num) (by norm_num : |(0 : ℝ)| ≤ 1 / 16)
                have hp1 := swBBPushPlateau1D_one_of_le (a := 35 / 288) (b := 1 / 8) (by norm_num) (by norm_num) hflP
                have hp2 := swBBPushPlateau1D_zero_of_ge (a := 35 / 288) (b := 1 / 8) (by norm_num) (by norm_num) hfl_n
                have hp3 := swBBPushPlateau1D_one_of_le (a := 9 / 8) (b := 73 / 64) (by norm_num) (by norm_num) hv1_le
                dsimp only [β₂, flCut]; simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
                  Matrix.head_cons, Matrix.tail_cons, hp0, hp1, hp2, hp3, add_zero, mul_one]
              have hpre_v2 : (Φ_pre z0) 3 = 9 * v₂ := by
                change (τ_neg (τ_pos (Φ_st (σ z0)))) 3 = _
                rw [hτ_keep _ 3 (by decide)]
                have hσ := hσ_sheet 0 s₂ 0 v₂ (by norm_num) (by norm_num) hv₂
                simp only [add_zero] at hσ; rw [hσ, swBBPushS2Bump_linear_pos (by norm_num) (by norm_num) (by linarith : |s₂ - 1 / 2| ≤ (1 - 2 * (1 / 72)) / 8)]
                have h9 : (9 / 8 : ℝ) - 9 / 4 * (1 / 2 - 4 * (s₂ - 1 / 2)) = 9 * (s₂ - 1 / 2) := by ring
                rw [h9, hst_lin _ hβ (by change |v₂| ≤ (1 / 9 : ℝ) * (9 / 8); linarith)]
                simp [EuclideanSpace.single]; ring
              -- On `|s₂ - 1/2| ≤ 35/288`, `τ_pos` sends `Φ_pre z0 1 = 1/2` (so `ψ_uPos = id`, `ψ_uNeg = id`)!
              have hpre_s2 : (Φ_pre z0) 1 = 1 / 2 := by
                let z2 : Euc4 := WithLp.toLp 2 ![(0 : ℝ), s₂, 9 * (s₂ - 1 / 2), 9 * v₂]
                have hst_eq : Φ_st (σ z0) = z2 := by
                  have hσ := hσ_sheet 0 s₂ 0 v₂ (by norm_num) (by norm_num) hv₂
                  simp only [add_zero] at hσ; rw [hσ, swBBPushS2Bump_linear_pos (by norm_num) (by norm_num) (by linarith : |s₂ - 1 / 2| ≤ (1 - 2 * (1 / 72)) / 8)]
                  have h9 : (9 / 8 : ℝ) - 9 / 4 * (1 / 2 - 4 * (s₂ - 1 / 2)) = 9 * (s₂ - 1 / 2) := by ring
                  rw [h9, hst_lin _ hβ (by change |v₂| ≤ (1 / 9 : ℝ) * (9 / 8); linarith)]
                  ext k; fin_cases k <;> (simp [z2, EuclideanSpace.single]; try ring)
                have hχp : χ_p0 (T_pos z2) = (9 * (s₂ - 1 / 2)) / (73 / 64) := by
                  have h0 : (T_pos z2) 0 = 0 := by simp [T_pos, mkShift, z2, EuclideanSpace.single]
                  have h2' : (T_pos z2) 2 = 9 * (s₂ - 1 / 2) := by simp [T_pos, mkShift, z2, EuclideanSpace.single]
                  have h3' : (T_pos z2) 3 = 9 * v₂ := by simp [T_pos, mkShift, z2, EuclideanSpace.single]
                  have hv1_35 : |9 * (s₂ - 1 / 2)| ≤ 35 / 32 := by rw [abs_mul, abs_of_pos (by norm_num)]; linarith
                  have h9v : |9 * v₂| ≤ 9 / 8 := by rw [abs_mul, abs_of_pos (by norm_num)]; linarith
                  have hp0 := swBBPushPlateau1D_one_of_le (a := 1 / 16) (b := 1 / 8) (by norm_num) (by norm_num) (by norm_num : |(0 : ℝ)| ≤ 1 / 16)
                  have hp2 := swBBPushPlateau1D_one_of_le (a := 35 / 32) (b := 73 / 64) (by norm_num) (by norm_num) hv1_35
                  have hp3 := swBBPushPlateau1D_one_of_le (a := 9 / 8) (b := 19 / 16) (by norm_num) (by norm_num) h9v
                  dsimp only [χ_p0]; rw [h0, h2', h3', hp0, hp2, hp3]; ring
                have hsh_p : (-(73 / 576 : ℝ)) * χ_p0 (T_pos z2) = -(s₂ - 1 / 2) := by rw [hχp]; ring
                have hτp_eq : τ_pos z2 = WithLp.toLp 2 ![(0 : ℝ), 1 / 2, 9 * (s₂ - 1 / 2), 9 * v₂] := by
                  have hTz1 : (T_pos z2) 1 = s₂ - 1 / 2 := by simp [T_pos, mkShift, z2, EuclideanSpace.single]; ring
                  have hlin := hτp0_lin (T_pos z2) (by rw [hTz1]; exact hflP)
                    (by rw [hTz1, hsh_p, add_neg_cancel, abs_zero]; norm_num)
                  change T_pos.symm (τp0 (T_pos z2)) = _
                  rw [hlin, hsh_p, Homeomorph.symm_apply_eq]
                  ext k; fin_cases k <;> (simp [T_pos, mkShift, z2, EuclideanSpace.single]; try ring)
                change (τ_neg (τ_pos (Φ_st (σ z0)))) 1 = 1 / 2
                rw [hst_eq, hτp_eq, (hτn_fix _ (Or.inr (Or.inl (by norm_num)))).1]; rfl
              have hψ_id : ψ_uNeg (ψ_uPos (Φ_pre z0)) = Φ_pre z0 := by
                have h1 : ψ_uPos (Φ_pre z0) = Φ_pre z0 :=
                  (huP_fix (Φ_pre z0) (Or.inl (by simp [mkUChi, hpre_s2]))).1
                rw [h1]
                exact (huN_fix' (Φ_pre z0) (Or.inr (Or.inl (by rw [hpre_s2]; norm_num)))).1
              change (17 / 16 : ℝ) < ‖euc4SndCLM (ψ_uNeg (ψ_uPos (Φ_pre z0)))‖
              rw [hψ_id]
              have hsq := swMultiGlue05_snd_norm_sq (Φ_pre z0)
              rw [hv1_eq, hpre_v2] at hsq
              have hgt : (17 / 16 : ℝ) ^ 2 < (9 * (s₂ - 1 / 2)) ^ 2 + (9 * v₂) ^ 2 := by
                rcases houtP with h | h
                · have : (17 / 16 : ℝ) ^ 2 < (9 * (s₂ - 1 / 2)) ^ 2 := by
                    rw [← sq_abs (9 * (s₂ - 1 / 2)), abs_mul, abs_of_pos (by norm_num)]; nlinarith [abs_nonneg (s₂ - 1 / 2)]
                  nlinarith [sq_nonneg (9 * v₂)]
                · exact h
              nlinarith [norm_nonneg (euc4SndCLM (Φ_pre z0))]
            · by_cases hflN : |s₂ + 1 / 2| ≤ 35 / 288
              · have hv1_eq : (Φ_pre z0) 2 = -(9 * (s₂ + 1 / 2)) := by
                  rw [hpre_v1, swBBPushS2Bump_linear_neg (by norm_num) (by norm_num) (by linarith : |s₂ + 1 / 2| ≤ (1 - 2 * (1 / 72)) / 8)]; ring
                have hfl_p : (1 / 8 : ℝ) ≤ |s₂ - 1 / 2| := by
                  have := (abs_le.mp hflN).2; rw [abs_of_neg (by linarith)]; linarith
                have hv1_le : |-(9 * (s₂ + 1 / 2))| ≤ 9 / 8 := by
                  rw [abs_neg, abs_mul, abs_of_pos (by norm_num)]; linarith
                have hβ : β₂ (WithLp.toLp 2 ![(0 : ℝ), s₂, -(9 * (s₂ + 1 / 2)), v₂]) = 1 := by
                  have hp0 := swBBPushPlateau1D_one_of_le (a := 1 / 16) (b := 1 / 8) (by norm_num) (by norm_num) (by norm_num : |(0 : ℝ)| ≤ 1 / 16)
                  have hp1 := swBBPushPlateau1D_zero_of_ge (a := 35 / 288) (b := 1 / 8) (by norm_num) (by norm_num) hfl_p
                  have hp2 := swBBPushPlateau1D_one_of_le (a := 35 / 288) (b := 1 / 8) (by norm_num) (by norm_num) hflN
                  have hp3 := swBBPushPlateau1D_one_of_le (a := 9 / 8) (b := 73 / 64) (by norm_num) (by norm_num) hv1_le
                  dsimp only [β₂, flCut]; simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
                    Matrix.head_cons, Matrix.tail_cons, hp0, hp1, hp2, hp3, zero_add, mul_one]
                have hpre_v2 : (Φ_pre z0) 3 = 9 * v₂ := by
                  change (τ_neg (τ_pos (Φ_st (σ z0)))) 3 = _
                  rw [hτ_keep _ 3 (by decide)]
                  have hσ := hσ_sheet 0 s₂ 0 v₂ (by norm_num) (by norm_num) hv₂
                  simp only [add_zero] at hσ; rw [hσ, swBBPushS2Bump_linear_neg (by norm_num) (by norm_num) (by linarith : |s₂ + 1 / 2| ≤ (1 - 2 * (1 / 72)) / 8)]
                  have h9 : (9 / 8 : ℝ) - 9 / 4 * (1 / 2 + 4 * (s₂ + 1 / 2)) = -(9 * (s₂ + 1 / 2)) := by ring
                  rw [h9, hst_lin _ hβ (by change |v₂| ≤ (1 / 9 : ℝ) * (9 / 8); linarith)]
                  simp [EuclideanSpace.single]; ring
                have hpre_s2 : (Φ_pre z0) 1 = -(1 / 2) := by
                  let z2 : Euc4 := WithLp.toLp 2 ![(0 : ℝ), s₂, -(9 * (s₂ + 1 / 2)), 9 * v₂]
                  have hst_eq : Φ_st (σ z0) = z2 := by
                    have hσ := hσ_sheet 0 s₂ 0 v₂ (by norm_num) (by norm_num) hv₂
                    simp only [add_zero] at hσ; rw [hσ, swBBPushS2Bump_linear_neg (by norm_num) (by norm_num) (by linarith : |s₂ + 1 / 2| ≤ (1 - 2 * (1 / 72)) / 8)]
                    have h9 : (9 / 8 : ℝ) - 9 / 4 * (1 / 2 + 4 * (s₂ + 1 / 2)) = -(9 * (s₂ + 1 / 2)) := by ring
                    rw [h9, hst_lin _ hβ (by change |v₂| ≤ (1 / 9 : ℝ) * (9 / 8); linarith)]
                    ext k; fin_cases k <;> (simp [z2, EuclideanSpace.single]; try ring)
                  have hτp_id : τ_pos z2 = z2 := (hτp_fix z2 (Or.inr (Or.inl hfl_p))).1
                  have hχn : χ_p0 (T_neg z2) = (-(9 * (s₂ + 1 / 2))) / (73 / 64) := by
                    have h0 : (T_neg z2) 0 = 0 := by simp [T_neg, mkShift, z2, EuclideanSpace.single]
                    have h2' : (T_neg z2) 2 = -(9 * (s₂ + 1 / 2)) := by simp [T_neg, mkShift, z2, EuclideanSpace.single]
                    have h3' : (T_neg z2) 3 = 9 * v₂ := by simp [T_neg, mkShift, z2, EuclideanSpace.single]
                    have hv1_35 : |-(9 * (s₂ + 1 / 2))| ≤ 35 / 32 := by rw [abs_neg, abs_mul, abs_of_pos (by norm_num)]; linarith
                    have h9v : |9 * v₂| ≤ 9 / 8 := by rw [abs_mul, abs_of_pos (by norm_num)]; linarith
                    have hp0 := swBBPushPlateau1D_one_of_le (a := 1 / 16) (b := 1 / 8) (by norm_num) (by norm_num) (by norm_num : |(0 : ℝ)| ≤ 1 / 16)
                    have hp2 := swBBPushPlateau1D_one_of_le (a := 35 / 32) (b := 73 / 64) (by norm_num) (by norm_num) hv1_35
                    have hp3 := swBBPushPlateau1D_one_of_le (a := 9 / 8) (b := 19 / 16) (by norm_num) (by norm_num) h9v
                    dsimp only [χ_p0]; rw [h0, h2', h3', hp0, hp2, hp3]; ring
                  have hsh_n : (73 / 576 : ℝ) * χ_p0 (T_neg z2) = -(s₂ + 1 / 2) := by rw [hχn]; ring
                  have hτn_eq : τ_neg z2 = WithLp.toLp 2 ![(0 : ℝ), -(1 / 2), -(9 * (s₂ + 1 / 2)), 9 * v₂] := by
                    have hTz1 : (T_neg z2) 1 = s₂ + 1 / 2 := by simp [T_neg, mkShift, z2, EuclideanSpace.single]
                    have hlin := hτn0_lin (T_neg z2) (by rw [hTz1]; exact hflN)
                      (by rw [hTz1, hsh_n, add_neg_cancel, abs_zero]; norm_num)
                    change T_neg.symm (τn0 (T_neg z2)) = _
                    rw [hlin, hsh_n, Homeomorph.symm_apply_eq]
                    ext k; fin_cases k <;> simp [T_neg, mkShift, z2, EuclideanSpace.single]
                  change (τ_neg (τ_pos (Φ_st (σ z0)))) 1 = -(1 / 2)
                  rw [hst_eq, hτp_id, hτn_eq]; rfl
                have hψ_id : ψ_uNeg (ψ_uPos (Φ_pre z0)) = Φ_pre z0 := by
                  have h1 : ψ_uPos (Φ_pre z0) = Φ_pre z0 :=
                    (huP_fix' (Φ_pre z0) (Or.inr (Or.inl (by rw [hpre_s2]; norm_num)))).1
                  rw [h1]
                  exact (huN_fix (Φ_pre z0) (Or.inl (by simp [mkUChi, hpre_s2]))).1
                change (17 / 16 : ℝ) < ‖euc4SndCLM (ψ_uNeg (ψ_uPos (Φ_pre z0)))‖
                rw [hψ_id]
                have hsq := swMultiGlue05_snd_norm_sq (Φ_pre z0)
                rw [hv1_eq, hpre_v2] at hsq
                have hgt : (17 / 16 : ℝ) ^ 2 < (-(9 * (s₂ + 1 / 2))) ^ 2 + (9 * v₂) ^ 2 := by
                  rw [neg_sq]; rcases houtN with h | h
                  · have : (17 / 16 : ℝ) ^ 2 < (9 * (s₂ + 1 / 2)) ^ 2 := by
                      rw [← sq_abs (9 * (s₂ + 1 / 2)), abs_mul, abs_of_pos (by norm_num)]; nlinarith [abs_nonneg (s₂ + 1 / 2)]
                    nlinarith [sq_nonneg (9 * v₂)]
                  · exact h
                nlinarith [norm_nonneg (euc4SndCLM (Φ_pre z0))]
              · -- Strictly outside both linear flank windows: `|(Φ_pre z0) 2| ≥ 35/32`, so `hUn_step` applies!
                push Not at hflP hflN
                have hgap := swBBPushS2Bump_outside_flanks (by norm_num : (0 : ℝ) < 1 / 72) (by norm_num)
                  (by convert hflP using 1; norm_num) (by convert hflN using 1; norm_num)
                have hge35 : (35 / 32 : ℝ) ≤ |(Φ_pre z0) 2| := by
                  rw [hpre_v1, show 9 / 8 - (9 / 4 : ℝ) * swBBPushS2Bump (1 / 72) s₂ =
                    (9 / 8 : ℝ) * (1 - 2 * swBBPushS2Bump (1 / 72) s₂) by ring, abs_mul, abs_of_pos (by norm_num)]
                  linarith
                by_cases hgt35 : (35 / 32 : ℝ) < |(Φ_pre z0) 2|
                · exact hUn_step (Φ_pre z0) (by
                    have hsq : (35 / 32 : ℝ) ^ 2 < ((Φ_pre z0) 2) ^ 2 := by
                      rw [← sq_abs ((Φ_pre z0) 2)]; nlinarith [abs_nonneg ((Φ_pre z0) 2)]
                    nlinarith [sq_nonneg ((Φ_pre z0) 3)])
                · -- Exact boundary `|(Φ_pre z0) 2| = 35/32`: BOTH `ψ_uPos` & `ψ_uNeg` fix `35/32 ≤ |z 2|`!
                  have hψ_id : ψ_uNeg (ψ_uPos (Φ_pre z0)) = Φ_pre z0 := by
                    rw [(huP_fix' _ (Or.inr (Or.inr (Or.inl hge35)))).1,
                      (huN_fix' _ (Or.inr (Or.inr (Or.inl hge35)))).1]
                  change (17 / 16 : ℝ) < ‖euc4SndCLM (ψ_uNeg (ψ_uPos (Φ_pre z0)))‖
                  rw [hψ_id]
                  have hsq := swMultiGlue05_snd_norm_sq (Φ_pre z0)
                  have h2s : (35 / 32 : ℝ) ^ 2 ≤ ((Φ_pre z0) 2) ^ 2 := by
                    rw [← sq_abs ((Φ_pre z0) 2)]; nlinarith [abs_nonneg ((Φ_pre z0) 2)]
                  nlinarith [norm_nonneg (euc4SndCLM (Φ_pre z0)), sq_nonneg ((Φ_pre z0) 3)]

end UnshearedModel2HitFinger

#print axioms swMultiGlue05_flankSafe_unsheared_model2HitFinger

end Poincare4DModern.Core
