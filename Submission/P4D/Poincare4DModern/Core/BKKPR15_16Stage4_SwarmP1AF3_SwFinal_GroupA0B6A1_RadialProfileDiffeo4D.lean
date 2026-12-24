/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_SwFinal_GroupA0B6A0_Radial1DDown4D

set_option maxSynthPendingDepth 3

noncomputable section


/-!
# Endgame Group A0B6A1: 4D Smooth Radial Profile Diffeomorphism (`SwFinal_GroupA0B6A1`)
(`BKKPR15_16Stage4_SwarmP1AF3_SwFinal_GroupA0B6A1_RadialProfileDiffeo4D`)

Builds the 4D smooth radial profile diffeomorphism `R_down` compressing
`[(17/16)², (17/16*(1+1/512))²]` into `[1 + δ/2, 1 + δ]` on the flank ends
`|z 1| ∈ [L - 1/8, L + 1/32]` while fixing the middle back arc `|z 1| ≤ L - 5/32`,
the torus interior `‖snd4 z‖² ≤ 1 + δ/4`, and high radii `‖snd4 z‖² ≥ 2*(1132/1000) - (1 + δ/4)`.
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

section BackSwapRadialProfile

/-- 4D smooth radial profile diffeomorphism `R_down` compressing `[(17/16)², (17/16*(1+1/512))²]`
into `[1 + δ/2, 1 + δ]` near `|z 1| ∈ [L - 1/8, L + 1/32]`, equal to `id` on `|z 1| ≤ L - 5/32`,
on `‖snd4 z‖² ≤ 1 + δ/4`, and on `‖snd4 z‖² ≥ 2 * (1132/1000) - (1 + δ/4)`. -/
theorem swFinalGroupA0B6A1_radial_profile_diffeo {L δ : ℝ} (hL : 1 / 4 ≤ L) (hδ0 : 0 < δ) (hδ64 : δ ≤ 1 / 64) :
    let s_lo : ℝ := 1 + δ / 4
    let s_hi : ℝ := 2 * (1132 / 1000 : ℝ) - s_lo
    ∃ (R_down : SmoothEucDiffeo 4) (h_down : ℝ → ℝ),
      StrictMono h_down ∧
      (∀ s, s ∈ Icc ((17 / 16 : ℝ) ^ 2) (((17 / 16 : ℝ) * (1 + 1 / 512)) ^ 2) →
        h_down s ∈ Icc (1 + δ / 2) (1 + δ)) ∧
      (∀ z : Euc4, (R_down.toEquiv z) 0 = z 0 ∧ (R_down.toEquiv z) 1 = z 1) ∧
      (∀ z : Euc4, (R_down.toEquiv.symm z) 0 = z 0 ∧ (R_down.toEquiv.symm z) 1 = z 1) ∧
      (∀ z : Euc4, (1 / 8 ≤ |z 0| ∨ |z 1| ≤ L - 5 / 32 ∨ L + 1 / 16 ≤ |z 1| ∨
        ‖euc4SndCLM z‖ ^ 2 ≤ s_lo ∨ s_hi ≤ ‖euc4SndCLM z‖ ^ 2) →
          R_down.toEquiv z = z ∧ R_down.toEquiv.symm z = z) ∧
      (∀ z : Euc4, |z 0| ≤ 1 / 16 → L - 1 / 8 ≤ |z 1| → |z 1| ≤ L + 1 / 32 →
        ‖euc4SndCLM (R_down.toEquiv z)‖ ^ 2 = h_down (‖euc4SndCLM z‖ ^ 2)) ∧
      (∀ z : Euc4, min (‖euc4SndCLM z‖ ^ 2) (h_down (‖euc4SndCLM z‖ ^ 2)) ≤ ‖euc4SndCLM (R_down.toEquiv z)‖ ^ 2) ∧
      (∀ (x y w₂ w₃ : ℝ), |x| ≤ 1 / 16 → L - 1 / 8 ≤ |y| → |y| ≤ L + 1 / 32 →
        s_lo < ‖euc4SndCLM (WithLp.toLp 2 ![x, y, w₂, w₃])‖ ^ 2 →
        ∃ μ > 0, R_down.toEquiv (WithLp.toLp 2 ![x, y, w₂, w₃]) = WithLp.toLp 2 ![x, y, μ * w₂, μ * w₃] ∧
          μ ^ 2 = h_down (w₂ ^ 2 + w₃ ^ 2) / (w₂ ^ 2 + w₃ ^ 2)) := by
  intro s_lo s_hi
  obtain ⟨h_down, ε_0, hε0_p, hε0_1, hhd_cd, hhd_der, hhd_id, hhd_comp, _, hhd_gt, _⟩ :=
    swFinalGroupA0B6A0_1d_radialSq_down hδ0 hδ64
  have hhd_mono : StrictMono h_down := strictMono_of_deriv_pos fun s => lt_of_lt_of_le hε0_p (hhd_der s)
  let β_x : ℝ → ℝ := swV3BGlue04Bump1D (-(1 / 16)) (1 / 16) (1 / 16)
  let β_yL : ℝ → ℝ := swV3BGlue04Bump1D (-L - 1 / 32) (-L + 1 / 8) (1 / 32)
  let β_yR : ℝ → ℝ := swV3BGlue04Bump1D (L - 1 / 8) (L + 1 / 32) (1 / 32)
  let β : ℝ → ℝ → ℝ := fun x y => β_x x * (β_yL y + β_yR y)
  have hβ_bd (x y : ℝ) : 0 ≤ β x y ∧ β x y ≤ 1 := by
    have hx := swV3BGlue04Bump1D_bounds (-(1 / 16)) (1 / 16) (1 / 16) x
    have hL_b := swV3BGlue04Bump1D_bounds (-L - 1 / 32) (-L + 1 / 8) (1 / 32) y
    have hR_b := swV3BGlue04Bump1D_bounds (L - 1 / 8) (L + 1 / 32) (1 / 32) y
    have hsum : β_yL y + β_yR y ≤ 1 := by
      by_cases hy0 : y ≤ 0
      · have hR0 : β_yR y = 0 := swV3BGlue04Bump1D_eq_zero (by norm_num) (Or.inl (by linarith))
        linarith
      · have hL0 : β_yL y = 0 := swV3BGlue04Bump1D_eq_zero (by norm_num) (Or.inr (by linarith))
        linarith
    exact ⟨mul_nonneg hx.1 (add_nonneg hL_b.1 hR_b.1),
      (mul_le_mul hx.2 hsum (add_nonneg hL_b.1 hR_b.1) zero_le_one).trans_eq (one_mul 1)⟩
  have hβ_one {x y : ℝ} (hx : |x| ≤ 1 / 16) (hy1 : L - 1 / 8 ≤ |y|) (hy2 : |y| ≤ L + 1 / 32) : β x y = 1 := by
    have hx1 : β_x x = 1 := swV3BGlue04Bump1D_eq_one (by norm_num) (abs_le.mp hx).1 (abs_le.mp hx).2
    have hsum : β_yL y + β_yR y = 1 := by
      rcases le_total 0 y with hy0 | hy0
      · rw [abs_of_nonneg hy0] at hy1 hy2
        have hL0 : β_yL y = 0 := swV3BGlue04Bump1D_eq_zero (by norm_num) (Or.inr (by linarith))
        have hR1 : β_yR y = 1 := swV3BGlue04Bump1D_eq_one (by norm_num) hy1 hy2
        linarith
      · rw [abs_of_nonpos hy0] at hy1 hy2
        have hR0 : β_yR y = 0 := swV3BGlue04Bump1D_eq_zero (by norm_num) (Or.inl (by linarith))
        have hL1 : β_yL y = 1 := swV3BGlue04Bump1D_eq_one (by norm_num) (by linarith) (by linarith)
        linarith
    simp [β, hx1, hsum]
  have hβ_zero {x y : ℝ} (h : 1 / 8 ≤ |x| ∨ |y| ≤ L - 5 / 32 ∨ L + 1 / 16 ≤ |y|) : β x y = 0 := by
    rcases h with hx | hy | hy
    · have : β_x x = 0 := swV3BGlue04Bump1D_eq_zero (by norm_num) (by rcases le_abs.mp hx with h | h <;> [right; left] <;> linarith)
      simp [β, this]
    · have hL0 : β_yL y = 0 := swV3BGlue04Bump1D_eq_zero (by norm_num) (Or.inr (by linarith [(abs_le.mp hy).1]))
      have hR0 : β_yR y = 0 := swV3BGlue04Bump1D_eq_zero (by norm_num) (Or.inl (by linarith [(abs_le.mp hy).2]))
      simp [β, hL0, hR0]
    · have hL0 : β_yL y = 0 := swV3BGlue04Bump1D_eq_zero (by norm_num) (by rcases le_abs.mp hy with h | h <;> [right; left] <;> linarith)
      have hR0 : β_yR y = 0 := swV3BGlue04Bump1D_eq_zero (by norm_num) (by rcases le_abs.mp hy with h | h <;> [right; left] <;> linarith)
      simp [β, hL0, hR0]
  have hproj (k : Fin 4) : ContDiff ℝ ∞ (fun z : Euc4 => z k) := (EuclideanSpace.proj (𝕜 := ℝ) k).contDiff
  have hβ_cd_4 : ContDiff ℝ ∞ (fun z : Euc4 => β (z 1) (z 2)) :=
    ((swV3BGlue04Bump1D_contDiff _ _ _).comp (hproj 1)).mul
      (((swV3BGlue04Bump1D_contDiff _ _ _).comp (hproj 2)).add ((swV3BGlue04Bump1D_contDiff _ _ _).comp (hproj 2)))
  let S_fn : ℝ → ℝ → ℝ → ℝ := fun x y s => (1 - β x y) * s + β x y * h_down s
  let G4 : Euc4 → Euc4 := fun w => WithLp.toLp 2 ![S_fn (w 1) (w 2) (w 0), w 1, w 2, w 3]
  have hG4_cd : ContDiff ℝ ∞ G4 :=
    (EuclideanSpace.equiv (Fin 4) ℝ).symm.toContinuousLinearEquiv.contDiff.comp (contDiff_pi.mpr fun i => by
      fin_cases i
      · exact ((contDiff_const.sub hβ_cd_4).mul (hproj 0)).add (hβ_cd_4.mul (hhd_cd.comp (hproj 0)))
      · exact hproj 1
      · exact hproj 2
      · exact hproj 3)
  have hG4_oth (w : Euc4) (k : Fin 4) (hk : k ≠ 0) : G4 w k = w k := by
    fin_cases k <;> first | rfl | exact (hk rfl).elim
  have hG4_der (w : Euc4) : ε_0 ≤ deriv (fun t : ℝ => G4 (w + t • EuclideanSpace.single 0 (1 : ℝ)) 0) 0 := by
    have hEq : (fun t : ℝ => G4 (w + t • EuclideanSpace.single 0 (1 : ℝ)) 0) =
        fun t => (1 - β (w 1) (w 2)) * (w 0 + t) + β (w 1) (w 2) * h_down (w 0 + t) := by
      funext t; simp [G4, S_fn, EuclideanSpace.single]
    rw [hEq]
    have hu : HasDerivAt (fun t : ℝ => w 0 + t) 1 0 := by simpa using (hasDerivAt_id (0 : ℝ)).const_add (w 0)
    have hh : HasDerivAt (fun t : ℝ => h_down (w 0 + t)) (deriv h_down (w 0)) 0 := by
      have h1 : HasDerivAt h_down (deriv h_down (w 0 + 0)) (w 0 + 0) :=
        (hhd_cd.differentiable (by simp) _).hasDerivAt
      simpa [Function.comp_def] using h1.comp (0 : ℝ) hu
    have hd := (hu.const_mul (1 - β (w 1) (w 2))).fun_add (hh.const_mul (β (w 1) (w 2)))
    rw [hd.deriv]; nlinarith [hβ_bd (w 1) (w 2), hhd_der (w 0)]
  obtain ⟨ΦG, hΦG_eq, _, hΦG_inv_cd⟩ := swBBPush_fiberwise_euc4_diffeo 0 hG4_cd hG4_oth hε0_p hG4_der
  have hΦG_inv_oth (w : Euc4) (k : Fin 4) (hk : k ≠ 0) : ΦG.symm w k = w k := by
    have := hG4_oth (ΦG.symm w) k hk; rw [← hΦG_eq, ΦG.apply_symm_apply] at this; exact this.symm
  let S_inv : ℝ → ℝ → ℝ → ℝ := fun x y s => (ΦG.symm (WithLp.toLp 2 ![s, x, y, 0])) 0
  have hSinv_L (x y s : ℝ) : S_inv x y (S_fn x y s) = s := by
    have h1 : ΦG (WithLp.toLp 2 ![s, x, y, 0]) = WithLp.toLp 2 ![S_fn x y s, x, y, 0] := by
      rw [hΦG_eq]; ext k; fin_cases k <;> rfl
    dsimp only [S_inv]; rw [← h1, ΦG.symm_apply_apply]; rfl
  have hSinv_R (x y s : ℝ) : S_fn x y (S_inv x y s) = s := by
    let w : Euc4 := WithLp.toLp 2 ![s, x, y, 0]
    have h1 := congrArg (fun u : Euc4 => u 0) (ΦG.apply_symm_apply w)
    rw [hΦG_eq] at h1
    have h11 : ΦG.symm w 1 = x := hΦG_inv_oth w 1 (by decide)
    have h12 : ΦG.symm w 2 = y := hΦG_inv_oth w 2 (by decide)
    change S_fn (ΦG.symm w 1) (ΦG.symm w 2) (ΦG.symm w 0) = s at h1
    rw [h11, h12] at h1; exact h1
  have hSfn_id (x y s : ℝ) (h : β x y = 0 ∨ s ≤ s_lo ∨ s_hi ≤ s) : S_fn x y s = s := by
    dsimp only [S_fn]; rcases h with h0 | hs
    · rw [h0]; ring
    · rw [hhd_id s hs]; ring
  have hSinv_id (x y s : ℝ) (h : β x y = 0 ∨ s ≤ s_lo ∨ s_hi ≤ s) : S_inv x y s = s := by
    have h1 := hSinv_L x y s; rwa [hSfn_id x y s h] at h1
  have hSfn_gt (x y s : ℝ) (hs : s_lo < s) : s_lo < S_fn x y s := by
    dsimp only [S_fn, s_lo] at hs ⊢
    by_cases h0 : β x y = 0
    · rw [h0]; linarith
    · nlinarith [lt_of_le_of_ne (hβ_bd x y).1 (Ne.symm h0), (hβ_bd x y).2, hhd_gt s hs]
  have hSinv_gt (x y s : ℝ) (hs : s_lo < s) : s_lo < S_inv x y s := by
    by_contra hle; push Not at hle
    have := hSinv_R x y s; rw [hSfn_id x y _ (Or.inr (Or.inl hle))] at this; linarith
  let scaleF : Euc4 → ℝ := fun z =>
    let s := ‖euc4SndCLM z‖ ^ 2
    if s ≤ 1 then 1 else Real.sqrt (S_fn (z 0) (z 1) s / s)
  let scaleI : Euc4 → ℝ := fun z =>
    let s := ‖euc4SndCLM z‖ ^ 2
    if s ≤ 1 then 1 else Real.sqrt (S_inv (z 0) (z 1) s / s)
  let R_fun : Euc4 → Euc4 := fun z => WithLp.toLp 2 ![z 0, z 1, scaleF z * z 2, scaleF z * z 3]
  let R_inv : Euc4 → Euc4 := fun z => WithLp.toLp 2 ![z 0, z 1, scaleI z * z 2, scaleI z * z 3]
  have hscaleF_eq1 (z : Euc4) (hs : ‖euc4SndCLM z‖ ^ 2 ≤ s_lo) : scaleF z = 1 := by
    dsimp only [scaleF]; split_ifs with h1
    · rfl
    · rw [hSfn_id (z 0) (z 1) _ (Or.inr (Or.inl hs)), div_self (by linarith), Real.sqrt_one]
  have hscaleI_eq1 (z : Euc4) (hs : ‖euc4SndCLM z‖ ^ 2 ≤ s_lo) : scaleI z = 1 := by
    dsimp only [scaleI]; split_ifs with h1
    · rfl
    · rw [hSinv_id (z 0) (z 1) _ (Or.inr (Or.inl hs)), div_self (by linarith), Real.sqrt_one]
  have hSfn_pos_of_gt1 (z : Euc4) (h1 : 1 < ‖euc4SndCLM z‖ ^ 2) : 0 < S_fn (z 0) (z 1) (‖euc4SndCLM z‖ ^ 2) := by
    by_cases hle : ‖euc4SndCLM z‖ ^ 2 ≤ s_lo
    · rw [hSfn_id _ _ _ (Or.inr (Or.inl hle))]; linarith
    · exact lt_trans (by dsimp only [s_lo]; linarith) (hSfn_gt _ _ _ (not_le.mp hle))
  have hSinv_pos_of_gt1 (z : Euc4) (h1 : 1 < ‖euc4SndCLM z‖ ^ 2) : 0 < S_inv (z 0) (z 1) (‖euc4SndCLM z‖ ^ 2) := by
    by_cases hle : ‖euc4SndCLM z‖ ^ 2 ≤ s_lo
    · rw [hSinv_id _ _ _ (Or.inr (Or.inl hle))]; linarith
    · exact lt_trans (by dsimp only [s_lo]; linarith) (hSinv_gt _ _ _ (not_le.mp hle))
  have hRfun_sndSq (z : Euc4) : ‖euc4SndCLM (R_fun z)‖ ^ 2 = S_fn (z 0) (z 1) (‖euc4SndCLM z‖ ^ 2) := by
    rw [swA0B6_snd_norm_sq]
    have hcalc : (scaleF z * z 2) ^ 2 + (scaleF z * z 3) ^ 2 = (scaleF z) ^ 2 * ‖euc4SndCLM z‖ ^ 2 := by
      rw [swA0B6_snd_norm_sq]; ring
    change (scaleF z * z 2) ^ 2 + (scaleF z * z 3) ^ 2 = _; rw [hcalc]
    by_cases h1 : ‖euc4SndCLM z‖ ^ 2 ≤ 1
    · rw [hscaleF_eq1 z (h1.trans (by dsimp only [s_lo]; linarith)), one_pow, one_mul,
        hSfn_id _ _ _ (Or.inr (Or.inl (h1.trans (by dsimp only [s_lo]; linarith))))]
    · push Not at h1
      have hsf : scaleF z = Real.sqrt (S_fn (z 0) (z 1) (‖euc4SndCLM z‖ ^ 2) / ‖euc4SndCLM z‖ ^ 2) := by
        dsimp only [scaleF]; simp only [not_le.mpr h1, ↓reduceIte]
      rw [hsf, Real.sq_sqrt (div_nonneg (hSfn_pos_of_gt1 z h1).le (by linarith)), div_mul_cancel₀ _ (by linarith)]
  have hRinv_sndSq (z : Euc4) : ‖euc4SndCLM (R_inv z)‖ ^ 2 = S_inv (z 0) (z 1) (‖euc4SndCLM z‖ ^ 2) := by
    rw [swA0B6_snd_norm_sq]
    have hcalc : (scaleI z * z 2) ^ 2 + (scaleI z * z 3) ^ 2 = (scaleI z) ^ 2 * ‖euc4SndCLM z‖ ^ 2 := by
      rw [swA0B6_snd_norm_sq]; ring
    change (scaleI z * z 2) ^ 2 + (scaleI z * z 3) ^ 2 = _; rw [hcalc]
    by_cases h1 : ‖euc4SndCLM z‖ ^ 2 ≤ 1
    · rw [hscaleI_eq1 z (h1.trans (by dsimp only [s_lo]; linarith)), one_pow, one_mul,
        hSinv_id _ _ _ (Or.inr (Or.inl (h1.trans (by dsimp only [s_lo]; linarith))))]
    · push Not at h1
      have hsi : scaleI z = Real.sqrt (S_inv (z 0) (z 1) (‖euc4SndCLM z‖ ^ 2) / ‖euc4SndCLM z‖ ^ 2) := by
        dsimp only [scaleI]; simp only [not_le.mpr h1, ↓reduceIte]
      rw [hsi, Real.sq_sqrt (div_nonneg (hSinv_pos_of_gt1 z h1).le (by linarith)), div_mul_cancel₀ _ (by linarith)]
  have hR_LI : Function.LeftInverse R_inv R_fun := fun z => by
    have hsc : scaleI (R_fun z) * scaleF z = 1 := by
      by_cases h1 : ‖euc4SndCLM z‖ ^ 2 ≤ s_lo
      · have h2 : ‖euc4SndCLM (R_fun z)‖ ^ 2 ≤ s_lo := by
          rw [hRfun_sndSq, hSfn_id _ _ _ (Or.inr (Or.inl h1))]; exact h1
        rw [hscaleF_eq1 z h1, hscaleI_eq1 (R_fun z) h2, mul_one]
      · push Not at h1
        have hgt1 : 1 < ‖euc4SndCLM z‖ ^ 2 := lt_trans (by dsimp only [s_lo]; linarith) h1
        have h2 : s_lo < ‖euc4SndCLM (R_fun z)‖ ^ 2 := by rw [hRfun_sndSq]; exact hSfn_gt _ _ _ h1
        have hgt2 : 1 < ‖euc4SndCLM (R_fun z)‖ ^ 2 := lt_trans (by dsimp only [s_lo]; linarith) h2
        have hsf : scaleF z = Real.sqrt (S_fn (z 0) (z 1) (‖euc4SndCLM z‖ ^ 2) / ‖euc4SndCLM z‖ ^ 2) := by
          dsimp only [scaleF]; simp only [not_le.mpr hgt1, ↓reduceIte]
        have hsi : scaleI (R_fun z) = Real.sqrt (‖euc4SndCLM z‖ ^ 2 / S_fn (z 0) (z 1) (‖euc4SndCLM z‖ ^ 2)) := by
          dsimp only [scaleI]; rw [hRfun_sndSq]
          have hgt2' : ¬S_fn (z 0) (z 1) (‖euc4SndCLM z‖ ^ 2) ≤ 1 := by rw [← hRfun_sndSq]; exact not_le.mpr hgt2
          simp only [hgt2', ↓reduceIte]; change Real.sqrt (S_inv (z 0) (z 1) _ / _) = _; rw [hSinv_L]
        rw [hsi, hsf, ← Real.sqrt_mul (div_nonneg (by linarith) (hSfn_pos_of_gt1 z hgt1).le),
          div_mul_div_cancel₀ (hSfn_pos_of_gt1 z hgt1).ne', div_self (by linarith), Real.sqrt_one]
    ext k; fin_cases k
    · rfl
    · rfl
    · change scaleI (R_fun z) * (scaleF z * z 2) = z 2; rw [← mul_assoc, hsc, one_mul]
    · change scaleI (R_fun z) * (scaleF z * z 3) = z 3; rw [← mul_assoc, hsc, one_mul]
  have hR_RI : Function.RightInverse R_inv R_fun := fun z => by
    have hsc : scaleF (R_inv z) * scaleI z = 1 := by
      by_cases h1 : ‖euc4SndCLM z‖ ^ 2 ≤ s_lo
      · have h2 : ‖euc4SndCLM (R_inv z)‖ ^ 2 ≤ s_lo := by
          rw [hRinv_sndSq, hSinv_id _ _ _ (Or.inr (Or.inl h1))]; exact h1
        rw [hscaleI_eq1 z h1, hscaleF_eq1 (R_inv z) h2, mul_one]
      · push Not at h1
        have hgt1 : 1 < ‖euc4SndCLM z‖ ^ 2 := lt_trans (by dsimp only [s_lo]; linarith) h1
        have h2 : s_lo < ‖euc4SndCLM (R_inv z)‖ ^ 2 := by rw [hRinv_sndSq]; exact hSinv_gt _ _ _ h1
        have hgt2 : 1 < ‖euc4SndCLM (R_inv z)‖ ^ 2 := lt_trans (by dsimp only [s_lo]; linarith) h2
        have hsi : scaleI z = Real.sqrt (S_inv (z 0) (z 1) (‖euc4SndCLM z‖ ^ 2) / ‖euc4SndCLM z‖ ^ 2) := by
          dsimp only [scaleI]; simp only [not_le.mpr hgt1, ↓reduceIte]
        have hsf : scaleF (R_inv z) = Real.sqrt (‖euc4SndCLM z‖ ^ 2 / S_inv (z 0) (z 1) (‖euc4SndCLM z‖ ^ 2)) := by
          dsimp only [scaleF]; rw [hRinv_sndSq]
          have hgt2' : ¬S_inv (z 0) (z 1) (‖euc4SndCLM z‖ ^ 2) ≤ 1 := by rw [← hRinv_sndSq]; exact not_le.mpr hgt2
          simp only [hgt2', ↓reduceIte]; change Real.sqrt (S_fn (z 0) (z 1) _ / _) = _; rw [hSinv_R]
        rw [hsf, hsi, ← Real.sqrt_mul (div_nonneg (by linarith) (hSinv_pos_of_gt1 z hgt1).le),
          div_mul_div_cancel₀ (hSinv_pos_of_gt1 z hgt1).ne', div_self (by linarith), Real.sqrt_one]
    ext k; fin_cases k
    · rfl
    · rfl
    · change scaleF (R_inv z) * (scaleI z * z 2) = z 2; rw [← mul_assoc, hsc, one_mul]
    · change scaleF (R_inv z) * (scaleI z * z 3) = z 3; rw [← mul_assoc, hsc, one_mul]
  have hβ_cd_01 : ContDiff ℝ ∞ (fun z : Euc4 => β (z 0) (z 1)) :=
    ((swV3BGlue04Bump1D_contDiff _ _ _).comp (hproj 0)).mul
      (((swV3BGlue04Bump1D_contDiff _ _ _).comp (hproj 1)).add ((swV3BGlue04Bump1D_contDiff _ _ _).comp (hproj 1)))
  have hSfn_cd : ContDiff ℝ ∞ (fun z : Euc4 => S_fn (z 0) (z 1) (‖euc4SndCLM z‖ ^ 2)) :=
    ((contDiff_const.sub hβ_cd_01).mul swA0B6_contDiff_sndSq).add (hβ_cd_01.mul (hhd_cd.comp swA0B6_contDiff_sndSq))
  have hSinv_cd : ContDiff ℝ ∞ (fun z : Euc4 => S_inv (z 0) (z 1) (‖euc4SndCLM z‖ ^ 2)) := by
    have hvec : ContDiff ℝ ∞ (fun z : Euc4 => WithLp.toLp 2 ![‖euc4SndCLM z‖ ^ 2, z 0, z 1, (0 : ℝ)]) :=
      (EuclideanSpace.equiv (Fin 4) ℝ).symm.toContinuousLinearEquiv.contDiff.comp (contDiff_pi.mpr fun i => by
        fin_cases i
        · exact swA0B6_contDiff_sndSq
        · exact hproj 0
        · exact hproj 1
        · exact contDiff_const)
    exact (hproj 0).comp (hΦG_inv_cd.comp hvec)
  have hscF_cd : ContDiff ℝ ∞ scaleF := by
    rw [contDiff_iff_contDiffAt]; intro z
    by_cases h1 : ‖euc4SndCLM z‖ ^ 2 < s_lo
    · have hO : IsOpen {w : Euc4 | ‖euc4SndCLM w‖ ^ 2 < s_lo} := isOpen_lt swA0B6_contDiff_sndSq.continuous continuous_const
      exact contDiffAt_const.congr_of_eventuallyEq (Filter.eventually_of_mem (hO.mem_nhds h1) fun w hw => hscaleF_eq1 w hw.le)
    · push Not at h1
      have hgt1 : 1 < ‖euc4SndCLM z‖ ^ 2 := lt_of_lt_of_le (by dsimp only [s_lo]; linarith) h1
      have hO : IsOpen {w : Euc4 | 1 < ‖euc4SndCLM w‖ ^ 2} := isOpen_lt continuous_const swA0B6_contDiff_sndSq.continuous
      have hq_cd : ContDiffAt ℝ ∞ (fun w : Euc4 => S_fn (w 0) (w 1) (‖euc4SndCLM w‖ ^ 2) / ‖euc4SndCLM w‖ ^ 2) z :=
        hSfn_cd.contDiffAt.div swA0B6_contDiff_sndSq.contDiffAt (by linarith)
      exact (hq_cd.sqrt (div_pos (hSfn_pos_of_gt1 z hgt1) (by linarith)).ne').congr_of_eventuallyEq
        (Filter.eventually_of_mem (hO.mem_nhds hgt1) fun w hw => by
          dsimp only [scaleF]; simp only [not_le.mpr (show 1 < ‖euc4SndCLM w‖ ^ 2 from hw), ↓reduceIte])
  have hscI_cd : ContDiff ℝ ∞ scaleI := by
    rw [contDiff_iff_contDiffAt]; intro z
    by_cases h1 : ‖euc4SndCLM z‖ ^ 2 < s_lo
    · have hO : IsOpen {w : Euc4 | ‖euc4SndCLM w‖ ^ 2 < s_lo} := isOpen_lt swA0B6_contDiff_sndSq.continuous continuous_const
      exact contDiffAt_const.congr_of_eventuallyEq (Filter.eventually_of_mem (hO.mem_nhds h1) fun w hw => hscaleI_eq1 w hw.le)
    · push Not at h1
      have hgt1 : 1 < ‖euc4SndCLM z‖ ^ 2 := lt_of_lt_of_le (by dsimp only [s_lo]; linarith) h1
      have hO : IsOpen {w : Euc4 | 1 < ‖euc4SndCLM w‖ ^ 2} := isOpen_lt continuous_const swA0B6_contDiff_sndSq.continuous
      have hq_cd : ContDiffAt ℝ ∞ (fun w : Euc4 => S_inv (w 0) (w 1) (‖euc4SndCLM w‖ ^ 2) / ‖euc4SndCLM w‖ ^ 2) z :=
        hSinv_cd.contDiffAt.div swA0B6_contDiff_sndSq.contDiffAt (by linarith)
      exact (hq_cd.sqrt (div_pos (hSinv_pos_of_gt1 z hgt1) (by linarith)).ne').congr_of_eventuallyEq
        (Filter.eventually_of_mem (hO.mem_nhds hgt1) fun w hw => by
          dsimp only [scaleI]; simp only [not_le.mpr (show 1 < ‖euc4SndCLM w‖ ^ 2 from hw), ↓reduceIte])
  have hRfun_cd : ContDiff ℝ ∞ R_fun :=
    (EuclideanSpace.equiv (Fin 4) ℝ).symm.toContinuousLinearEquiv.contDiff.comp (contDiff_pi.mpr fun i => by
      fin_cases i
      · exact hproj 0
      · exact hproj 1
      · exact hscF_cd.mul (hproj 2)
      · exact hscF_cd.mul (hproj 3))
  have hRinv_cd : ContDiff ℝ ∞ R_inv :=
    (EuclideanSpace.equiv (Fin 4) ℝ).symm.toContinuousLinearEquiv.contDiff.comp (contDiff_pi.mpr fun i => by
      fin_cases i
      · exact hproj 0
      · exact hproj 1
      · exact hscI_cd.mul (hproj 2)
      · exact hscI_cd.mul (hproj 3))
  let R_down : SmoothEucDiffeo 4 := ⟨⟨R_fun, R_inv, hR_LI, hR_RI⟩, hRfun_cd, hRinv_cd⟩
  refine ⟨R_down, h_down, hhd_mono, hhd_comp, fun _ => ⟨rfl, rfl⟩, fun _ => ⟨rfl, rfl⟩, ?_, ?_, ?_, ?_⟩
  · intro z hz
    have hSf : S_fn (z 0) (z 1) (‖euc4SndCLM z‖ ^ 2) = ‖euc4SndCLM z‖ ^ 2 := by
      rcases hz with h | h | h | h | h
      · exact hSfn_id _ _ _ (Or.inl (hβ_zero (Or.inl h)))
      · exact hSfn_id _ _ _ (Or.inl (hβ_zero (Or.inr (Or.inl h))))
      · exact hSfn_id _ _ _ (Or.inl (hβ_zero (Or.inr (Or.inr h))))
      · exact hSfn_id _ _ _ (Or.inr (Or.inl h))
      · exact hSfn_id _ _ _ (Or.inr (Or.inr h))
    have hF : scaleF z = 1 := by
      dsimp only [scaleF]; split_ifs with h1
      · rfl
      · rw [hSf, div_self (by linarith), Real.sqrt_one]
    have hRf : R_down.toEquiv z = z := by ext k; fin_cases k <;> simp [R_down, R_fun, hF]
    exact ⟨hRf, by have := R_down.toEquiv.symm_apply_apply z; rwa [hRf] at this⟩
  · intro z hx hy1 hy2
    change ‖euc4SndCLM (R_fun z)‖ ^ 2 = _; rw [hRfun_sndSq]; dsimp only [S_fn]; rw [hβ_one hx hy1 hy2]; ring
  · intro z; change min _ _ ≤ ‖euc4SndCLM (R_fun z)‖ ^ 2; rw [hRfun_sndSq]; dsimp only [S_fn]
    nlinarith [hβ_bd (z 0) (z 1), min_le_left (‖euc4SndCLM z‖ ^ 2) (h_down (‖euc4SndCLM z‖ ^ 2)),
      min_le_right (‖euc4SndCLM z‖ ^ 2) (h_down (‖euc4SndCLM z‖ ^ 2))]
  · intro x y w₂ w₃ hx hy1 hy2 hgt
    let z : Euc4 := WithLp.toLp 2 ![x, y, w₂, w₃]
    have h1 : 1 < ‖euc4SndCLM z‖ ^ 2 := lt_trans (by dsimp only [s_lo]; linarith) hgt
    have hsEq : ‖euc4SndCLM z‖ ^ 2 = w₂ ^ 2 + w₃ ^ 2 := swA0B6_snd_norm_sq z
    have hsf : scaleF z = Real.sqrt (h_down (w₂ ^ 2 + w₃ ^ 2) / (w₂ ^ 2 + w₃ ^ 2)) := by
      dsimp only [scaleF]; rw [hsEq]
      have h1' : ¬w₂ ^ 2 + w₃ ^ 2 ≤ 1 := by linarith
      simp only [h1', ↓reduceIte]; dsimp only [S_fn]
      change Real.sqrt (((1 - β x y) * (w₂ ^ 2 + w₃ ^ 2) + β x y * h_down (w₂ ^ 2 + w₃ ^ 2)) / _) = _
      rw [hβ_one hx hy1 hy2]; ring_nf
    have hhp : 0 < h_down (w₂ ^ 2 + w₃ ^ 2) :=
      lt_trans (by linarith : (0 : ℝ) < 1 + δ / 4) (hhd_gt _ (hsEq ▸ hgt))
    refine ⟨scaleF z, by rw [hsf]; exact Real.sqrt_pos.mpr (div_pos hhp (by linarith)), rfl, ?_⟩
    rw [hsf, Real.sq_sqrt (div_nonneg hhp.le (by linarith))]

end BackSwapRadialProfile

#print axioms Poincare4DModern.Core.swFinalGroupA0B6A1_radial_profile_diffeo
