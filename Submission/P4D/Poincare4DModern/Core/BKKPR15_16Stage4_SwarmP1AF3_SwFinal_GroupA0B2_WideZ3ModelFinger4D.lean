/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_SwFinal_GroupA0B2A_WideZ3FingerSetup4D

set_option maxSynthPendingDepth 3

noncomputable section


/-!
# Endgame Group A0B2: Wide-`z₃` Unsheared Model 2-Hit Finger Theorem (`SwFinal_GroupA0B2`)
(`BKKPR15_16Stage4_SwarmP1AF3_SwFinal_GroupA0B2_WideZ3ModelFinger4D`)

Proves `swFinalGroupA0B_wideZ3_model2HitFinger` (exact `#235` unsheared positive/negative flank
collars + full `ℝ²` kept-sheet clearance for ALL `|s₁| ≤ 1/16, s₂, v₂ : ℝ`) atop `SwFinal_GroupA0B2A`.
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

section WideZ3ModelFinger

private lemma swA0B2_beta2_one (z : Euc4) (h0 : |z 0| ≤ 1 / 16) (h2 : |z 2| ≤ 9 / 8)
    (h1 : (|z 1 - 1 / 2| ≤ 35 / 288 ∧ 1 / 8 ≤ |z 1 + 1 / 2|) ∨
          (1 / 8 ≤ |z 1 - 1 / 2| ∧ |z 1 + 1 / 2| ≤ 35 / 288)) :
    swA0B2Beta2 z = 1 := by
  dsimp only [swA0B2Beta2, swA0B2FlCut]
  rw [swBBPushPlateau1D_one_of_le (a := 1 / 16) (b := 1 / 8) (by norm_num) (by norm_num) h0,
    swBBPushPlateau1D_one_of_le (a := 9 / 8) (b := 73 / 64) (by norm_num) (by norm_num) h2]
  rcases h1 with ⟨ha, hb⟩ | ⟨ha, hb⟩
  · rw [swBBPushPlateau1D_one_of_le (a := 35 / 288) (b := 1 / 8) (by norm_num) (by norm_num) ha,
      swBBPushPlateau1D_zero_of_ge (a := 35 / 288) (b := 1 / 8) (by norm_num) (by norm_num) hb]; ring
  · rw [swBBPushPlateau1D_zero_of_ge (a := 35 / 288) (b := 1 / 8) (by norm_num) (by norm_num) ha,
      swBBPushPlateau1D_one_of_le (a := 35 / 288) (b := 1 / 8) (by norm_num) (by norm_num) hb]; ring

private lemma swA0B2_chiP0_eq (z : Euc4) (h0 : |z 0| ≤ 1 / 16) (h2 : |z 2| ≤ 35 / 32) (h3 : |z 3| ≤ 9 / 8) :
    swA0B2ChiP0 z = z 2 / (73 / 64) := by
  dsimp only [swA0B2ChiP0]
  rw [swBBPushPlateau1D_one_of_le (a := 1 / 16) (b := 1 / 8) (by norm_num) (by norm_num) h0,
    swBBPushPlateau1D_one_of_le (a := 35 / 32) (b := 73 / 64) (by norm_num) (by norm_num) h2,
    swBBPushPlateau1D_one_of_le (a := 9 / 8) (b := 19 / 16) (by norm_num) (by norm_num) h3]; ring

private lemma swA0B2_uChi_eq (c : ℝ) (z : Euc4) (h0 : |z 0| ≤ 1 / 16)
    (h1 : |z 1 - c| ≤ 1 / 8192) (h3 : |z 3| ≤ 9 / 8) :
    swA0B2MkUChi c z = 4096 * (z 1 - c) := by
  dsimp only [swA0B2MkUChi]
  rw [swBBPushPlateau1D_one_of_le (a := 1 / 16) (b := 1 / 8) (by norm_num) (by norm_num) h0,
    swBBPushPlateau1D_one_of_le (a := 1 / 8192) (b := 1 / 4096) (by norm_num) (by norm_num) h1,
    swBBPushPlateau1D_one_of_le (a := 9 / 8) (b := 19 / 16) (by norm_num) (by norm_num) h3]; ring

private lemma swA0B2_snd_gt {w : Euc4} (h : (17 / 16 : ℝ) ^ 2 < (w 2) ^ 2 + (w 3) ^ 2) :
    (17 / 16 : ℝ) < ‖euc4SndCLM w‖ := by
  have hsq := swMultiGlue05_snd_norm_sq w; nlinarith [norm_nonneg (euc4SndCLM w)]

private lemma swA0B2_flP_exact (C : SwFinalGroupA0BWideZ3Core) (s₁ s₂ dv v₂ : ℝ)
    (hs₁ : |s₁| ≤ 1 / 16) (hdv : |dv| ≤ 1 / 8192)
    (hs₂ : |s₂ - 1 / 2| ≤ 17 / 144 + 1 / 2048) (hv₂ : |v₂| ≤ 17 / 144 + 1 / 2048) :
    C.Φ (WithLp.toLp 2 ![s₁, s₂, 9 / 8 + dv, v₂]) =
      WithLp.toLp 2 ![s₁, 1 / 2 - dv / 9, 9 * (s₂ - 1 / 2), 9 * v₂] := by
  have hs₂_fl : |s₂ - 1 / 2| ≤ 35 / 288 := hs₂.trans (by norm_num)
  have h1 : C.σ (WithLp.toLp 2 ![s₁, s₂, 9 / 8 + dv, v₂]) =
      WithLp.toLp 2 ![s₁, s₂, 9 * (s₂ - 1 / 2) + dv, v₂] := by
    rw [C.hσ_sheet s₁ s₂ dv v₂ hs₁ hdv (hv₂.trans (by norm_num)),
      swBBPushS2Bump_linear_pos (by norm_num) (by norm_num) (by linarith : |s₂ - 1 / 2| ≤ (1 - 2 * (1 / 72)) / 8)]
    ext k; fin_cases k <;> (simp; try ring)
  have hv1_le : |9 * (s₂ - 1 / 2) + dv| ≤ 137 / 128 := by
    have htri := abs_add_le (9 * (s₂ - 1 / 2)) dv; rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 9)] at htri; linarith
  have hfl_n : (1 / 8 : ℝ) ≤ |s₂ + 1 / 2| := by have := (abs_le.mp hs₂_fl).1; rw [abs_of_nonneg (by linarith)]; linarith
  have hβ : swA0B2Beta2 (WithLp.toLp 2 ![s₁, s₂, 9 * (s₂ - 1 / 2) + dv, v₂]) = 1 :=
    swA0B2_beta2_one _ hs₁ (hv1_le.trans (by norm_num)) (Or.inl ⟨hs₂_fl, hfl_n⟩)
  let z2 : Euc4 := WithLp.toLp 2 ![s₁, s₂, 9 * (s₂ - 1 / 2) + dv, 9 * v₂]
  have h2 : C.Φ_st (WithLp.toLp 2 ![s₁, s₂, 9 * (s₂ - 1 / 2) + dv, v₂]) = z2 := by
    rw [C.hst_lin _ hβ (by change |v₂| ≤ (1 / 9 : ℝ) * (9 / 8); linarith)]
    ext k; fin_cases k <;> (simp [z2, EuclideanSpace.single]; try ring)
  let T := swA0B2MkShift (-(1 / 2 : ℝ))
  have h9v2 : |9 * v₂| ≤ 9 / 8 := by rw [abs_mul, abs_of_pos (by norm_num)]; linarith
  have hχp : swA0B2ChiP0 (T z2) = (9 * (s₂ - 1 / 2) + dv) / (73 / 64) := by
    have h0 : (T z2) 0 = s₁ := by simp [T, swA0B2MkShift, z2, EuclideanSpace.single]
    have h2' : (T z2) 2 = 9 * (s₂ - 1 / 2) + dv := by simp [T, swA0B2MkShift, z2, EuclideanSpace.single]
    have h3' : (T z2) 3 = 9 * v₂ := by simp [T, swA0B2MkShift, z2, EuclideanSpace.single]
    rw [swA0B2_chiP0_eq (T z2) (h0.symm ▸ hs₁) (h2'.symm ▸ hv1_le.trans (by norm_num)) (h3'.symm ▸ h9v2), h2']
  let z3 : Euc4 := WithLp.toLp 2 ![s₁, 1 / 2 - dv / 9, 9 * (s₂ - 1 / 2) + dv, 9 * v₂]
  have h3 : C.τ_pos z2 = z3 := by
    have hTz1 : (T z2) 1 = s₂ - 1 / 2 := by simp [T, swA0B2MkShift, z2, EuclideanSpace.single]; ring
    have hsh : (-(73 / 576 : ℝ)) * swA0B2ChiP0 (T z2) = -(s₂ - 1 / 2) - dv / 9 := by rw [hχp]; ring
    have hlin := C.hτp0_lin (T z2) (by rw [hTz1]; exact hs₂_fl)
      (by rw [hTz1, hsh, show s₂ - 1 / 2 + (-(s₂ - 1 / 2) - dv / 9) = -(dv / 9) by ring, abs_neg,
        abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 9)]; linarith)
    change T.symm (C.τp0 (T z2)) = z3; rw [hlin, hsh, Homeomorph.symm_apply_eq]
    ext k; fin_cases k <;> (simp [T, swA0B2MkShift, z2, z3, EuclideanSpace.single]; try ring)
  have h4 : C.τ_neg z3 = z3 := (C.hτn_fix z3 (Or.inr (Or.inl (by
    change (1 / 8 : ℝ) ≤ |(1 / 2 - dv / 9) + 1 / 2|
    rw [abs_of_pos (by linarith [(abs_le.mp hdv).2])]; linarith [(abs_le.mp hdv).2])))).1
  have hdv9 : |z3 1 - 1 / 2| ≤ 1 / 8192 := by
    change |(1 / 2 - dv / 9) - 1 / 2| ≤ _; rw [show (1 / 2 - dv / 9) - 1 / 2 = -(dv / 9) by ring,
      abs_neg, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 9)]; linarith
  have hχuP : swA0B2MkUChi (1 / 2) z3 = -(4096 * (dv / 9)) := by
    rw [swA0B2_uChi_eq (1 / 2) z3 hs₁ hdv9 h9v2]; change 4096 * ((1 / 2 - dv / 9) - 1 / 2) = _; ring
  let z4 : Euc4 := WithLp.toLp 2 ![s₁, 1 / 2 - dv / 9, 9 * (s₂ - 1 / 2), 9 * v₂]
  have h5 : C.ψ_uPos z3 = z4 := by
    have hlin := C.huP_lin z3 hv1_le (by
      rw [hχuP]; change |9 * (s₂ - 1 / 2) + dv + 9 / 4096 * -(4096 * (dv / 9))| ≤ 137 / 128
      rw [show 9 * (s₂ - 1 / 2) + dv + 9 / 4096 * -(4096 * (dv / 9)) = 9 * (s₂ - 1 / 2) by ring,
        abs_mul, abs_of_pos (by norm_num)]; linarith)
    rw [hlin, hχuP]; ext k; fin_cases k <;> (simp [z3, z4, EuclideanSpace.single]; try ring)
  have h6 : C.ψ_uNeg z4 = z4 := (C.huN_fix' z4 (Or.inr (Or.inl (by
    change (1 / 4096 : ℝ) ≤ |(1 / 2 - dv / 9) + 1 / 2|
    rw [abs_of_pos (by linarith [(abs_le.mp hdv).2])]; linarith [(abs_le.mp hdv).2])))).1
  change C.ψ_uNeg (C.ψ_uPos (C.τ_neg (C.τ_pos (C.Φ_st (C.σ _))))) = z4; rw [h1, h2, h3, h4, h5, h6]

private lemma swA0B2_flN_exact (C : SwFinalGroupA0BWideZ3Core) (s₁ s₂ dv v₂ : ℝ)
    (hs₁ : |s₁| ≤ 1 / 16) (hdv : |dv| ≤ 1 / 8192)
    (hs₂ : |s₂ + 1 / 2| ≤ 17 / 144 + 1 / 2048) (hv₂ : |v₂| ≤ 17 / 144 + 1 / 2048) :
    C.Φ (WithLp.toLp 2 ![s₁, s₂, 9 / 8 + dv, v₂]) =
      WithLp.toLp 2 ![s₁, -(1 / 2) + dv / 9, -(9 * (s₂ + 1 / 2)), 9 * v₂] := by
  have hs₂_fl : |s₂ + 1 / 2| ≤ 35 / 288 := hs₂.trans (by norm_num)
  have h1 : C.σ (WithLp.toLp 2 ![s₁, s₂, 9 / 8 + dv, v₂]) =
      WithLp.toLp 2 ![s₁, s₂, -(9 * (s₂ + 1 / 2)) + dv, v₂] := by
    rw [C.hσ_sheet s₁ s₂ dv v₂ hs₁ hdv (hv₂.trans (by norm_num)),
      swBBPushS2Bump_linear_neg (by norm_num) (by norm_num) (by linarith : |s₂ + 1 / 2| ≤ (1 - 2 * (1 / 72)) / 8)]
    ext k; fin_cases k <;> (simp; try ring)
  have hv1_le : |-(9 * (s₂ + 1 / 2)) + dv| ≤ 137 / 128 := by
    have htri := abs_add_le (-(9 * (s₂ + 1 / 2))) dv; rw [abs_neg, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 9)] at htri; linarith
  have hfl_p : (1 / 8 : ℝ) ≤ |s₂ - 1 / 2| := by have := (abs_le.mp hs₂_fl).2; rw [abs_of_neg (by linarith)]; linarith
  have hβ : swA0B2Beta2 (WithLp.toLp 2 ![s₁, s₂, -(9 * (s₂ + 1 / 2)) + dv, v₂]) = 1 :=
    swA0B2_beta2_one _ hs₁ (hv1_le.trans (by norm_num)) (Or.inr ⟨hfl_p, hs₂_fl⟩)
  let z2 : Euc4 := WithLp.toLp 2 ![s₁, s₂, -(9 * (s₂ + 1 / 2)) + dv, 9 * v₂]
  have h2 : C.Φ_st (WithLp.toLp 2 ![s₁, s₂, -(9 * (s₂ + 1 / 2)) + dv, v₂]) = z2 := by
    rw [C.hst_lin _ hβ (by change |v₂| ≤ (1 / 9 : ℝ) * (9 / 8); linarith)]
    ext k; fin_cases k <;> (simp [z2, EuclideanSpace.single]; try ring)
  have h3 : C.τ_pos z2 = z2 := (C.hτp_fix z2 (Or.inr (Or.inl hfl_p))).1
  let T := swA0B2MkShift (1 / 2 : ℝ)
  have h9v2 : |9 * v₂| ≤ 9 / 8 := by rw [abs_mul, abs_of_pos (by norm_num)]; linarith
  have hχn : swA0B2ChiP0 (T z2) = (-(9 * (s₂ + 1 / 2)) + dv) / (73 / 64) := by
    have h0 : (T z2) 0 = s₁ := by simp [T, swA0B2MkShift, z2, EuclideanSpace.single]
    have h2' : (T z2) 2 = -(9 * (s₂ + 1 / 2)) + dv := by simp [T, swA0B2MkShift, z2, EuclideanSpace.single]
    have h3' : (T z2) 3 = 9 * v₂ := by simp [T, swA0B2MkShift, z2, EuclideanSpace.single]
    rw [swA0B2_chiP0_eq (T z2) (h0.symm ▸ hs₁) (h2'.symm ▸ hv1_le.trans (by norm_num)) (h3'.symm ▸ h9v2), h2']
  let z3 : Euc4 := WithLp.toLp 2 ![s₁, -(1 / 2) + dv / 9, -(9 * (s₂ + 1 / 2)) + dv, 9 * v₂]
  have h4 : C.τ_neg z2 = z3 := by
    have hTz1 : (T z2) 1 = s₂ + 1 / 2 := by simp [T, swA0B2MkShift, z2, EuclideanSpace.single]
    have hsh : (73 / 576 : ℝ) * swA0B2ChiP0 (T z2) = -(s₂ + 1 / 2) + dv / 9 := by rw [hχn]; ring
    have hlin := C.hτn0_lin (T z2) (by rw [hTz1]; exact hs₂_fl)
      (by rw [hTz1, hsh, show s₂ + 1 / 2 + (-(s₂ + 1 / 2) + dv / 9) = dv / 9 by ring,
        abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 9)]; linarith)
    change T.symm (C.τn0 (T z2)) = z3; rw [hlin, hsh, Homeomorph.symm_apply_eq]
    ext k; fin_cases k <;> (simp [T, swA0B2MkShift, z2, z3, EuclideanSpace.single]; try ring)
  have h5 : C.ψ_uPos z3 = z3 := (C.huP_fix' z3 (Or.inr (Or.inl (by
    change (1 / 4096 : ℝ) ≤ |(-(1 / 2) + dv / 9) - 1 / 2|
    rw [abs_of_neg (by linarith [(abs_le.mp hdv).2])]; linarith [(abs_le.mp hdv).2])))).1
  have hdv9 : |z3 1 - -(1 / 2)| ≤ 1 / 8192 := by
    change |(-(1 / 2) + dv / 9) - -(1 / 2)| ≤ _; rw [show (-(1 / 2) + dv / 9) - -(1 / 2) = dv / 9 by ring,
      abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 9)]; linarith
  have hχuN : swA0B2MkUChi (-(1 / 2)) z3 = 4096 * (dv / 9) := by
    rw [swA0B2_uChi_eq (-(1 / 2)) z3 hs₁ hdv9 h9v2]; change 4096 * ((-(1 / 2) + dv / 9) - -(1 / 2)) = _; ring
  let z4 : Euc4 := WithLp.toLp 2 ![s₁, -(1 / 2) + dv / 9, -(9 * (s₂ + 1 / 2)), 9 * v₂]
  have h6 : C.ψ_uNeg z3 = z4 := by
    have hlin := C.huN_lin z3 hv1_le (by
      rw [hχuN]; change |-(9 * (s₂ + 1 / 2)) + dv + -(9 / 4096) * (4096 * (dv / 9))| ≤ 137 / 128
      rw [show -(9 * (s₂ + 1 / 2)) + dv + -(9 / 4096) * (4096 * (dv / 9)) = -(9 * (s₂ + 1 / 2)) by ring,
        abs_neg, abs_mul, abs_of_pos (by norm_num)]; linarith)
    rw [hlin, hχuN]; ext k; fin_cases k <;> (simp [z3, z4, EuclideanSpace.single]; try ring)
  change C.ψ_uNeg (C.ψ_uPos (C.τ_neg (C.τ_pos (C.Φ_st (C.σ _))))) = z4; rw [h1, h2, h3, h4, h5, h6]

private lemma swA0B2_kept_sheet (C : SwFinalGroupA0BWideZ3Core) (s₁ s₂ v₂ : ℝ) (hs₁ : |s₁| ≤ 1 / 16)
    (houtP : 17 / 144 < |s₂ - 1 / 2| ∨ (17 / 16 : ℝ) ^ 2 < (9 * (s₂ - 1 / 2)) ^ 2 + (9 * v₂) ^ 2)
    (houtN : 17 / 144 < |s₂ + 1 / 2| ∨ (17 / 16 : ℝ) ^ 2 < (9 * (s₂ + 1 / 2)) ^ 2 + (9 * v₂) ^ 2) :
    let w := C.Φ (WithLp.toLp 2 ![s₁, s₂, 9 / 8, v₂])
    (17 / 16 : ℝ) < ‖euc4SndCLM w‖ ∧
    (w 2 = -(9 / 8) ∨ 3 / 8 < |w 1| ∨ (|w 2| ≤ 9 / 8 ∧ 19 / 16 ≤ |w 3|)) := by
  let z0 : Euc4 := WithLp.toLp 2 ![s₁, s₂, 9 / 8, v₂]
  dsimp only
  by_cases hv_big : 19 / 16 ≤ |v₂|
  · have hσ_eq : C.σ z0 = WithLp.toLp 2 ![s₁, s₂, 9 / 8 - (9 / 4 : ℝ) * swA0B2Chi1 z0, v₂] := by
      have hb := swA0B2Chi1_bounds z0
      have hlin := C.hσ_lin z0 (by change |(9 / 8 : ℝ)| ≤ 145 / 128; norm_num)
        (by change |9 / 8 + -(9 / 4 : ℝ) * swA0B2Chi1 z0| ≤ 145 / 128; exact abs_le.mpr ⟨by linarith [hb.2], by linarith [hb.1]⟩)
      rw [hlin]; ext k; fin_cases k <;> (simp [z0, EuclideanSpace.single]; try ring)
    have hv_z1 : (19 / 16 : ℝ) ≤ |(C.σ z0) 3| := by rw [hσ_eq]; exact hv_big
    have hΦ_eq : C.Φ z0 = C.σ z0 := by
      change C.ψ_uNeg (C.ψ_uPos (C.τ_neg (C.τ_pos (C.Φ_st (C.σ z0))))) = C.σ z0
      rw [(C.hst_fix _ (Or.inr hv_z1)).1, (C.hτp_fix _ (Or.inr (Or.inr (Or.inr hv_z1)))).1,
        (C.hτn_fix _ (Or.inr (Or.inr (Or.inr hv_z1)))).1,
        (C.huP_fix' _ (Or.inr (Or.inr (Or.inr hv_z1)))).1, (C.huN_fix' _ (Or.inr (Or.inr (Or.inr hv_z1)))).1]
    rw [hΦ_eq, hσ_eq]; have hb := swA0B2Chi1_bounds z0
    have hv2sq : (19 / 16 : ℝ) ^ 2 ≤ v₂ ^ 2 := by rw [← sq_abs v₂]; nlinarith [abs_nonneg v₂]
    exact ⟨swA0B2_snd_gt (by change _ < (9 / 8 - (9 / 4 : ℝ) * swA0B2Chi1 z0) ^ 2 + v₂ ^ 2; nlinarith [sq_nonneg (9 / 8 - (9 / 4 : ℝ) * swA0B2Chi1 z0)]),
      Or.inr (Or.inr ⟨by change |9 / 8 - (9 / 4 : ℝ) * swA0B2Chi1 z0| ≤ 9 / 8; exact abs_le.mpr ⟨by linarith [hb.2], by linarith [hb.1]⟩, hv_big⟩)⟩
  · push Not at hv_big
    have hv_le : |v₂| ≤ 19 / 16 := hv_big.le
    by_cases hmid : |s₂| ≤ 3 / 8
    · have h1 : C.σ z0 = WithLp.toLp 2 ![s₁, s₂, -(9 / 8), v₂] := by
        have h := C.hσ_sheet s₁ s₂ 0 v₂ hs₁ (by norm_num) hv_le
        rw [add_zero, swBBPushS2Bump_one_of_le (by norm_num : (0 : ℝ) < 1 / 72) (by norm_num) hmid] at h
        rw [h]; ext k; fin_cases k <;> (simp; try ring)
      have hp : (1 / 8 : ℝ) ≤ |s₂ - 1 / 2| := by rw [abs_of_neg (by linarith [(abs_le.mp hmid).2])]; linarith [(abs_le.mp hmid).2]
      have hn : (1 / 8 : ℝ) ≤ |s₂ + 1 / 2| := by rw [abs_of_nonneg (by linarith [(abs_le.mp hmid).1])]; linarith [(abs_le.mp hmid).1]
      set z1 : Euc4 := WithLp.toLp 2 ![s₁, s₂, -(9 / 8), v₂]
      have hΦ_eq : C.Φ z0 = z1 := by
        change C.ψ_uNeg (C.ψ_uPos (C.τ_neg (C.τ_pos (C.Φ_st (C.σ z0))))) = z1; rw [h1]
        rw [(C.hst_fix z1 (Or.inl (by dsimp only [swA0B2Beta2, swA0B2FlCut]; rw [show z1 1 = s₂ from rfl,
          swBBPushPlateau1D_zero_of_ge (by norm_num : (0 : ℝ) ≤ 35 / 288) (by norm_num) hp,
          swBBPushPlateau1D_zero_of_ge (by norm_num : (0 : ℝ) ≤ 35 / 288) (by norm_num) hn]; ring))).1,
          (C.hτp_fix z1 (Or.inr (Or.inl hp))).1, (C.hτn_fix z1 (Or.inr (Or.inl hn))).1,
          (C.huP_fix' z1 (Or.inr (Or.inl (by change 1 / 4096 ≤ |s₂ - 1 / 2|; linarith)))).1,
          (C.huN_fix' z1 (Or.inr (Or.inl (by change 1 / 4096 ≤ |s₂ + 1 / 2|; linarith)))).1]
      rw [hΦ_eq]; exact ⟨swA0B2_snd_gt (by change _ < (-(9 / 8 : ℝ)) ^ 2 + v₂ ^ 2; nlinarith [sq_nonneg v₂]), Or.inl rfl⟩
    · by_cases hout : 5 / 8 ≤ |s₂|
      · rw [(C.hΦ_fix z0 (Or.inr (Or.inl hout))).1]
        exact ⟨swA0B2_snd_gt (by change _ < (9 / 8 : ℝ) ^ 2 + v₂ ^ 2; nlinarith [sq_nonneg v₂]),
          Or.inr (Or.inl (by change 3 / 8 < |s₂|; linarith))⟩
      · push Not at hmid hout
        have hfl_band : 3 / 8 < |C.Φ z0 1| := by
          rcases lt_or_ge (0 : ℝ) s₂ with hp | hn
          · rw [abs_of_pos hp] at hmid hout
            have h := abs_lt.mp (C.hflP_inv z0 (abs_lt.mpr ⟨by change -(1 / 8) < s₂ - 1 / 2; linarith, by change s₂ - 1 / 2 < 1 / 8; linarith⟩))
            rw [abs_of_pos (by linarith)]; linarith
          · rw [abs_of_nonpos hn] at hmid hout
            have h := abs_lt.mp (C.hflN_inv z0 (abs_lt.mpr ⟨by change -(1 / 8) < s₂ + 1 / 2; linarith, by change s₂ + 1 / 2 < 1 / 8; linarith⟩))
            rw [abs_of_neg (by linarith)]; linarith
        refine ⟨?_, Or.inr (Or.inl hfl_band)⟩
        have hσ0 : C.σ z0 = WithLp.toLp 2 ![s₁, s₂, 9 / 8 - (9 / 4 : ℝ) * swBBPushS2Bump (1 / 72) s₂, v₂] := by
          simpa [z0] using C.hσ_sheet s₁ s₂ 0 v₂ hs₁ (by norm_num) hv_le
        have hst_snd (hβ : swA0B2Beta2 (C.σ z0) = 1) (hw3 : 1 / 8 < |(C.σ z0) 3|) : (17 / 16 : ℝ) < ‖euc4SndCLM (C.Φ z0)‖ := by
          have h3gt : (9 / 8 : ℝ) < |(C.Φ_st (C.σ z0)) 3| := by
            by_contra hle; push Not at hle
            let w := C.σ z0
            let q : Euc4 := WithLp.toLp 2 ![w 0, w 1, w 2, (1 / 9 : ℝ) * (C.Φ_st w) 3]
            have hq3 : |q 3| ≤ (1 / 9 : ℝ) * (9 / 8) := by
              change |(1 / 9 : ℝ) * (C.Φ_st w) 3| ≤ _; rw [abs_mul, abs_of_pos (by norm_num)]; linarith
            have hstq : C.Φ_st q = C.Φ_st w := by
              rw [C.hst_lin q (by simpa [swA0B2Beta2, q] using hβ) hq3]; ext k; fin_cases k
              · simpa [q, EuclideanSpace.single] using (C.hst_oth w 0 (by decide)).symm
              · simpa [q, EuclideanSpace.single] using (C.hst_oth w 1 (by decide)).symm
              · simpa [q, EuclideanSpace.single] using (C.hst_oth w 2 (by decide)).symm
              · simp [q, EuclideanSpace.single]; ring
            have heq3 := congrArg (fun x : Euc4 => x 3) (C.Φ_st.injective hstq)
            change (1 / 9 : ℝ) * (C.Φ_st w) 3 = w 3 at heq3
            rw [← heq3, abs_mul, abs_of_pos (by norm_num)] at hw3; linarith
          have h3eq : (C.Φ z0) 3 = (C.Φ_st (C.σ z0)) 3 := by
            change (C.ψ_uNeg (C.ψ_uPos (C.τ_neg (C.τ_pos (C.Φ_st (C.σ z0)))))) 3 = _
            rw [C.huN_oth _ 3 (by decide), C.huP_oth _ 3 (by decide), C.hτ_keep _ 3 (by decide)]
          have h3sq : (9 / 8 : ℝ) ^ 2 < ((C.Φ z0) 3) ^ 2 := by
            rw [← sq_abs ((C.Φ z0) 3), h3eq]; nlinarith [abs_nonneg ((C.Φ_st (C.σ z0)) 3)]
          exact swA0B2_snd_gt (by nlinarith [sq_nonneg ((C.Φ z0) 2)])
        by_cases hflP : |s₂ - 1 / 2| ≤ 35 / 288
        · have hfl_n : (1 / 8 : ℝ) ≤ |s₂ + 1 / 2| := by have := (abs_le.mp hflP).1; rw [abs_of_nonneg (by linarith)]; linarith
          have hσP : C.σ z0 = WithLp.toLp 2 ![s₁, s₂, 9 * (s₂ - 1 / 2), v₂] := by
            rw [hσ0, swBBPushS2Bump_linear_pos (by norm_num) (by norm_num) (by linarith : |s₂ - 1 / 2| ≤ (1 - 2 * (1 / 72)) / 8)]
            ext k; fin_cases k <;> (simp; try ring)
          have hv1_35 : |9 * (s₂ - 1 / 2)| ≤ 35 / 32 := by rw [abs_mul, abs_of_pos (by norm_num)]; linarith
          have hβ : swA0B2Beta2 (C.σ z0) = 1 := by
            rw [hσP]; exact swA0B2_beta2_one _ hs₁ (hv1_35.trans (by norm_num)) (Or.inl ⟨hflP, hfl_n⟩)
          by_cases hv8 : |v₂| ≤ 1 / 8
          · let z2 : Euc4 := WithLp.toLp 2 ![s₁, s₂, 9 * (s₂ - 1 / 2), 9 * v₂]
            have hst_eq : C.Φ_st (C.σ z0) = z2 := by
              rw [C.hst_lin _ hβ (by rw [hσP]; change |v₂| ≤ (1 / 9 : ℝ) * (9 / 8); linarith), hσP]
              ext k; fin_cases k <;> (simp [z2, EuclideanSpace.single]; try ring)
            let T := swA0B2MkShift (-(1 / 2 : ℝ))
            have h9v : |9 * v₂| ≤ 9 / 8 := by rw [abs_mul, abs_of_pos (by norm_num)]; linarith
            have hχp : swA0B2ChiP0 (T z2) = (9 * (s₂ - 1 / 2)) / (73 / 64) := by
              have h0 : (T z2) 0 = s₁ := by simp [T, swA0B2MkShift, z2, EuclideanSpace.single]
              have h2' : (T z2) 2 = 9 * (s₂ - 1 / 2) := by simp [T, swA0B2MkShift, z2, EuclideanSpace.single]
              have h3' : (T z2) 3 = 9 * v₂ := by simp [T, swA0B2MkShift, z2, EuclideanSpace.single]
              rw [swA0B2_chiP0_eq (T z2) (h0.symm ▸ hs₁) (h2'.symm ▸ hv1_35) (h3'.symm ▸ h9v), h2']
            have hτp_eq : C.τ_pos z2 = WithLp.toLp 2 ![s₁, 1 / 2, 9 * (s₂ - 1 / 2), 9 * v₂] := by
              have hTz1 : (T z2) 1 = s₂ - 1 / 2 := by simp [T, swA0B2MkShift, z2, EuclideanSpace.single]; ring
              have hsh : (-(73 / 576 : ℝ)) * swA0B2ChiP0 (T z2) = -(s₂ - 1 / 2) := by rw [hχp]; ring
              have hlin := C.hτp0_lin (T z2) (by rw [hTz1]; exact hflP) (by rw [hTz1, hsh, add_neg_cancel, abs_zero]; norm_num)
              change T.symm (C.τp0 (T z2)) = _; rw [hlin, hsh, Homeomorph.symm_apply_eq]
              ext k; fin_cases k <;> (simp [T, swA0B2MkShift, z2, EuclideanSpace.single]; try ring)
            have hΦ_eq : C.Φ z0 = WithLp.toLp 2 ![s₁, 1 / 2, 9 * (s₂ - 1 / 2), 9 * v₂] := by
              change C.ψ_uNeg (C.ψ_uPos (C.τ_neg (C.τ_pos (C.Φ_st (C.σ z0))))) = _
              rw [hst_eq, hτp_eq, (C.hτn_fix _ (Or.inr (Or.inl (by change (1 / 8 : ℝ) ≤ |1 / 2 + 1 / 2|; norm_num)))).1,
                (C.huP_fix _ (Or.inl (by dsimp [swA0B2MkUChi]; ring))).1,
                (C.huN_fix' _ (Or.inr (Or.inl (by change (1 / 4096 : ℝ) ≤ |1 / 2 + 1 / 2|; norm_num)))).1]
            rw [hΦ_eq]; refine swA0B2_snd_gt ?_; change _ < (9 * (s₂ - 1 / 2)) ^ 2 + (9 * v₂) ^ 2
            rcases houtP with h | h
            · have : (17 / 16 : ℝ) ^ 2 < (9 * (s₂ - 1 / 2)) ^ 2 := by
                rw [← sq_abs (9 * (s₂ - 1 / 2)), abs_mul, abs_of_pos (by norm_num)]; nlinarith [abs_nonneg (s₂ - 1 / 2)]
              nlinarith [sq_nonneg (9 * v₂)]
            · exact h
          · exact hst_snd hβ (by rw [hσP]; exact not_le.mp hv8)
        · by_cases hflN : |s₂ + 1 / 2| ≤ 35 / 288
          · have hfl_p : (1 / 8 : ℝ) ≤ |s₂ - 1 / 2| := by have := (abs_le.mp hflN).2; rw [abs_of_neg (by linarith)]; linarith
            have hσN : C.σ z0 = WithLp.toLp 2 ![s₁, s₂, -(9 * (s₂ + 1 / 2)), v₂] := by
              rw [hσ0, swBBPushS2Bump_linear_neg (by norm_num) (by norm_num) (by linarith : |s₂ + 1 / 2| ≤ (1 - 2 * (1 / 72)) / 8)]
              ext k; fin_cases k <;> (simp; try ring)
            have hv1_35 : |-(9 * (s₂ + 1 / 2))| ≤ 35 / 32 := by rw [abs_neg, abs_mul, abs_of_pos (by norm_num)]; linarith
            have hβ : swA0B2Beta2 (C.σ z0) = 1 := by
              rw [hσN]; exact swA0B2_beta2_one _ hs₁ (hv1_35.trans (by norm_num)) (Or.inr ⟨hfl_p, hflN⟩)
            by_cases hv8 : |v₂| ≤ 1 / 8
            · let z2 : Euc4 := WithLp.toLp 2 ![s₁, s₂, -(9 * (s₂ + 1 / 2)), 9 * v₂]
              have hst_eq : C.Φ_st (C.σ z0) = z2 := by
                rw [C.hst_lin _ hβ (by rw [hσN]; change |v₂| ≤ (1 / 9 : ℝ) * (9 / 8); linarith), hσN]
                ext k; fin_cases k <;> (simp [z2, EuclideanSpace.single]; try ring)
              let T := swA0B2MkShift (1 / 2 : ℝ)
              have h9v : |9 * v₂| ≤ 9 / 8 := by rw [abs_mul, abs_of_pos (by norm_num)]; linarith
              have hχn : swA0B2ChiP0 (T z2) = (-(9 * (s₂ + 1 / 2))) / (73 / 64) := by
                have h0 : (T z2) 0 = s₁ := by simp [T, swA0B2MkShift, z2, EuclideanSpace.single]
                have h2' : (T z2) 2 = -(9 * (s₂ + 1 / 2)) := by simp [T, swA0B2MkShift, z2, EuclideanSpace.single]
                have h3' : (T z2) 3 = 9 * v₂ := by simp [T, swA0B2MkShift, z2, EuclideanSpace.single]
                rw [swA0B2_chiP0_eq (T z2) (h0.symm ▸ hs₁) (h2'.symm ▸ hv1_35) (h3'.symm ▸ h9v), h2']
              have hτn_eq : C.τ_neg z2 = WithLp.toLp 2 ![s₁, -(1 / 2), -(9 * (s₂ + 1 / 2)), 9 * v₂] := by
                have hTz1 : (T z2) 1 = s₂ + 1 / 2 := by simp [T, swA0B2MkShift, z2, EuclideanSpace.single]
                have hsh : (73 / 576 : ℝ) * swA0B2ChiP0 (T z2) = -(s₂ + 1 / 2) := by rw [hχn]; ring
                have hlin := C.hτn0_lin (T z2) (by rw [hTz1]; exact hflN) (by rw [hTz1, hsh, add_neg_cancel, abs_zero]; norm_num)
                change T.symm (C.τn0 (T z2)) = _; rw [hlin, hsh, Homeomorph.symm_apply_eq]
                ext k; fin_cases k <;> simp [T, swA0B2MkShift, z2, EuclideanSpace.single]
              have hΦ_eq : C.Φ z0 = WithLp.toLp 2 ![s₁, -(1 / 2), -(9 * (s₂ + 1 / 2)), 9 * v₂] := by
                change C.ψ_uNeg (C.ψ_uPos (C.τ_neg (C.τ_pos (C.Φ_st (C.σ z0))))) = _
                rw [hst_eq, (C.hτp_fix z2 (Or.inr (Or.inl hfl_p))).1, hτn_eq,
                  (C.huP_fix' _ (Or.inr (Or.inl (by change (1 / 4096 : ℝ) ≤ |-(1 / 2) - 1 / 2|; norm_num)))).1,
                  (C.huN_fix _ (Or.inl (by dsimp [swA0B2MkUChi]; ring))).1]
              rw [hΦ_eq]; refine swA0B2_snd_gt ?_; change _ < (-(9 * (s₂ + 1 / 2))) ^ 2 + (9 * v₂) ^ 2; rw [neg_sq]
              rcases houtN with h | h
              · have : (17 / 16 : ℝ) ^ 2 < (9 * (s₂ + 1 / 2)) ^ 2 := by
                  rw [← sq_abs (9 * (s₂ + 1 / 2)), abs_mul, abs_of_pos (by norm_num)]; nlinarith [abs_nonneg (s₂ + 1 / 2)]
                nlinarith [sq_nonneg (9 * v₂)]
              · exact h
            · exact hst_snd hβ (by rw [hσN]; exact not_le.mp hv8)
          · push Not at hflP hflN
            have hgap := swBBPushS2Bump_outside_flanks (by norm_num : (0 : ℝ) < 1 / 72) (by norm_num)
              (by linarith : (1 - 2 * (1 / 72 : ℝ)) / 8 < |s₂ - 1 / 2|)
              (by linarith : (1 - 2 * (1 / 72 : ℝ)) / 8 < |s₂ + 1 / 2|)
            have hpre_v1 : (C.Φ_pre z0) 2 = 9 / 8 - (9 / 4 : ℝ) * swBBPushS2Bump (1 / 72) s₂ := by
              change (C.τ_neg (C.τ_pos (C.Φ_st (C.σ z0)))) 2 = _
              rw [C.hτ_keep _ 2 (by decide), C.hst_oth _ 2 (by decide), hσ0]; rfl
            have hge35 : (35 / 32 : ℝ) ≤ |(C.Φ_pre z0) 2| := by
              rw [hpre_v1, show 9 / 8 - (9 / 4 : ℝ) * swBBPushS2Bump (1 / 72) s₂ =
                (9 / 8 : ℝ) * (1 - 2 * swBBPushS2Bump (1 / 72) s₂) by ring, abs_mul, abs_of_pos (by norm_num)]; linarith
            have hψ_id : C.ψ_uNeg (C.ψ_uPos (C.Φ_pre z0)) = C.Φ_pre z0 := by
              rw [(C.huP_fix' _ (Or.inr (Or.inr (Or.inl hge35)))).1, (C.huN_fix' _ (Or.inr (Or.inr (Or.inl hge35)))).1]
            change (17 / 16 : ℝ) < ‖euc4SndCLM (C.ψ_uNeg (C.ψ_uPos (C.Φ_pre z0)))‖; rw [hψ_id]
            have h2s : (35 / 32 : ℝ) ^ 2 ≤ ((C.Φ_pre z0) 2) ^ 2 := by
              rw [← sq_abs ((C.Φ_pre z0) 2)]; nlinarith [abs_nonneg ((C.Φ_pre z0) 2)]
            exact swA0B2_snd_gt (by nlinarith [sq_nonneg ((C.Φ_pre z0) 3)])

/-- **Wide-`z₃` Flank-Safe Unsheared Conformal 2-Hit Finger (`swFinalGroupA0B_wideZ3_model2HitFinger`)**. -/
theorem swFinalGroupA0B_wideZ3_model2HitFinger :
    ∃ Φ : Euc4 ≃ₜ Euc4,
      ContDiff ℝ ∞ Φ ∧
      ContDiff ℝ ∞ Φ.symm ∧
      (∀ z : Euc4, (1 / 8 ≤ |z 0| ∨ 5 / 8 ≤ |z 1| ∨ 73 / 64 ≤ |z 2| ∨ 5 / 4 ≤ |z 3|) →
        Φ z = z ∧ Φ.symm z = z) ∧
      (∀ s₁ s₂ dv v₂ : ℝ, |s₁| ≤ 1 / 16 → |dv| ≤ 1 / 8192 →
        |s₂ - 1 / 2| ≤ 17 / 144 + 1 / 2048 → |v₂| ≤ 17 / 144 + 1 / 2048 →
        Φ (WithLp.toLp 2 ![s₁, s₂, 9 / 8 + dv, v₂]) =
          WithLp.toLp 2 ![s₁, 1 / 2 - dv / 9, 9 * (s₂ - 1 / 2), 9 * v₂]) ∧
      (∀ s₁ s₂ dv v₂ : ℝ, |s₁| ≤ 1 / 16 → |dv| ≤ 1 / 8192 →
        |s₂ + 1 / 2| ≤ 17 / 144 + 1 / 2048 → |v₂| ≤ 17 / 144 + 1 / 2048 →
        Φ (WithLp.toLp 2 ![s₁, s₂, 9 / 8 + dv, v₂]) =
          WithLp.toLp 2 ![s₁, -(1 / 2) + dv / 9, -(9 * (s₂ + 1 / 2)), 9 * v₂]) ∧
      (∀ s₁ s₂ v₂ : ℝ, |s₁| ≤ 1 / 16 →
        (17 / 144 < |s₂ - 1 / 2| ∨ (17 / 16 : ℝ) ^ 2 < (9 * (s₂ - 1 / 2)) ^ 2 + (9 * v₂) ^ 2) →
        (17 / 144 < |s₂ + 1 / 2| ∨ (17 / 16 : ℝ) ^ 2 < (9 * (s₂ + 1 / 2)) ^ 2 + (9 * v₂) ^ 2) →
        let w := Φ (WithLp.toLp 2 ![s₁, s₂, 9 / 8, v₂])
        (17 / 16 : ℝ) < ‖euc4SndCLM w‖ ∧
        (w 2 = -(9 / 8) ∨ 3 / 8 < |w 1| ∨ (|w 2| ≤ 9 / 8 ∧ 19 / 16 ≤ |w 3|))) ∧
      (∀ z : Euc4, Φ z 0 = z 0) := by
  obtain ⟨C⟩ := swFinalGroupA0B2A_exists_core
  refine ⟨C.Φ, C.hΦ_cd, C.hΦ_symm, C.hΦ_fix, swA0B2_flP_exact C, swA0B2_flN_exact C, swA0B2_kept_sheet C, fun z => ?_⟩
  have hsh (c : ℝ) (w : Euc4) : swA0B2MkShift c w 0 = w 0 ∧ (swA0B2MkShift c).symm w 0 = w 0 :=
    ⟨by simp [swA0B2MkShift, EuclideanSpace.single], by simp [swA0B2MkShift, EuclideanSpace.single]⟩
  dsimp only [SwFinalGroupA0BWideZ3Core.Φ, SwFinalGroupA0BWideZ3Core.Φ_pre,
    SwFinalGroupA0BWideZ3Core.τ_pos, SwFinalGroupA0BWideZ3Core.τ_neg]
  simp only [Homeomorph.trans_apply]
  rw [C.huN_oth _ 0 (by decide), C.huP_oth _ 0 (by decide), (hsh _ _).2, C.hτn0_oth _ 0 (by decide),
    (hsh _ _).1, (hsh _ _).2, C.hτp0_oth _ 0 (by decide), (hsh _ _).1,
    C.hst_oth _ 0 (by decide), C.hσ_oth _ 0 (by decide)]

end WideZ3ModelFinger

#print axioms Poincare4DModern.Core.swFinalGroupA0B_wideZ3_model2HitFinger

end Poincare4DModern.Core
