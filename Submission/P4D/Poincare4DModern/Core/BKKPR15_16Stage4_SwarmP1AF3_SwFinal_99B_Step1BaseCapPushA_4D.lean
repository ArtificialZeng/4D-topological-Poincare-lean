/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_SwFinal_GroupA3_CollarAndRadiiFields4D
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_SwFinal_GroupA4_UnifiedABPerCrossingPack4D
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_SwMultiGlue_06A_BPartnerDockWithSeamAndFormula4D

set_option maxSynthPendingDepth 3

noncomputable section


/-!
# Endgame Step 1 Slice A: Centered Seam Diffeo & Front-Door Chart (`SwFinal_99B_Step1BaseCapPushA_4D`)
(`BKKPR15_16Stage4_SwarmP1AF3_SwFinal_99B_Step1BaseCapPushA_4D`)

Compact (`≤ 18 KB`), zero-`sorry` geometric building blocks for Step 1:
1. **`swFinal99B_step1_centeredSeamDiffeo`**: centered `c₁` (`|c₁| ≤ 1`) + target height
   `z₂₀ ∈ [9/8, 5/4]` 4-axis box-shift seam diffeomorphism (`z_arr ↦ ![0, c₁, z₂₀, 0]`)
   supported strictly inside `{|z 0| < 1/8 ∧ |z 1 - c₁| < 1/16 ∧ 1 < ‖snd4 z‖ < 2 ∧ |z 3| < 1/8}`.
2. **`swFinal99B_step1_frontChart_props`**: front-door affine diffeomorphism
   `L z := ![z 2, c₁ + z 0, z₂₀ + (1/512) * z 3, z 1]` mapping `ball 0 (1/16)` into `Usub`
   (compatible with both `SwFinal_GroupA0B` `9/8` and R1-D's `SwFinal_GroupA0B4` `5/4`).

All declarations depend strictly on `[propext, Classical.choice, Quot.sound]`.
-/

set_option autoImplicit false
set_option linter.unusedVariables true
set_option maxHeartbeats 1200000
set_option maxRecDepth 4096

noncomputable section

namespace Poincare4DModern.Core

open Set Metric Topology Function Filter
open Poincare4DModern.DiffTop
open scoped Manifold ContDiff Classical

section CenteredSeamAndFrontChart

lemma s1bp_snd_norm_sq (z : Euc4) :
    ‖euc4SndCLM z‖ ^ 2 = (z 2) ^ 2 + (z 3) ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
  simp [euc4SndCLM, euc4ToEuc2Prod, Real.norm_eq_abs, sq_abs]

private lemma s1bp_oneAxis_boxShift4D
    (j : Fin 4) (c_mid r_in r_out : Fin 4 → ℝ)
    (hr0 : ∀ k, 0 < r_in k) (hrlt : ∀ k, r_in k < r_out k) (shift : ℝ) :
    ∃ Φ : SmoothEucDiffeo 4,
      (∀ z : Euc4, (∃ k : Fin 4, r_out k ≤ |z k - c_mid k|) → Φ.toEquiv z = z) ∧
      (∀ z : Euc4, (∀ k : Fin 4, |z k - c_mid k| ≤ r_in k) →
        |z j + shift - c_mid j| ≤ r_in j →
        Φ.toEquiv z = z + shift • EuclideanSpace.single j (1 : ℝ)) := by
  let c_vec : Euc4 := WithLp.toLp 2 c_mid
  let f : Fin 4 → Euc4 → ℝ := fun k w =>
    if k = j then (1 : ℝ) else swBBPushPlateau1D (r_in k) (r_out k) (w k)
  let χ₀ : Euc4 → ℝ := fun w => f 0 w * f 1 w * f 2 w * f 3 w
  have hf_cd (k : Fin 4) : ContDiff ℝ ∞ (f k) := by
    dsimp only [f]; split_ifs
    · exact contDiff_const
    · exact (swBBPushPlateau1D_contDiff (r_in k) (r_out k)).comp (EuclideanSpace.proj (𝕜 := ℝ) k).contDiff
  have hf_bd (k : Fin 4) (w : Euc4) : 0 ≤ f k w ∧ f k w ≤ 1 := by
    dsimp only [f]; split_ifs
    · exact ⟨zero_le_one, le_rfl⟩
    · exact swBBPushPlateau1D_bounds (r_in k) (r_out k) (w k)
  have hf_indep (k : Fin 4) (w : Euc4) (t : ℝ) :
      f k (w + t • EuclideanSpace.single j (1 : ℝ)) = f k w := by
    dsimp only [f]; split_ifs with hkj
    · rfl
    · simp [EuclideanSpace.single, hkj]
  have hχ_cd : ContDiff ℝ ∞ χ₀ := (((hf_cd 0).mul (hf_cd 1)).mul (hf_cd 2)).mul (hf_cd 3)
  have hχ_indep (w : Euc4) (t : ℝ) : χ₀ (w + t • EuclideanSpace.single j (1 : ℝ)) = χ₀ w := by
    dsimp only [χ₀]; rw [hf_indep 0, hf_indep 1, hf_indep 2, hf_indep 3]
  have hχ_bd (w : Euc4) : |χ₀ w| ≤ 1 := by
    obtain ⟨h0a, h0b⟩ := hf_bd 0 w; obtain ⟨h1a, h1b⟩ := hf_bd 1 w
    obtain ⟨h2a, h2b⟩ := hf_bd 2 w; obtain ⟨h3a, h3b⟩ := hf_bd 3 w
    have h01 : 0 ≤ f 0 w * f 1 w ∧ f 0 w * f 1 w ≤ 1 := ⟨mul_nonneg h0a h1a, by nlinarith⟩
    have h012 : 0 ≤ f 0 w * f 1 w * f 2 w ∧ f 0 w * f 1 w * f 2 w ≤ 1 := ⟨mul_nonneg h01.1 h2a, by nlinarith⟩
    have hnn : 0 ≤ χ₀ w := mul_nonneg h012.1 h3a
    rw [abs_of_nonneg hnn]; nlinarith
  obtain ⟨Φ₀, hΦ₀_cd, hΦ₀_symm, _, hΦ₀_fix, hΦ₀_lin⟩ :=
    swBBPush_kStep_coordShift4D j hχ_cd hχ_indep hχ_bd (hr0 j) (hrlt j) shift
  let T : Euc4 ≃ₜ Euc4 := (Homeomorph.subRight c_vec).trans (Φ₀.trans (Homeomorph.addRight c_vec))
  refine ⟨⟨T.toEquiv, (hΦ₀_cd.comp (contDiff_id.sub contDiff_const)).add contDiff_const,
      (hΦ₀_symm.comp (contDiff_id.sub contDiff_const)).add contDiff_const⟩,
    fun z ⟨k, hk⟩ => ?_, fun z hz hsh => ?_⟩
  · have hfix₀ : Φ₀ (z - c_vec) = z - c_vec := by
      apply (hΦ₀_fix (z - c_vec) _).1
      by_cases hkj : k = j
      · subst hkj; exact Or.inr (by simpa [c_vec] using hk)
      · left
        have hfk0 : f k (z - c_vec) = 0 := by
          simp only [f, hkj, ↓reduceIte]
          exact swBBPushPlateau1D_zero_of_ge (hr0 k).le (hrlt k) (by simpa [c_vec] using hk)
        change f 0 (z - c_vec) * f 1 (z - c_vec) * f 2 (z - c_vec) * f 3 (z - c_vec) = 0
        fin_cases k <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk] at hfk0 <;> simp [hfk0]
    change Φ₀ (z - c_vec) + c_vec = z; rw [hfix₀, sub_add_cancel]
  · have hfk1 (k : Fin 4) : f k (z - c_vec) = 1 := by
      dsimp only [f]; split_ifs
      · rfl
      · exact swBBPushPlateau1D_one_of_le (hr0 k).le (hrlt k) (by simpa [c_vec] using hz k)
    have hχ1 : χ₀ (z - c_vec) = 1 := by dsimp only [χ₀]; rw [hfk1 0, hfk1 1, hfk1 2, hfk1 3]; norm_num
    have hlin := hΦ₀_lin (z - c_vec) (by simpa [c_vec] using hz j) (by
      rw [hχ1, mul_one, show (z - c_vec) j + shift = z j + shift - c_mid j by simp [c_vec]; ring]; exact hsh)
    rw [hχ1, mul_one] at hlin; change Φ₀ (z - c_vec) + c_vec = _; rw [hlin]; abel

/-- **Theorem 1 (`swFinal99B_step1_centeredSeamDiffeo`)**:
Centered `c₁` (`|c₁| ≤ 1`) + target height `z₂₀ ∈ [9/8, 5/4]` 4-axis box-shift seam diffeomorphism
mapping `z_arr ↦ ![0, c₁, z₂₀, 0]` inside `{|z 0| < 1/8 ∧ |z 1 - c₁| < 1/16 ∧ 1 < ‖snd4 z‖ < 2 ∧ |z 3| < 1/8}`. -/
theorem swFinal99B_step1_centeredSeamDiffeo
    {c₁ z₂₀ : ℝ} (hc1 : |c₁| ≤ 1) (hz20_lo : 9 / 8 ≤ z₂₀) (hz20_hi : z₂₀ ≤ 5 / 4)
    (z_arr : Euc4) (hz0 : |z_arr 0| < 1 / 64) (hz1 : |z_arr 1 - c₁| < 1 / 64)
    (hz2_lo : 1 / 2 < z_arr 2) (hz2_hi : z_arr 2 < 9 / 8) (hz3 : |z_arr 3| < 1 / 64)
    (hnorm : 1 < ‖euc4SndCLM z_arr‖) :
    ∃ (B_seam K_seam : Set Euc4) (Ψ_seam : SmoothEucDiffeo 4),
      IsOpen B_seam ∧ IsCompact K_seam ∧ B_seam ⊆ K_seam ∧
      K_seam ⊆ {z : Euc4 | |z 0| < 1 / 8 ∧ |z 1 - c₁| < 1 / 16 ∧
        1 < ‖euc4SndCLM z‖ ∧ ‖euc4SndCLM z‖ < 2 ∧ |z 3| < 1 / 8} ∧
      (∀ z : Euc4, z ∉ B_seam → Ψ_seam.toEquiv z = z) ∧
      Ψ_seam.toEquiv z_arr = WithLp.toLp 2 ![0, c₁, z₂₀, 0] := by
  have hη : 0 < (z_arr 2) ^ 2 + (z_arr 3) ^ 2 - 1 := by
    have hsq := s1bp_snd_norm_sq z_arr; nlinarith [norm_nonneg (euc4SndCLM z_arr)]
  let δ_a : ℝ := min (1 / 32) (((z_arr 2) ^ 2 + (z_arr 3) ^ 2 - 1) / 8)
  have hδa0 : 0 < δ_a := lt_min (by norm_num) (div_pos hη (by norm_num))
  have hδa32 : δ_a ≤ 1 / 32 := min_le_left _ _
  have hδa_η : δ_a ≤ ((z_arr 2) ^ 2 + (z_arr 3) ^ 2 - 1) / 8 := min_le_right _ _
  let cA : Fin 4 → ℝ := ![0, c₁, (z_arr 2 - δ_a / 2 + (z₂₀ + 1 / 16)) / 2, z_arr 3]
  let rA_out : Fin 4 → ℝ := ![1 / 16, 1 / 32, ((z₂₀ + 1 / 16) - (z_arr 2 - δ_a / 2)) / 2, δ_a / 2]
  let rA_in : Fin 4 → ℝ := ![1 / 32, 1 / 64, ((z₂₀ + 1 / 16) - z_arr 2) / 2, δ_a / 4]
  have hrA0 : ∀ k, 0 < rA_in k := fun k => by fin_cases k <;> simp [rA_in] <;> linarith
  have hrAlt : ∀ k, rA_in k < rA_out k := fun k => by fin_cases k <;> simp [rA_in, rA_out] <;> linarith
  obtain ⟨Φ_A, hA_fix, hA_move⟩ := s1bp_oneAxis_boxShift4D 2 cA rA_in rA_out hrA0 hrAlt (z₂₀ - z_arr 2)
  let cB : Fin 4 → ℝ := ![0, c₁, z₂₀, 0]
  let rB_out : Fin 4 → ℝ := ![1 / 16, 1 / 32, 1 / 16, 1 / 16]
  let rB_in : Fin 4 → ℝ := ![1 / 32, 1 / 64, 1 / 32, 1 / 32]
  have hrB0 : ∀ k, 0 < rB_in k := fun k => by fin_cases k <;> norm_num [rB_in]
  have hrBlt : ∀ k, rB_in k < rB_out k := fun k => by fin_cases k <;> norm_num [rB_in, rB_out]
  obtain ⟨Φ_B0, hB0_fix, hB0_move⟩ := s1bp_oneAxis_boxShift4D 0 cB rB_in rB_out hrB0 hrBlt (-(z_arr 0))
  obtain ⟨Φ_B1, hB1_fix, hB1_move⟩ := s1bp_oneAxis_boxShift4D 1 cB rB_in rB_out hrB0 hrBlt (c₁ - z_arr 1)
  obtain ⟨Φ_B3, hB3_fix, hB3_move⟩ := s1bp_oneAxis_boxShift4D 3 cB rB_in rB_out hrB0 hrBlt (-(z_arr 3))
  let Ψ_seam : SmoothEucDiffeo 4 := Φ_A.trans (Φ_B0.trans (Φ_B1.trans Φ_B3))
  let B_A : Set Euc4 := {z : Euc4 | ∀ k : Fin 4, |z k - cA k| < rA_out k}
  let K_A : Set Euc4 := {z : Euc4 | ∀ k : Fin 4, |z k - cA k| ≤ rA_out k}
  let B_B : Set Euc4 := {z : Euc4 | ∀ k : Fin 4, |z k - cB k| < rB_out k}
  let K_B : Set Euc4 := {z : Euc4 | ∀ k : Fin 4, |z k - cB k| ≤ rB_out k}
  have hOpenBox (c r : Fin 4 → ℝ) : IsOpen {z : Euc4 | ∀ k : Fin 4, |z k - c k| < r k} := by
    rw [show {z : Euc4 | ∀ k : Fin 4, |z k - c k| < r k} = ⋂ k : Fin 4, {z : Euc4 | |z k - c k| < r k} by ext; simp]
    exact isOpen_iInter_of_finite fun k => isOpen_lt ((EuclideanSpace.proj (𝕜 := ℝ) k).continuous.sub continuous_const).abs continuous_const
  have hCptBox (c r : Fin 4 → ℝ) (hR : ∀ k, |c k| + r k ≤ 3) : IsCompact {z : Euc4 | ∀ k : Fin 4, |z k - c k| ≤ r k} := by
    have hcl : IsClosed {z : Euc4 | ∀ k : Fin 4, |z k - c k| ≤ r k} := by
      rw [show {z : Euc4 | ∀ k : Fin 4, |z k - c k| ≤ r k} = ⋂ k : Fin 4, {z : Euc4 | |z k - c k| ≤ r k} by ext; simp]
      exact isClosed_iInter fun k => isClosed_le ((EuclideanSpace.proj (𝕜 := ℝ) k).continuous.sub continuous_const).abs continuous_const
    refine (isCompact_closedBall (0 : Euc4) 6).of_isClosed_subset hcl fun z hz => ?_
    rw [mem_closedBall_zero_iff]
    have hc (k : Fin 4) : (z k) ^ 2 ≤ 9 := by
      have hzk : |z k| ≤ 3 := by have := abs_add_le (z k - c k) (c k); rw [sub_add_cancel] at this; linarith [hz k, hR k]
      rw [← sq_abs]; nlinarith [abs_nonneg (z k)]
    have hsq : ‖z‖ ^ 2 = (z 0) ^ 2 + (z 1) ^ 2 + (z 2) ^ 2 + (z 3) ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_four]; simp [Real.norm_eq_abs, sq_abs]
    nlinarith [norm_nonneg z, hc 0, hc 1, hc 2, hc 3]
  refine ⟨B_A ∪ B_B, K_A ∪ K_B, Ψ_seam, (hOpenBox cA rA_out).union (hOpenBox cB rB_out),
    (hCptBox cA rA_out fun k => by
      fin_cases k
      · change |(0 : ℝ)| + 1 / 16 ≤ 3; norm_num
      · change |c₁| + 1 / 32 ≤ 3; linarith
      · change |(z_arr 2 - δ_a / 2 + (z₂₀ + 1 / 16)) / 2| + ((z₂₀ + 1 / 16 - (z_arr 2 - δ_a / 2)) / 2) ≤ 3
        rw [abs_of_pos (by linarith)]; linarith
      · change |z_arr 3| + δ_a / 2 ≤ 3; linarith).union
    (hCptBox cB rB_out fun k => by
      fin_cases k
      · change |(0 : ℝ)| + 1 / 16 ≤ 3; norm_num
      · change |c₁| + 1 / 32 ≤ 3; linarith
      · change |z₂₀| + 1 / 16 ≤ 3; rw [abs_of_pos (by linarith)]; linarith
      · change |(0 : ℝ)| + 1 / 16 ≤ 3; norm_num),
    Set.union_subset_union (fun _ h k => (h k).le) (fun _ h k => (h k).le),
    ?_, ?_, ?_⟩
  · rintro z (hzA | hzB)
    · have h0 : |z 0| ≤ 1 / 16 := by simpa [cA, rA_out] using hzA 0
      have h1 : |z 1 - c₁| ≤ 1 / 32 := by simpa [cA, rA_out] using hzA 1
      have h2 : -(rA_out 2) ≤ z 2 - cA 2 ∧ z 2 - cA 2 ≤ rA_out 2 := abs_le.mp (hzA 2)
      have h3 : -(δ_a / 2) ≤ z 3 - z_arr 3 ∧ z 3 - z_arr 3 ≤ δ_a / 2 := abs_le.mp (hzA 3)
      simp only [cA, rA_out, Matrix.cons_val] at h2
      have h2_lo : z_arr 2 - δ_a / 2 ≤ z 2 := by linarith
      have h2_hi : z 2 ≤ 21 / 16 := by linarith
      have h3_abs : |z 3| < 1 / 8 := by
        have := abs_sub_abs_le_abs_sub (z 3) (z_arr 3); linarith [abs_le.mpr h3]
      have hsq := s1bp_snd_norm_sq z
      have hgt1 : 1 < (z 2) ^ 2 + (z 3) ^ 2 := by
        have h2sq : (z_arr 2) ^ 2 - (9 / 8) * δ_a ≤ (z 2) ^ 2 := by nlinarith
        have h3diff : |(z 3) ^ 2 - (z_arr 3) ^ 2| ≤ δ_a / 2 := by
          rw [show (z 3) ^ 2 - (z_arr 3) ^ 2 = (z 3 - z_arr 3) * (z 3 + z_arr 3) by ring, abs_mul]
          have hsum : |z 3 + z_arr 3| ≤ 1 := by linarith [abs_add_le (z 3) (z_arr 3)]
          have hsub : |z 3 - z_arr 3| ≤ δ_a / 2 := abs_le.mpr h3
          nlinarith [abs_nonneg (z 3 - z_arr 3), abs_nonneg (z 3 + z_arr 3)]
        linarith [(abs_le.mp h3diff).1]
      have hlt4 : (z 2) ^ 2 + (z 3) ^ 2 < 4 := by
        have h3sq : (z 3) ^ 2 ≤ (1 / 8 : ℝ) ^ 2 := by rw [← sq_abs]; nlinarith [abs_nonneg (z 3)]
        nlinarith
      exact ⟨by linarith, by linarith, by nlinarith [norm_nonneg (euc4SndCLM z)],
        by nlinarith [norm_nonneg (euc4SndCLM z)], h3_abs⟩
    · have h0 : |z 0| ≤ 1 / 16 := by simpa [cB, rB_out] using hzB 0
      have h1 : |z 1 - c₁| ≤ 1 / 32 := by simpa [cB, rB_out] using hzB 1
      have h2 := abs_le.mp (show |z 2 - z₂₀| ≤ 1 / 16 from hzB 2)
      have h3 : |z 3| ≤ 1 / 16 := by simpa [cB, rB_out] using hzB 3
      have hsq := s1bp_snd_norm_sq z
      have h3sq : (z 3) ^ 2 ≤ (1 / 16 : ℝ) ^ 2 := by rw [← sq_abs]; nlinarith [abs_nonneg (z 3)]
      exact ⟨by linarith, by linarith, by nlinarith [norm_nonneg (euc4SndCLM z), sq_nonneg (z 3)],
        by nlinarith [norm_nonneg (euc4SndCLM z)], by linarith⟩
  · intro z hz
    have hnotA : ∃ k : Fin 4, rA_out k ≤ |z k - cA k| := by
      by_contra h; push Not at h; exact hz (Or.inl h)
    have hnotB : ∃ k : Fin 4, rB_out k ≤ |z k - cB k| := by
      by_contra h; push Not at h; exact hz (Or.inr h)
    change Φ_B3.toEquiv (Φ_B1.toEquiv (Φ_B0.toEquiv (Φ_A.toEquiv z))) = z
    rw [hA_fix z hnotA, hB0_fix z hnotB, hB1_fix z hnotB, hB3_fix z hnotB]
  · have hstepA : Φ_A.toEquiv z_arr = WithLp.toLp 2 ![z_arr 0, z_arr 1, z₂₀, z_arr 3] := by
      rw [hA_move z_arr (fun k => by
        fin_cases k
        · simpa [cA, rA_in] using (by linarith : |z_arr 0| ≤ 1 / 32)
        · simpa [cA, rA_in] using hz1.le
        · change |z_arr 2 - (z_arr 2 - δ_a / 2 + (z₂₀ + 1 / 16)) / 2| ≤ ((z₂₀ + 1 / 16) - z_arr 2) / 2
          rw [abs_le]; constructor <;> linarith
        · simpa [cA, rA_in] using (by positivity : (0 : ℝ) ≤ δ_a / 4))
        (by change |z_arr 2 + (z₂₀ - z_arr 2) - (z_arr 2 - δ_a / 2 + (z₂₀ + 1 / 16)) / 2| ≤ ((z₂₀ + 1 / 16) - z_arr 2) / 2
            rw [abs_le]; constructor <;> linarith)]
      ext k; fin_cases k <;> simp [EuclideanSpace.single]
    let z₁ : Euc4 := WithLp.toLp 2 ![z_arr 0, z_arr 1, z₂₀, z_arr 3]
    have hstepB0 : Φ_B0.toEquiv z₁ = WithLp.toLp 2 ![0, z_arr 1, z₂₀, z_arr 3] := by
      rw [hB0_move z₁ (fun k => by
        fin_cases k
        · simpa [z₁, cB, rB_in] using (by linarith : |z_arr 0| ≤ 1 / 32)
        · simpa [z₁, cB, rB_in] using hz1.le
        · simp [z₁, cB, rB_in]
        · simpa [z₁, cB, rB_in] using (by linarith : |z_arr 3| ≤ 1 / 32))
        (by simp [z₁, cB, rB_in])]
      ext k; fin_cases k <;> simp [z₁, EuclideanSpace.single]
    let z₂ : Euc4 := WithLp.toLp 2 ![0, z_arr 1, z₂₀, z_arr 3]
    have hstepB1 : Φ_B1.toEquiv z₂ = WithLp.toLp 2 ![0, c₁, z₂₀, z_arr 3] := by
      rw [hB1_move z₂ (fun k => by
        fin_cases k
        · simp [z₂, cB, rB_in]
        · simpa [z₂, cB, rB_in] using hz1.le
        · simp [z₂, cB, rB_in]
        · simpa [z₂, cB, rB_in] using (by linarith : |z_arr 3| ≤ 1 / 32))
        (by simp [z₂, cB, rB_in])]
      ext k; fin_cases k <;> simp [z₂, EuclideanSpace.single]
    let z₃ : Euc4 := WithLp.toLp 2 ![0, c₁, z₂₀, z_arr 3]
    have hstepB3 : Φ_B3.toEquiv z₃ = WithLp.toLp 2 ![0, c₁, z₂₀, 0] := by
      rw [hB3_move z₃ (fun k => by
        fin_cases k
        · simp [z₃, cB, rB_in]
        · simp [z₃, cB, rB_in]
        · simp [z₃, cB, rB_in]
        · simpa [z₃, cB, rB_in] using (by linarith : |z_arr 3| ≤ 1 / 32))
        (by simp [z₃, cB, rB_in])]
      ext k; fin_cases k <;> simp [z₃, EuclideanSpace.single]
    change Φ_B3.toEquiv (Φ_B1.toEquiv (Φ_B0.toEquiv (Φ_A.toEquiv z_arr))) = _
    rw [hstepA, hstepB0, hstepB1, hstepB3]

/-- **Theorem 2 (`swFinal99B_step1_frontChart_props`)**:
Front-door affine chart `L z := ![z 2, c₁ + z 0, z₂₀ + (1/512) * z 3, z 1]` on `ball 0 (1/16)`
mapping into `swFinalGroupA4Usub` for any `|c₁| ≤ 57/200` and `z₂₀ ∈ [9/8, 5/4]`. -/
theorem swFinal99B_step1_frontChart_props {c₁ z₂₀ : ℝ} (hc1 : |c₁| ≤ 57 / 200)
    (hz20_lo : 9 / 8 ≤ z₂₀) (hz20_hi : z₂₀ ≤ 5 / 4) :
    let L : Euc4 → Euc4 := fun z => WithLp.toLp 2 ![z 2, c₁ + z 0, z₂₀ + (1 / 512 : ℝ) * z 3, z 1]
    ContDiff ℝ ∞ L ∧ (∀ z, Function.Bijective (fderiv ℝ L z)) ∧ Function.Injective L ∧
      MapsTo L (Metric.ball (0 : Euc4) (1 / 16)) swFinalGroupA4Usub := by
  intro L
  let Linv : Euc4 → Euc4 := fun w => WithLp.toLp 2 ![w 1 - c₁, w 3, w 0, 512 * (w 2 - z₂₀)]
  have hLcd : ContDiff ℝ ∞ L :=
    (EuclideanSpace.equiv (Fin 4) ℝ).symm.toContinuousLinearEquiv.contDiff.comp (contDiff_pi.mpr fun k => by
      fin_cases k
      · exact (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 4)).contDiff
      · exact contDiff_const.add (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 4)).contDiff
      · exact contDiff_const.add (contDiff_const.mul (EuclideanSpace.proj (𝕜 := ℝ) (3 : Fin 4)).contDiff)
      · exact (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 4)).contDiff)
  have hIcd : ContDiff ℝ ∞ Linv :=
    (EuclideanSpace.equiv (Fin 4) ℝ).symm.toContinuousLinearEquiv.contDiff.comp (contDiff_pi.mpr fun k => by
      fin_cases k
      · exact (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 4)).contDiff.sub contDiff_const
      · exact (EuclideanSpace.proj (𝕜 := ℝ) (3 : Fin 4)).contDiff
      · exact (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 4)).contDiff
      · exact contDiff_const.mul ((EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 4)).contDiff.sub contDiff_const))
  have hleft (z : Euc4) : Linv (L z) = z := by ext k; fin_cases k <;> simp [L, Linv]
  refine ⟨hLcd, fun z => ?_, Function.LeftInverse.injective hleft, fun z hz => ?_⟩
  · have hcomp : fderiv ℝ Linv (L z) ∘L fderiv ℝ L z = ContinuousLinearMap.id ℝ Euc4 := by
      rw [← fderiv_comp z (hIcd.differentiable (by simp) _) (hLcd.differentiable (by simp) z),
        show Linv ∘ L = id from funext hleft, fderiv_id]
    have hinj : Function.Injective (fderiv ℝ L z) := fun v₁ v₂ hv => by
      have h1 := congrArg (fun T : Euc4 →L[ℝ] Euc4 => T v₁) hcomp
      have h2 := congrArg (fun T : Euc4 →L[ℝ] Euc4 => T v₂) hcomp
      simpa [ContinuousLinearMap.comp_apply] using h1.symm.trans ((congrArg _ hv).trans h2)
    exact ⟨hinj, LinearMap.injective_iff_surjective.mp hinj⟩
  · have hc (k : Fin 4) : |z k| < 1 / 16 :=
      (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le z k).trans_lt (mem_ball_zero_iff.mp hz)
    have h1 : |c₁ + z 0| < 11 / 16 := (abs_add_le c₁ (z 0)).trans_lt (by linarith [hc 0])
    have hsq := s1bp_snd_norm_sq (L z)
    change ‖euc4SndCLM (L z)‖ ^ 2 = (z₂₀ + (1 / 512 : ℝ) * z 3) ^ 2 + (z 1) ^ 2 at hsq
    have h2 : |z₂₀ + (1 / 512 : ℝ) * z 3| ≤ 21 / 16 :=
      abs_le.mpr ⟨by linarith [(abs_lt.mp (hc 3)).1], by linarith [(abs_lt.mp (hc 3)).2]⟩
    have h2s : (z₂₀ + (1 / 512 : ℝ) * z 3) ^ 2 ≤ (21 / 16 : ℝ) ^ 2 := by
      rw [← sq_abs]; nlinarith [abs_nonneg (z₂₀ + (1 / 512 : ℝ) * z 3)]
    have h3s : (z 1) ^ 2 ≤ (1 / 16 : ℝ) ^ 2 := by rw [← sq_abs]; nlinarith [abs_nonneg (z 1), hc 1]
    exact ⟨by change |z 2| < 3 / 16; linarith [hc 2], h1, by nlinarith [norm_nonneg (euc4SndCLM (L z))]⟩

lemma s1bp_normalFlip_euc2Prod (σ : Bool) (u v : Euc 2) :
    cdxAstraV3B_normalFlip σ (euc2ProdToEuc4 (u, v)) =
      euc2ProdToEuc4 (u, swRSpliceReflY2D (!σ) v) := by
  have hrel := swRSpliceReflY2D_apply (!σ) v
  cases σ
  · ext i; fin_cases i
    · rfl
    · rfl
    · change v 0 = (swRSpliceReflY2D true v) 0; simpa only [Bool.not_false] using hrel.1.symm
    · simpa [cdxAstraV3B_normalFlip, cdxAstraV3B_coordinateFlip, euc2ProdToEuc4, mkEuc4] using hrel.2.symm
  · ext i; fin_cases i
    · rfl
    · rfl
    · change v 0 = (swRSpliceReflY2D false v) 0; simpa only [Bool.not_true] using hrel.1.symm
    · change -((euc2ProdToEuc4 (u, v)) 3) = (swRSpliceReflY2D false v) 1
      have h2 := hrel.2; simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h2; rw [h2]; rfl

lemma s1bp_flankOffset_norm (b : Bool) :
    ‖swFinalGroupA3_flankOffset b‖ = (9 / 2 : ℝ) * (1 / 4096) := by
  have hsq : ‖swFinalGroupA3_flankOffset b‖ ^ 2 = ((9 / 2 : ℝ) * (1 / 4096)) ^ 2 := by
    cases b <;> simp [swFinalGroupA3_flankOffset, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two,
      Real.norm_eq_abs, sq_abs]
  nlinarith [norm_nonneg (swFinalGroupA3_flankOffset b)]

lemma s1bp_pkeep_w_bounds {u_loc : Euc 2} {isPos : Bool} {s₁ dv : ℝ}
    (hs1 : |s₁| ≤ 1 / 16) (hdv : |dv| ≤ 1 / 8192)
    (hlo : (17 / 16 : ℝ) * (1 / 4096) ≤ ‖u_loc - swFinalGroupA3_flankOffset isPos‖)
    (hhi : ‖u_loc - swFinalGroupA3_flankOffset isPos‖ ≤ (1 + 1 / 512) * (17 / 16) * (1 / 4096)) :
    let w : Euc4 := if isPos then
      WithLp.toLp 2 ![s₁, 1 / 2 - dv / 9, (u_loc 0 - (9 / 2) * (1 / 4096)) / (1 / 4096), u_loc 1 / (1 / 4096)]
    else
      WithLp.toLp 2 ![s₁, -(1 / 2) + dv / 9, -((u_loc 0 + (9 / 2) * (1 / 4096)) / (1 / 4096)), u_loc 1 / (1 / 4096)]
    w ∈ swFinalGroupA4Usub ∧ 3 / 8 < |w 1| ∧ |w 1| < 5 / 8 ∧
      ‖euc4SndCLM w‖ = ‖u_loc - swFinalGroupA3_flankOffset isPos‖ / (1 / 4096) ∧
      (17 / 16 : ℝ) ≤ ‖euc4SndCLM w‖ := by
  intro w
  have hwn : ‖euc4SndCLM w‖ = ‖u_loc - swFinalGroupA3_flankOffset isPos‖ / (1 / 4096) := by
    have hsq : ‖euc4SndCLM w‖ ^ 2 = (‖u_loc - swFinalGroupA3_flankOffset isPos‖ / (1 / 4096)) ^ 2 := by
      cases isPos <;>
        (rw [s1bp_snd_norm_sq, div_pow, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two];
         simp [w, swFinalGroupA3_flankOffset, Real.norm_eq_abs, sq_abs]; ring)
    nlinarith [norm_nonneg (euc4SndCLM w), norm_nonneg (u_loc - swFinalGroupA3_flankOffset isPos)]
  cases isPos
  · refine ⟨⟨by change |s₁| < 3 / 16; linarith,
      by change |-(1 / 2) + dv / 9| < 11 / 16; rw [abs_lt]; constructor <;> linarith [(abs_le.mp hdv).1, (abs_le.mp hdv).2],
      by rw [hwn]; linarith⟩,
      by change 3 / 8 < |-(1 / 2) + dv / 9|; rw [abs_of_neg (by linarith [(abs_le.mp hdv).2])]; linarith [(abs_le.mp hdv).2],
      by change |-(1 / 2) + dv / 9| < 5 / 8; rw [abs_of_neg (by linarith [(abs_le.mp hdv).2])]; linarith [(abs_le.mp hdv).1],
      hwn, by rw [hwn]; linarith⟩
  · refine ⟨⟨by change |s₁| < 3 / 16; linarith,
      by change |1 / 2 - dv / 9| < 11 / 16; rw [abs_lt]; constructor <;> linarith [(abs_le.mp hdv).1, (abs_le.mp hdv).2],
      by rw [hwn]; linarith⟩,
      by change 3 / 8 < |1 / 2 - dv / 9|; rw [abs_of_pos (by linarith [(abs_le.mp hdv).2])]; linarith [(abs_le.mp hdv).2],
      by change |1 / 2 - dv / 9| < 5 / 8; rw [abs_of_pos (by linarith [(abs_le.mp hdv).2])]; linarith [(abs_le.mp hdv).1],
      hwn, by rw [hwn]; linarith⟩

lemma s1bp_rim_push_eq {u_loc : Euc 2} {isPos : Bool} {scale s_sig : ℝ} {q : attachingRegion}
    (hu_def : u_loc = swFinalGroupA3_flankOffset isPos + ((17 / 16 : ℝ) * (1 / 4096)) • q.1.1.1) :
    let dv : ℝ := -(s_sig * ((1 / 512 : ℝ) * scale) * q.1.2.1 1)
    let δ_r : ℝ := (1 / 512 : ℝ) * (scale / 9)
    ‖u_loc - swFinalGroupA3_flankOffset isPos‖ ≤ (1 + 1 / 512) * (17 / 16) * (1 / 4096) ∧
    (if isPos then
      WithLp.toLp 2 ![scale * q.1.2.1 0, 1 / 2 - dv / 9,
        (u_loc 0 - (9 / 2) * (1 / 4096)) / (1 / 4096), u_loc 1 / (1 / 4096)]
    else
      WithLp.toLp 2 ![scale * q.1.2.1 0, -(1 / 2) + dv / 9,
        -((u_loc 0 + (9 / 2) * (1 / 4096)) / (1 / 4096)), u_loc 1 / (1 / 4096)]) =
    euc2ProdToEuc4
      (WithLp.toLp 2 ![scale * q.1.2.1 0,
        if isPos then 1 / 2 + s_sig * δ_r * q.1.2.1 1 else -(1 / 2) - s_sig * δ_r * q.1.2.1 1],
       (17 / 16 : ℝ) • tgReflX2D isPos q.1.1.1) := by
  intro dv δ_r
  have hu1 : ‖q.1.1.1‖ = 1 := mem_sphere_zero_iff_norm.mp q.2
  have hsub : u_loc - swFinalGroupA3_flankOffset isPos = ((17 / 16 : ℝ) * (1 / 4096)) • q.1.1.1 := by
    rw [hu_def, add_sub_cancel_left]
  refine ⟨by rw [hsub, norm_smul, Real.norm_of_nonneg (by positivity), hu1, mul_one]; norm_num, ?_⟩
  cases isPos <;>
    (ext k; fin_cases k
     · rfl
     · dsimp only [dv, δ_r, euc2ProdToEuc4, mkEuc4]; simp; ring
     · simp [hu_def, swFinalGroupA3_flankOffset, tgReflX2D, euc2ProdToEuc4, mkEuc4]; ring
     · simp [hu_def, swFinalGroupA3_flankOffset, tgReflX2D, euc2ProdToEuc4, mkEuc4]; ring)

end CenteredSeamAndFrontChart

#print axioms Poincare4DModern.Core.swFinal99B_step1_centeredSeamDiffeo
#print axioms Poincare4DModern.Core.swFinal99B_step1_frontChart_props

end Poincare4DModern.Core
