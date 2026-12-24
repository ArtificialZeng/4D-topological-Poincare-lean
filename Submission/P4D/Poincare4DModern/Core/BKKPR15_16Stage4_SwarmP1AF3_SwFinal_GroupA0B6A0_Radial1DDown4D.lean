/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_SwFinal_GroupA0B4A_Slow1DDiffeo4D

set_option maxSynthPendingDepth 3

noncomputable section


/-!
# Endgame Group A0B6A0: 1D Radial-Squared Drop Diffeomorphism (`SwFinal_GroupA0B6A0`)
(`BKKPR15_16Stage4_SwarmP1AF3_SwFinal_GroupA0B6A0_Radial1DDown4D`)

Builds the smooth 1D diffeomorphism `h_down : ℝ → ℝ` compressing `[(17/16)², (17/16*(1+1/512))²]`
into `[1 + δ/2, 1 + δ]` while fixing `s ≤ 1 + δ/4` and `s ≥ 2 * (1132/1000) - (1 + δ/4)`.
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

section BackSwapRadial1D

lemma swA0B6_snd_norm_sq (z : Euc4) : ‖euc4SndCLM z‖ ^ 2 = (z 2) ^ 2 + (z 3) ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
  simp [euc4SndCLM, euc4ToEuc2Prod, Real.norm_eq_abs, sq_abs]

lemma swA0B6_contDiff_sndSq : ContDiff ℝ ∞ (fun z : Euc4 => ‖euc4SndCLM z‖ ^ 2) := by
  have hEq : (fun z : Euc4 => ‖euc4SndCLM z‖ ^ 2) = fun z => (z 2) ^ 2 + (z 3) ^ 2 :=
    funext swA0B6_snd_norm_sq
  rw [hEq]
  exact ((EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 4)).contDiff.pow 2).add
    ((EuclideanSpace.proj (𝕜 := ℝ) (3 : Fin 4)).contDiff.pow 2)

/-- 1D smooth radial-squared drop diffeomorphism `h_down : ℝ → ℝ` fixing `s ≤ 1 + δ/4`
and `s ≥ 2 * (1132/1000) - (1 + δ/4)` while compressing `[(17/16)², (17/16 * (1 + 1/512))²]`
strictly inside `[1 + δ/2, 1 + δ]`. -/
theorem swFinalGroupA0B6A0_1d_radialSq_down {δ : ℝ} (hδ0 : 0 < δ) (hδ64 : δ ≤ 1 / 64) :
    let s_lo : ℝ := 1 + δ / 4
    let s_c : ℝ := 1132 / 1000
    let s_hi : ℝ := 2 * s_c - s_lo
    ∃ (h_down : ℝ → ℝ) (ε_0 : ℝ),
      0 < ε_0 ∧ ε_0 ≤ 1 ∧ ContDiff ℝ ∞ h_down ∧
      (∀ s : ℝ, ε_0 ≤ deriv h_down s) ∧
      (∀ s : ℝ, (s ≤ s_lo ∨ s_hi ≤ s) → h_down s = s) ∧
      (∀ s : ℝ, s ∈ Icc ((17 / 16 : ℝ) ^ 2) (((17 / 16 : ℝ) * (1 + 1 / 512)) ^ 2) →
        h_down s ∈ Icc (1 + δ / 2) (1 + δ)) ∧
      (∀ s : ℝ, s ∈ Ioo s_lo s_hi → h_down s ∈ Ioo s_lo s_hi) ∧
      (∀ s : ℝ, s_lo < s → s_lo < h_down s) ∧
      (∀ s : ℝ, s < s_hi → h_down s < s_hi) := by
  intro s_lo s_c s_hi
  have hW : 0 < s_c - s_lo := by dsimp only [s_c, s_lo]; linarith
  have hW_lo : 1 / 10 < s_c - s_lo := by dsimp only [s_c, s_lo]; linarith
  let W : ℝ := s_c - s_lo
  have hW_pos : 0 < W := hW
  have hW_ne : W ≠ 0 := hW_pos.ne'
  have h256W : (256 * W) * ((1 / 256 : ℝ) / W) = 1 := by
    rw [mul_div_assoc', mul_right_comm, mul_div_cancel_right₀ _ hW_ne]; norm_num
  have hW_c0 : (0 : ℝ) < (1 / 256 : ℝ) / W := div_pos (by norm_num) hW_pos
  have hW_mul : ((1 / 256 : ℝ) / W) * W = 1 / 256 := div_mul_cancel₀ _ hW_ne
  let A : ℝ → ℝ := fun s => 1 / 128 + (1 / 256) / W * (s - s_c)
  let Ainv : ℝ → ℝ := fun t => s_c + (256 * W) * (t - 1 / 128)
  have hAinvA (s : ℝ) : Ainv (A s) = s := by
    dsimp only [A, Ainv]; rw [add_sub_cancel_left, ← mul_assoc, h256W, one_mul]; ring
  let R_s : ℝ := (1 / 256) / W * (1 / 200)
  let u₁_star : ℝ := A (1 + (3 / 4) * δ)
  let ε_y : ℝ := min (1 / 2) (δ / 8 / (1 / 200))
  have hRs0 : 0 < R_s := mul_pos hW_c0 (by norm_num)
  have hRs_hi : R_s < 1 / 256 := by
    dsimp only [R_s]; rw [div_mul_eq_mul_div, div_lt_iff₀ hW_pos]; nlinarith [show (1 / 10 : ℝ) < W from hW_lo]
  have hε0 : 0 < ε_y := lt_min (by norm_num) (div_pos (by linarith) (by norm_num))
  have hε1 : ε_y ≤ 1 := (min_le_left _ _).trans (by norm_num)
  have hε_prod : ε_y * (1 / 200 : ℝ) ≤ δ / 8 := by
    have hle : ε_y ≤ (δ / 8) / (1 / 200) := min_le_right _ _
    exact (mul_le_mul_of_nonneg_right hle (by norm_num)).trans_eq (div_mul_cancel₀ _ (by norm_num))
  have hA_gt (s : ℝ) (hs : s_lo < s) : 1 / 256 < A s := by
    dsimp only [A]
    have h1 : s - s_c = (s - s_lo) - W := by dsimp only [W]; ring
    rw [h1, mul_sub, hW_mul]; linarith [mul_pos hW_c0 (sub_pos.mpr hs)]
  have hA_lt (s : ℝ) (hs : s < s_c) : A s < 3 / 256 := by
    dsimp only [A]; linarith [mul_neg_of_pos_of_neg hW_c0 (sub_neg.mpr hs)]
  have hu_lo : 1 / 256 < u₁_star := hA_gt _ (by dsimp only [s_lo]; linarith)
  have hu_hi : u₁_star < 3 / 256 := hA_lt _ (by dsimp only [s_c]; linarith)
  have hlo_in : 1 / 256 < u₁_star - ε_y * R_s := by
    rw [show u₁_star - ε_y * R_s = A (1 + (3 / 4) * δ - ε_y * (1 / 200)) by dsimp only [u₁_star, R_s, A]; ring]
    exact hA_gt _ (by dsimp only [s_lo]; linarith)
  have hhi_in : u₁_star + ε_y * R_s < 3 / 256 := by
    rw [show u₁_star + ε_y * R_s = A (1 + (3 / 4) * δ + ε_y * (1 / 200)) by dsimp only [u₁_star, R_s, A]; ring]
    exact hA_lt _ (by dsimp only [s_c]; linarith)
  obtain ⟨h_y, ε_0, hε0_p, hε0_1, hhy_cd, hhy_der, _, hhy_id, hhy_mid, _⟩ :=
    swFinalGroupA0B4_1d_slowDiffeo hu_lo hu_hi hRs0 hRs_hi hε0 hε1 hlo_in hhi_in
  let h_raw : ℝ → ℝ := fun s => Ainv (h_y (A s))
  let h_down : ℝ → ℝ := fun s => if s ≤ s_lo - W / 2 then s else h_raw s
  have hA_cd : ContDiff ℝ ∞ A := contDiff_const.add (contDiff_const.mul (contDiff_id.sub contDiff_const))
  have hAinv_cd : ContDiff ℝ ∞ Ainv := contDiff_const.add (contDiff_const.mul (contDiff_id.sub contDiff_const))
  have hhr_cd : ContDiff ℝ ∞ h_raw := hAinv_cd.comp (hhy_cd.comp hA_cd)
  have hhr_eq_id_mid (s : ℝ) (h1 : s_lo - W ≤ s) (h2 : s ≤ s_lo) : h_raw s = s := by
    have hA_ge : 0 ≤ A s := by
      dsimp only [A]; rw [show s - s_c = (s - (s_lo - W)) - 2 * W by dsimp only [W]; ring]
      rw [mul_sub, mul_comm (2 : ℝ) W, ← mul_assoc, hW_mul]; linarith [mul_nonneg hW_c0.le (sub_nonneg.mpr h1)]
    have hA_le : A s ≤ 1 / 256 := by
      dsimp only [A]; rw [show s - s_c = (s - s_lo) - W by dsimp only [W]; ring, mul_sub, hW_mul]
      linarith [mul_nonpos_of_nonneg_of_nonpos hW_c0.le (sub_nonpos.mpr h2)]
    dsimp only [h_raw]; rw [hhy_id (A s) (Or.inl (abs_le.mpr ⟨by linarith, hA_le⟩)), hAinvA s]
  have hhd_eq_id_lo (s : ℝ) (hs : s ≤ s_lo) : h_down s = s := by
    dsimp only [h_down]; split_ifs with h
    · rfl
    · exact hhr_eq_id_mid s (by linarith [hW_pos]) hs
  have hhd_eq_raw_hi (s : ℝ) (hs : s_lo - W / 2 < s) : h_down s = h_raw s := by
    dsimp only [h_down]; simp only [not_le.mpr hs, ↓reduceIte]
  have hhd_cd : ContDiff ℝ ∞ h_down := by
    rw [contDiff_iff_contDiffAt]; intro s
    by_cases hs : s < s_lo
    · exact contDiffAt_id.congr_of_eventuallyEq
        (Filter.eventually_of_mem (Iio_mem_nhds hs) fun t ht => hhd_eq_id_lo t ht.le)
    · push Not at hs
      have hgt : s_lo - W / 2 < s := by linarith [hW_pos]
      exact hhr_cd.contDiffAt.congr_of_eventuallyEq
        (Filter.eventually_of_mem (Ioi_mem_nhds hgt) fun t ht => hhd_eq_raw_hi t ht)
  have hhd_der (s : ℝ) : ε_0 ≤ deriv h_down s := by
    by_cases hs : s < s_lo
    · have hev : h_down =ᶠ[𝓝 s] id := Filter.eventually_of_mem (Iio_mem_nhds hs) fun t ht => hhd_eq_id_lo t ht.le
      rw [hev.deriv_eq, deriv_id]; exact hε0_1
    · push Not at hs
      have hgt : s_lo - W / 2 < s := by linarith [hW_pos]
      have hev : h_down =ᶠ[𝓝 s] h_raw := Filter.eventually_of_mem (Ioi_mem_nhds hgt) fun t ht => hhd_eq_raw_hi t ht
      rw [hev.deriv_eq]
      have h1 : HasDerivAt A ((1 / 256) / W) s := by
        have := (((hasDerivAt_id s).sub_const s_c).const_mul ((1 / 256) / W)).const_add (1 / 128)
        simpa [A] using this
      have h2 : HasDerivAt h_y (deriv h_y (A s)) (A s) := (hhy_cd.differentiable (by simp) (A s)).hasDerivAt
      have h3 : HasDerivAt Ainv (256 * W) (h_y (A s)) := by
        have := (((hasDerivAt_id (h_y (A s))).sub_const (1 / 128)).const_mul (256 * W)).const_add s_c
        simpa [Ainv] using this
      have hcomp := (h3.comp s (h2.comp s h1)).deriv
      have hmul : 256 * W * (deriv h_y (A s) * (1 / 256 / W)) = deriv h_y (A s) := by
        rw [mul_comm (deriv h_y (A s)), ← mul_assoc, h256W, one_mul]
      change ε_0 ≤ deriv (Ainv ∘ h_y ∘ A) s
      rw [hcomp, hmul]; exact hhy_der (A s)
  have hhd_mono : StrictMono h_down := strictMono_of_deriv_pos fun s => lt_of_lt_of_le hε0_p (hhd_der s)
  have hhd_id (s : ℝ) (hs : s ≤ s_lo ∨ s_hi ≤ s) : h_down s = s := by
    rcases hs with h | h
    · exact hhd_eq_id_lo s h
    · rw [hhd_eq_raw_hi s (by dsimp only [s_hi, W, s_c, s_lo] at h ⊢; linarith)]
      have hge : 3 / 256 ≤ A s := by
        dsimp only [A]
        have h1 : s - s_c = (s - s_hi) + W := by dsimp only [W, s_hi]; ring
        rw [h1, mul_add, hW_mul]; linarith [mul_nonneg hW_c0.le (sub_nonneg.mpr h)]
      dsimp only [h_raw]; rw [hhy_id (A s) (Or.inr (by rw [abs_of_pos (by linarith)]; exact hge)), hAinvA s]
  refine ⟨h_down, ε_0, hε0_p, hε0_1, hhd_cd, hhd_der, hhd_id, ?_, ?_,
    fun s hs => by rw [← hhd_id s_lo (Or.inl le_rfl)]; exact hhd_mono hs,
    fun s hs => by rw [← hhd_id s_hi (Or.inr le_rfl)]; exact hhd_mono hs⟩
  · intro s hs
    have hsc_bd : |s - s_c| ≤ 1 / 200 := by
      dsimp only [s_c]; rw [abs_le]; constructor <;> linarith [hs.1, hs.2]
    have hA_in : A s ∈ Icc (1 / 128 - R_s) (1 / 128 + R_s) := by
      dsimp only [A, R_s]
      exact ⟨by linarith [mul_le_mul_of_nonneg_left (abs_le.mp hsc_bd).1 hW_c0.le],
        by linarith [mul_le_mul_of_nonneg_left (abs_le.mp hsc_bd).2 hW_c0.le]⟩
    have hev : h_down s = 1 + (3 / 4) * δ + ε_y * (s - s_c) := by
      rw [hhd_eq_raw_hi s (by dsimp only [W, s_c, s_lo]; linarith [hs.1])]
      dsimp only [h_raw]; rw [hhy_mid (A s) hA_in]; dsimp only [Ainv, u₁_star, A]
      rw [show (1 / 128 : ℝ) + 1 / 256 / W * (1 + 3 / 4 * δ - s_c) +
            ε_y * (1 / 128 + 1 / 256 / W * (s - s_c) - 1 / 128) - 1 / 128 =
          (1 / 256 / W) * ((1 + 3 / 4 * δ - s_c) + ε_y * (s - s_c)) by ring,
        ← mul_assoc, h256W, one_mul]; ring
    rw [hev]; constructor <;>
      nlinarith [hε0, hε_prod, (abs_le.mp hsc_bd).1, (abs_le.mp hsc_bd).2]
  · intro s hs
    exact ⟨by rw [← hhd_id s_lo (Or.inl le_rfl)]; exact hhd_mono hs.1,
      by rw [← hhd_id s_hi (Or.inr le_rfl)]; exact hhd_mono hs.2⟩

end BackSwapRadial1D

#print axioms Poincare4DModern.Core.swFinalGroupA0B6A0_1d_radialSq_down
