/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_SwFinal_99B_Step1SigmaGraph4D

set_option maxSynthPendingDepth 3

noncomputable section


/-!
# Endgame Step 1 Pre-Slide Slice A0: Core-Invariant Seam Slide (`SwFinal_99B_Step1PreFlatA0_4D`)
(`BKKPR15_16Stage4_SwarmP1AF3_SwFinal_99B_Step1PreFlatA0_4D`)

Zero-`SwFinal_99B`-dependency Stage-1 seam slide `s1pf_seam_hi_coreInv`:
shifts `(w 0, w 2)` from `![w₀, c₁, w₂, 0]` to `![0, c₁, 11/8, 0]` inside
`Φ_ch '' K_seam` (`|w 0| ≤ 1/2048 ∧ |w 1 - c₁| ≤ 1/2048 ∧ 1 + δ_lo ≤ w 2 ≤ 45/32 ∧ |w 3| ≤ 1/2048`),
preserving `(w 1, w 3)` pointwise everywhere (hence preserving `Σ_p = {w 1 = c₁ ∧ w 3 = 0}`).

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

section SeamHiCoreInv

theorem s1pf_seam_hi_coreInv
    {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {Φ_ch : Euc4 → M} {c₁ δ_lo : ℝ} (hc1 : |c₁| ≤ 57 / 200)
    (hδ0 : 0 < δ_lo) (hδ32 : δ_lo ≤ 1 / 32)
    (hΦ_cd : ContMDiffOn (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ Φ_ch swFinalGroupA4Usub)
    (hΦ_bij : ∀ z ∈ swFinalGroupA4Usub,
      Function.Bijective (fderiv ℝ (chartAt Euc4 (Φ_ch z) ∘ Φ_ch) z))
    (hΦ_inj : Set.InjOn Φ_ch swFinalGroupA4Usub)
    {z_arr : Euc4} (hz0 : |z_arr 0| < 1 / 4096) (hz1 : z_arr 1 = c₁)
    (hz2_lo : 1 + 2 * δ_lo ≤ z_arr 2) (hz2_hi : z_arr 2 < 11 / 8) (hz3 : z_arr 3 = 0) :
    let K_seam : Set Euc4 := {w : Euc4 | |w 0| ≤ 1 / 2048 ∧ |w 1 - c₁| ≤ 1 / 2048 ∧
      1 + δ_lo ≤ w 2 ∧ w 2 ≤ 45 / 32 ∧ |w 3| ≤ 1 / 2048}
    ∃ Φ_seam : SmoothDiffeo4D M,
      IsCompact K_seam ∧ K_seam ⊆ swFinalGroupA4Usub ∧
      (∀ y : M, y ∉ Φ_ch '' K_seam → Φ_seam y = y) ∧
      MapsTo Φ_seam (Φ_ch '' K_seam) (Φ_ch '' K_seam) ∧
      (∀ w ∈ swFinalGroupA4Usub, ∃ w' ∈ swFinalGroupA4Usub,
        Φ_seam (Φ_ch w) = Φ_ch w' ∧ w' 1 = w 1 ∧ w' 3 = w 3 ∧ (w ∈ K_seam → w' ∈ K_seam)) ∧
      Φ_seam (Φ_ch z_arr) = Φ_ch (WithLp.toLp 2 ![0, c₁, 11 / 8, 0]) := by
  intro K_seam
  have hU_open : IsOpen swFinalGroupA4Usub :=
    (isOpen_lt (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 4)).continuous.abs continuous_const).inter
      ((isOpen_lt (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 4)).continuous.abs continuous_const).inter
        (isOpen_lt euc4SndCLM.continuous.norm continuous_const))
  let B_seam : Set Euc4 := {w : Euc4 | |w 0| < 1 / 2048 ∧ |w 1 - c₁| < 1 / 2048 ∧
    1 + δ_lo < w 2 ∧ w 2 < 45 / 32 ∧ |w 3| < 1 / 2048}
  have hB_open : IsOpen B_seam :=
    (isOpen_lt (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 4)).continuous.abs continuous_const).inter
      ((isOpen_lt ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 4)).continuous.sub continuous_const).abs continuous_const).inter
        ((isOpen_lt continuous_const (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 4)).continuous).inter
          ((isOpen_lt (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 4)).continuous continuous_const).inter
            (isOpen_lt (EuclideanSpace.proj (𝕜 := ℝ) (3 : Fin 4)).continuous.abs continuous_const))))
  have hBK : B_seam ⊆ K_seam := fun _ h => ⟨h.1.le, h.2.1.le, h.2.2.1.le, h.2.2.2.1.le, h.2.2.2.2.le⟩
  have hK_cpt : IsCompact K_seam := by
    have hcl : IsClosed K_seam :=
      (isClosed_le (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 4)).continuous.abs continuous_const).inter
        ((isClosed_le ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 4)).continuous.sub continuous_const).abs continuous_const).inter
          ((isClosed_le continuous_const (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 4)).continuous).inter
            ((isClosed_le (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 4)).continuous continuous_const).inter
              (isClosed_le (EuclideanSpace.proj (𝕜 := ℝ) (3 : Fin 4)).continuous.abs continuous_const))))
    refine (isCompact_closedBall (0 : Euc4) 4).of_isClosed_subset hcl fun w hw => ?_
    rw [mem_closedBall_zero_iff]
    have hw1a : |w 1| ≤ 57 / 200 + 1 / 2048 := by
      have := abs_add_le (w 1 - c₁) c₁; rw [sub_add_cancel] at this; linarith [hw.2.1]
    have hsq : ‖w‖ ^ 2 = (w 0) ^ 2 + (w 1) ^ 2 + (w 2) ^ 2 + (w 3) ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_four]; simp [Real.norm_eq_abs, sq_abs]
    have h0s : (w 0) ^ 2 ≤ (1 / 2048 : ℝ) ^ 2 := by rw [← sq_abs]; nlinarith [abs_nonneg (w 0), hw.1]
    have h1s : (w 1) ^ 2 ≤ (57 / 200 + 1 / 2048 : ℝ) ^ 2 := by rw [← sq_abs]; nlinarith [abs_nonneg (w 1)]
    have h2s : (w 2) ^ 2 ≤ (45 / 32 : ℝ) ^ 2 := by nlinarith [hw.2.2.1, hw.2.2.2.1]
    have h3s : (w 3) ^ 2 ≤ (1 / 2048 : ℝ) ^ 2 := by rw [← sq_abs]; nlinarith [abs_nonneg (w 3), hw.2.2.2.2]
    nlinarith [norm_nonneg w]
  have hKU : K_seam ⊆ swFinalGroupA4Usub := fun w hw => by
    have hw1a : |w 1| < 11 / 16 := by
      have := abs_add_le (w 1 - c₁) c₁; rw [sub_add_cancel] at this; linarith [hw.2.1]
    refine ⟨hw.1.trans_lt (by norm_num), hw1a, ?_⟩
    have hsq := s1sg_snd_norm_sq w
    have h3s : (w 3) ^ 2 ≤ (1 / 2048 : ℝ) ^ 2 := by rw [← sq_abs]; nlinarith [abs_nonneg (w 3), hw.2.2.2.2]
    nlinarith [norm_nonneg (euc4SndCLM w), hw.2.2.1, hw.2.2.2.1]
  let m₂ : ℝ := (1 + δ_lo + 45 / 32) / 2
  let R₂ : ℝ := (45 / 32 - (1 + δ_lo)) / 2
  let r₂ : ℝ := R₂ - min (δ_lo / 2) (1 / 64)
  have hr₂_pos : 0 < r₂ := by
    have hle : min (δ_lo / 2) (1 / 64) ≤ 1 / 64 := min_le_right _ _
    dsimp only [r₂, R₂]; linarith
  have hr₂_lt : r₂ < R₂ := by
    have hpos : 0 < min (δ_lo / 2) (1 / 64) := lt_min (by positivity) (by norm_num)
    dsimp only [r₂]; linarith
  let c_vec : Euc4 := WithLp.toLp 2 ![0, c₁, m₂, 0]
  have hsub0 (w : Euc4) : (w - c_vec) 0 = w 0 := by simp [c_vec]
  have hsub1 (w : Euc4) : (w - c_vec) 1 = w 1 - c₁ := by simp [c_vec]
  have hsub2 (w : Euc4) : (w - c_vec) 2 = w 2 - m₂ := by simp [c_vec]
  have hsub3 (w : Euc4) : (w - c_vec) 3 = w 3 := by simp [c_vec]
  let χ₀ : Euc4 → ℝ := fun z =>
    swBBPushPlateau1D (1 / 4096) (1 / 2048) (z 1) *
      swBBPushPlateau1D r₂ R₂ (z 2) * swBBPushPlateau1D (1 / 4096) (1 / 2048) (z 3)
  have hχ₀_cd : ContDiff ℝ ∞ χ₀ :=
    (((swBBPushPlateau1D_contDiff _ _).comp (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 4)).contDiff).mul
      ((swBBPushPlateau1D_contDiff _ _).comp (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 4)).contDiff)).mul
      ((swBBPushPlateau1D_contDiff _ _).comp (EuclideanSpace.proj (𝕜 := ℝ) (3 : Fin 4)).contDiff)
  have hχ₀_ind (z : Euc4) (t : ℝ) : χ₀ (z + t • EuclideanSpace.single (0 : Fin 4) (1 : ℝ)) = χ₀ z := by
    simp [χ₀, EuclideanSpace.single]
  have hχ₀_bd (z : Euc4) : |χ₀ z| ≤ 1 := by
    have h1 := swBBPushPlateau1D_bounds (1 / 4096) (1 / 2048) (z 1)
    have h2 := swBBPushPlateau1D_bounds r₂ R₂ (z 2)
    have h3 := swBBPushPlateau1D_bounds (1 / 4096) (1 / 2048) (z 3)
    have h12 : 0 ≤ swBBPushPlateau1D (1 / 4096) (1 / 2048) (z 1) * swBBPushPlateau1D r₂ R₂ (z 2) ∧
        swBBPushPlateau1D (1 / 4096) (1 / 2048) (z 1) * swBBPushPlateau1D r₂ R₂ (z 2) ≤ 1 :=
      ⟨mul_nonneg h1.1 h2.1, by nlinarith⟩
    rw [abs_of_nonneg (mul_nonneg h12.1 h3.1)]; nlinarith
  obtain ⟨Φ₀, hΦ₀_cd, hΦ₀_symm, hΦ₀_keep, hΦ₀_fix, hΦ₀_lin⟩ :=
    swBBPush_kStep_coordShift4D (0 : Fin 4) hχ₀_cd hχ₀_ind hχ₀_bd
      (a := 1 / 4096) (b := 1 / 2048) (by norm_num) (by norm_num) (-(z_arr 0))
  let χ₂ : Euc4 → ℝ := fun z =>
    swBBPushPlateau1D (1 / 4096) (1 / 2048) (z 0) *
      swBBPushPlateau1D (1 / 4096) (1 / 2048) (z 1) * swBBPushPlateau1D (1 / 4096) (1 / 2048) (z 3)
  have hχ₂_cd : ContDiff ℝ ∞ χ₂ :=
    (((swBBPushPlateau1D_contDiff _ _).comp (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 4)).contDiff).mul
      ((swBBPushPlateau1D_contDiff _ _).comp (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 4)).contDiff)).mul
      ((swBBPushPlateau1D_contDiff _ _).comp (EuclideanSpace.proj (𝕜 := ℝ) (3 : Fin 4)).contDiff)
  have hχ₂_ind (z : Euc4) (t : ℝ) : χ₂ (z + t • EuclideanSpace.single (2 : Fin 4) (1 : ℝ)) = χ₂ z := by
    simp [χ₂, EuclideanSpace.single]
  have hχ₂_bd (z : Euc4) : |χ₂ z| ≤ 1 := by
    have h0 := swBBPushPlateau1D_bounds (1 / 4096) (1 / 2048) (z 0)
    have h1 := swBBPushPlateau1D_bounds (1 / 4096) (1 / 2048) (z 1)
    have h3 := swBBPushPlateau1D_bounds (1 / 4096) (1 / 2048) (z 3)
    have h01 : 0 ≤ swBBPushPlateau1D (1 / 4096) (1 / 2048) (z 0) * swBBPushPlateau1D (1 / 4096) (1 / 2048) (z 1) ∧
        swBBPushPlateau1D (1 / 4096) (1 / 2048) (z 0) * swBBPushPlateau1D (1 / 4096) (1 / 2048) (z 1) ≤ 1 :=
      ⟨mul_nonneg h0.1 h1.1, by nlinarith⟩
    rw [abs_of_nonneg (mul_nonneg h01.1 h3.1)]; nlinarith
  obtain ⟨Φ₂, hΦ₂_cd, hΦ₂_symm, hΦ₂_keep, hΦ₂_fix, hΦ₂_lin⟩ :=
    swBBPush_kStep_coordShift4D (2 : Fin 4) hχ₂_cd hχ₂_ind hχ₂_bd hr₂_pos hr₂_lt (11 / 8 - z_arr 2)
  let T₀ : Euc4 ≃ₜ Euc4 := (Homeomorph.subRight c_vec).trans (Φ₀.trans (Homeomorph.addRight c_vec))
  let T₂ : Euc4 ≃ₜ Euc4 := (Homeomorph.subRight c_vec).trans (Φ₂.trans (Homeomorph.addRight c_vec))
  let ψ : SmoothEucDiffeo 4 :=
    ⟨(T₀.trans T₂).toEquiv,
      (hΦ₂_cd.comp (((hΦ₀_cd.comp (contDiff_id.sub contDiff_const)).add contDiff_const).sub contDiff_const)).add contDiff_const,
      (hΦ₀_symm.comp (((hΦ₂_symm.comp (contDiff_id.sub contDiff_const)).add contDiff_const).sub contDiff_const)).add contDiff_const⟩
  have hT0_fix (w : Euc4) (hw : w ∉ B_seam) : T₀ w = w := by
    have hnot : 1 / 2048 ≤ |w 0| ∨ 1 / 2048 ≤ |w 1 - c₁| ∨ w 2 ≤ 1 + δ_lo ∨ 45 / 32 ≤ w 2 ∨ 1 / 2048 ≤ |w 3| := by
      by_contra h; push Not at h; exact hw ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2⟩
    have hf : Φ₀ (w - c_vec) = w - c_vec := by
      apply (hΦ₀_fix (w - c_vec) _).1
      rcases hnot with h0 | h1 | h2a | h2b | h3
      · right; rw [hsub0]; exact h0
      · left; dsimp only [χ₀]; rw [hsub1, swBBPushPlateau1D_zero_of_ge (by norm_num) (by norm_num) h1, zero_mul, zero_mul]
      · left; dsimp only [χ₀]
        have hge : R₂ ≤ |(w - c_vec) 2| := by
          rw [hsub2, abs_of_nonpos (by dsimp only [m₂]; linarith)]; dsimp only [m₂, R₂]; linarith
        rw [swBBPushPlateau1D_zero_of_ge hr₂_pos.le hr₂_lt hge, mul_zero, zero_mul]
      · left; dsimp only [χ₀]
        have hge : R₂ ≤ |(w - c_vec) 2| := by
          rw [hsub2, abs_of_nonneg (by dsimp only [m₂]; linarith)]; dsimp only [m₂, R₂]; linarith
        rw [swBBPushPlateau1D_zero_of_ge hr₂_pos.le hr₂_lt hge, mul_zero, zero_mul]
      · left; dsimp only [χ₀]; rw [hsub3, swBBPushPlateau1D_zero_of_ge (by norm_num) (by norm_num) h3, mul_zero]
    change Φ₀ (w - c_vec) + c_vec = w; rw [hf, sub_add_cancel]
  have hT2_fix (w : Euc4) (hw : w ∉ B_seam) : T₂ w = w := by
    have hnot : 1 / 2048 ≤ |w 0| ∨ 1 / 2048 ≤ |w 1 - c₁| ∨ w 2 ≤ 1 + δ_lo ∨ 45 / 32 ≤ w 2 ∨ 1 / 2048 ≤ |w 3| := by
      by_contra h; push Not at h; exact hw ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2⟩
    have hf : Φ₂ (w - c_vec) = w - c_vec := by
      apply (hΦ₂_fix (w - c_vec) _).1
      rcases hnot with h0 | h1 | h2a | h2b | h3
      · left; dsimp only [χ₂]; rw [hsub0, swBBPushPlateau1D_zero_of_ge (by norm_num) (by norm_num) h0, zero_mul, zero_mul]
      · left; dsimp only [χ₂]; rw [hsub1, swBBPushPlateau1D_zero_of_ge (by norm_num) (by norm_num) h1, mul_zero, zero_mul]
      · right; rw [hsub2, abs_of_nonpos (by dsimp only [m₂]; linarith)]; dsimp only [m₂, R₂]; linarith
      · right; rw [hsub2, abs_of_nonneg (by dsimp only [m₂]; linarith)]; dsimp only [m₂, R₂]; linarith
      · left; dsimp only [χ₂]; rw [hsub3, swBBPushPlateau1D_zero_of_ge (by norm_num) (by norm_num) h3, mul_zero]
    change Φ₂ (w - c_vec) + c_vec = w; rw [hf, sub_add_cancel]
  have hψ_fix (w : Euc4) (hw : w ∉ B_seam) : ψ.toEquiv w = w := by
    change T₂ (T₀ w) = w; rw [hT0_fix w hw, hT2_fix w hw]
  have hψ_keep (w : Euc4) : ψ.toEquiv w 1 = w 1 ∧ ψ.toEquiv w 3 = w 3 := by
    change (Φ₂ (Φ₀ (w - c_vec) + c_vec - c_vec) + c_vec) 1 = w 1 ∧
      (Φ₂ (Φ₀ (w - c_vec) + c_vec - c_vec) + c_vec) 3 = w 3
    rw [add_sub_cancel_right]
    exact ⟨by simp [hΦ₂_keep _ 1 (by decide), hΦ₀_keep _ 1 (by decide)],
      by simp [hΦ₂_keep _ 3 (by decide), hΦ₀_keep _ 3 (by decide)]⟩
  have hψ_arr : ψ.toEquiv z_arr = WithLp.toLp 2 ![0, c₁, 11 / 8, 0] := by
    have hz2_in : |z_arr 2 - m₂| ≤ r₂ := by
      have hle1 : min (δ_lo / 2) (1 / 64) ≤ δ_lo / 2 := min_le_left _ _
      have hle2 : min (δ_lo / 2) (1 / 64) ≤ 1 / 64 := min_le_right _ _
      rw [abs_le]; dsimp only [m₂, r₂, R₂]; constructor <;> linarith
    have hχ0_1 : χ₀ (z_arr - c_vec) = 1 := by
      dsimp only [χ₀]
      rw [hsub1, hsub2, hsub3,
        swBBPushPlateau1D_one_of_le (by norm_num) (by norm_num) (by rw [hz1, sub_self, abs_zero]; norm_num),
        swBBPushPlateau1D_one_of_le hr₂_pos.le hr₂_lt hz2_in,
        swBBPushPlateau1D_one_of_le (by norm_num) (by norm_num) (by rw [hz3, abs_zero]; norm_num)]
      norm_num
    have hT0_z : T₀ z_arr = WithLp.toLp 2 ![0, c₁, z_arr 2, 0] := by
      have hl := hΦ₀_lin (z_arr - c_vec) (by rw [hsub0]; exact hz0.le)
        (by rw [hsub0, hχ0_1, mul_one]; simp)
      change Φ₀ (z_arr - c_vec) + c_vec = _
      rw [hl, hχ0_1, mul_one]; ext k; fin_cases k <;> simp [c_vec, hz1, hz3, EuclideanSpace.single]
    let z_mid : Euc4 := WithLp.toLp 2 ![0, c₁, z_arr 2, 0]
    have hχ2_1 : χ₂ (z_mid - c_vec) = 1 := by
      dsimp only [χ₂]
      rw [hsub0, hsub1, hsub3,
        swBBPushPlateau1D_one_of_le (by norm_num) (by norm_num) (by simp [z_mid]),
        swBBPushPlateau1D_one_of_le (by norm_num) (by norm_num) (by simp [z_mid]),
        swBBPushPlateau1D_one_of_le (by norm_num) (by norm_num) (by simp [z_mid])]
      norm_num
    have h11_in : |11 / 8 - m₂| ≤ r₂ := by
      have hle1 : min (δ_lo / 2) (1 / 64) ≤ δ_lo / 2 := min_le_left _ _
      have hle2 : min (δ_lo / 2) (1 / 64) ≤ 1 / 64 := min_le_right _ _
      rw [abs_le]; dsimp only [m₂, r₂, R₂]; constructor <;> linarith
    have hT2_z : T₂ z_mid = WithLp.toLp 2 ![0, c₁, 11 / 8, 0] := by
      have hl := hΦ₂_lin (z_mid - c_vec) (by rw [hsub2]; simpa [z_mid] using hz2_in)
        (by rw [hsub2, hχ2_1, mul_one]; simpa [z_mid] using h11_in)
      change Φ₂ (z_mid - c_vec) + c_vec = _
      rw [hl, hχ2_1, mul_one]; ext k; fin_cases k <;> simp [z_mid, c_vec, EuclideanSpace.single]
    change T₂ (T₀ z_arr) = _; rw [hT0_z]; exact hT2_z
  obtain ⟨Φ_seam, hΦs_on, hΦs_out, hΦs_map⟩ := exists_smoothDiffeo4D_of_compact_supported
    hU_open hB_open hK_cpt hBK hKU hΦ_cd hΦ_bij hΦ_inj ψ hψ_fix
  have hψ_mapsK (w : Euc4) (hw : w ∈ K_seam) : ψ.toEquiv w ∈ K_seam := by
    by_cases hwB : w ∈ B_seam
    · by_contra hnK
      have hfix := hψ_fix (ψ.toEquiv w) (fun h => hnK (hBK h))
      exact hnK (hBK ((ψ.toEquiv.injective hfix).symm ▸ hwB))
    · rw [hψ_fix w hwB]; exact hw
  refine ⟨Φ_seam, hK_cpt, hKU, fun y hy => hΦs_out y fun h => hy (Set.image_mono hBK h), ?_, ?_, ?_⟩
  · rintro _ ⟨w, hwK, rfl⟩
    by_cases hwB : w ∈ B_seam
    · exact Set.image_mono hBK (hΦs_map ⟨w, hwB, rfl⟩)
    · rw [hΦs_on w hwK, hψ_fix w hwB]; exact ⟨w, hwK, rfl⟩
  · intro w hwU
    by_cases hwK : w ∈ K_seam
    · exact ⟨ψ.toEquiv w, hKU (hψ_mapsK w hwK), hΦs_on w hwK, (hψ_keep w).1, (hψ_keep w).2, fun _ => hψ_mapsK w hwK⟩
    · have hnot : Φ_ch w ∉ Φ_ch '' B_seam := fun ⟨z, hzB, hEq⟩ =>
        hwK (hΦ_inj (hKU (hBK hzB)) hwU hEq ▸ hBK hzB)
      exact ⟨w, hwU, hΦs_out _ hnot, rfl, rfl, fun h => (hwK h).elim⟩
  · have hzK : z_arr ∈ K_seam := ⟨hz0.le.trans (by norm_num), by rw [hz1, sub_self, abs_zero]; norm_num,
      by linarith, by linarith, by rw [hz3, abs_zero]; norm_num⟩
    rw [hΦs_on z_arr hzK, hψ_arr]

end SeamHiCoreInv

#print axioms Poincare4DModern.Core.s1pf_seam_hi_coreInv

end Poincare4DModern.Core
