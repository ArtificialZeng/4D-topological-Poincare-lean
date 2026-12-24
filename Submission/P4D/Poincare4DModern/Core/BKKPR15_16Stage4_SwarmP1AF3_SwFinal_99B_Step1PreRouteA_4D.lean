/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_Sub24Seal_10_SimultaneousAllCrossingsSpiralDockRouting4D
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_SwFinal_99B_Step1SigmaGraph4D

set_option maxSynthPendingDepth 3

noncomputable section


/-!
# Endgame Step 1 Pre-Slide Route Slice A: `w`-Preserving Tube Slide & A-`[-3/4, -1/2]` Angles
(`BKKPR15_16Stage4_SwarmP1AF3_SwFinal_99B_Step1PreRouteA_4D`)

Zero-`SwFinal_99B`-dependency routing helpers:
1. **`s1pr_guidedTube_slide_keepW`**: coord-0 guided-tube slide via `swBBPush_kStep_coordShift4D`
   preserving `(z 1, z 2, z 3)` pointwise everywhere (hence preserving `{z 2 = 0 ∧ z 3 = 0}`!).
2. **`s1pr_monotone_dockAngles_A50`**: wraps `Sub24Seal_10.sub24Seal10_simultaneous_monotone_dockAngles`
   with `#689` A-partner rescaling `t_p ∈ [-3/4, -1/2]` (so back-of-torus swap clears `(7/16)²`).
3. **`s1pr_isCompact_box` & `s1pr_rotBase_ne_of_lt`**: compact tube box & angle separation helpers.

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

section PreRouteA

lemma s1pr_rotBase_norm (θ : ℝ) : ‖rotAngle2D θ torusBaseE0‖ = 1 := by
  rw [norm_rotAngle2D, norm_torusBaseE0]

lemma s1pr_rotBase_ne_of_lt {α β : ℝ} (h1 : 0 < β - α) (h2 : β - α < 2 * Real.pi) :
    rotAngle2D α torusBaseE0 ≠ rotAngle2D β torusBaseE0 := by
  intro hEq
  have hdiff : rotAngle2D (β - α) torusBaseE0 = torusBaseE0 := by
    have hrot : ∀ a b : ℝ, rotAngle2D a (rotAngle2D b torusBaseE0) = rotAngle2D (a + b) torusBaseE0 := by
      intro a b; ext k; fin_cases k <;> simp [rotAngle2D, Real.cos_add, Real.sin_add] <;> ring
    have hinv := congrArg (rotAngle2D (-α)) hEq.symm
    rw [hrot, hrot, neg_add_cancel, rotAngle2D_zero, show -α + β = β - α by ring] at hinv
    exact hinv
  have hcos : Real.cos (β - α) = 1 := by
    simpa [rotAngle2D, torusBaseE0] using congrArg (fun v : Euc 2 => v 0) hdiff
  have hcos_lt : Real.cos (β - α) < 1 := by
    by_cases hpi : β - α ≤ Real.pi
    · have := Real.strictAntiOn_cos (Set.mem_Icc.mpr ⟨le_rfl, Real.pi_pos.le⟩) (Set.mem_Icc.mpr ⟨h1.le, hpi⟩) h1
      simpa using this
    · push Not at hpi
      have hsub : 2 * Real.pi - (β - α) ∈ Set.Ioo (0 : ℝ) Real.pi := ⟨by linarith, by linarith⟩
      have h1' := Real.strictAntiOn_cos (Set.mem_Icc.mpr ⟨le_rfl, Real.pi_pos.le⟩)
        (Set.mem_Icc.mpr ⟨hsub.1.le, hsub.2.le⟩) hsub.1
      rw [Real.cos_zero] at h1'
      have hc : Real.cos (2 * Real.pi - (β - α)) = Real.cos (β - α) := by
        rw [Real.cos_sub, Real.cos_two_pi, Real.sin_two_pi]; ring
      linarith
  linarith

lemma s1pr_isCompact_box (a b c d : ℝ) :
    IsCompact {z : Euc4 | z 0 ∈ Set.Icc a b ∧ z 1 ∈ Set.Icc c d ∧ ‖(euc4ToEuc2Prod z).2‖ ≤ d} := by
  have hcl : IsClosed {z : Euc4 | z 0 ∈ Set.Icc a b ∧ z 1 ∈ Set.Icc c d ∧ ‖(euc4ToEuc2Prod z).2‖ ≤ d} :=
    (isClosed_Icc.preimage (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 4)).continuous).inter
      ((isClosed_Icc.preimage (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 4)).continuous).inter
        (isClosed_le euc4SndCLM.continuous.norm continuous_const))
  let R : ℝ := max (max |a| |b|) (max (max |c| |d|) 1)
  refine (isCompact_closedBall (0 : Euc4) (2 * R + 1)).of_isClosed_subset hcl fun z hz => ?_
  rw [mem_closedBall_zero_iff]
  have hR0 : 0 ≤ R := le_trans (by norm_num) ((le_max_right _ _).trans (le_max_right _ _))
  have h0 : |z 0| ≤ R := by
    have ha : |a| ≤ R := (le_max_left _ _).trans (le_max_left _ _)
    have hb : |b| ≤ R := (le_max_right _ _).trans (le_max_left _ _)
    exact abs_le.mpr ⟨by linarith [hz.1.1, (abs_le.mp ha).1], by linarith [hz.1.2, (abs_le.mp hb).2]⟩
  have h1 : |z 1| ≤ R := by
    have hc : |c| ≤ R := ((le_max_left _ _).trans (le_max_left _ _)).trans (le_max_right _ _)
    have hd : |d| ≤ R := ((le_max_right _ _).trans (le_max_left _ _)).trans (le_max_right _ _)
    exact abs_le.mpr ⟨by linarith [hz.2.1.1, (abs_le.mp hc).1], by linarith [hz.2.1.2, (abs_le.mp hd).2]⟩
  have h23 : ‖euc4SndCLM z‖ ≤ R := hz.2.2.trans ((le_abs_self d).trans (((le_max_right _ _).trans (le_max_left _ _)).trans (le_max_right _ _)))
  have hsq : ‖z‖ ^ 2 = (z 0) ^ 2 + (z 1) ^ 2 + ‖euc4SndCLM z‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_four, s1sg_snd_norm_sq]; simp [Real.norm_eq_abs, sq_abs]; ring
  have h0s : (z 0) ^ 2 ≤ R ^ 2 := by rw [← sq_abs]; nlinarith [abs_nonneg (z 0)]
  have h1s : (z 1) ^ 2 ≤ R ^ 2 := by rw [← sq_abs]; nlinarith [abs_nonneg (z 1)]
  have h23s : ‖euc4SndCLM z‖ ^ 2 ≤ R ^ 2 := by nlinarith [norm_nonneg (euc4SndCLM z)]
  nlinarith [norm_nonneg z]

/-- **`w`-Preserving Guided-Tube Slide (`s1pr_guidedTube_slide_keepW`)**:
Drop-in upgrade of `swV3BGlue04_guidedTube_slide_diffeo` built directly via `swBBPush_kStep_coordShift4D`
along coordinate `0`, preserving `(z 1, z 2, z 3)` pointwise everywhere on `boxOpen`! -/
theorem s1pr_guidedTube_slide_keepW
    {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {U_tube : Set Euc4} {Φ_tube : Euc4 → M}
    (hU_open : IsOpen U_tube)
    (hΦ_cd : ContMDiffOn (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ Φ_tube U_tube)
    (hΦ_bij : ∀ z ∈ U_tube, Function.Bijective (fderiv ℝ (chartAt Euc4 (Φ_tube z) ∘ Φ_tube) z))
    (hΦ_inj : Set.InjOn Φ_tube U_tube)
    {s₀ s₁ r_t δ_t r_s r_in r_out : ℝ}
    (hs : s₀ < s₁) (hrt : 0 < r_t) (hδt : 0 < δ_t) (hrs : 0 < r_s)
    (hrin : 0 < r_in) (hrio : r_in < r_out)
    (hK_sub : {z : Euc4 | z 0 ∈ Set.Icc (s₀ - r_t - δ_t) (s₁ + r_t + δ_t) ∧
      z 1 ∈ Set.Icc (-r_s) r_s ∧ ‖(euc4ToEuc2Prod z).2‖ ≤ r_out} ⊆ U_tube) :
    let boxOpen : Set Euc4 :=
      {z : Euc4 | z 0 ∈ Set.Ioo (s₀ - r_t - δ_t) (s₁ + r_t + δ_t) ∧
        z 1 ∈ Set.Ioo (-r_s) r_s ∧ ‖(euc4ToEuc2Prod z).2‖ < r_out}
    ∃ Φ_slide : SmoothDiffeo4D M,
      (∀ x : M, x ∉ Φ_tube '' boxOpen → Φ_slide x = x) ∧
      MapsTo Φ_slide (Φ_tube '' boxOpen) (Φ_tube '' boxOpen) ∧
      (∀ z ∈ boxOpen, ∃ z' ∈ boxOpen, Φ_slide (Φ_tube z) = Φ_tube z' ∧
        z' 1 = z 1 ∧ z' 2 = z 2 ∧ z' 3 = z 3) ∧
      (∀ (t y₁ : ℝ) (w : Euc 2), |t| ≤ r_t → |y₁| ≤ r_s / 3 → ‖w‖ ≤ r_in →
        Φ_slide (Φ_tube (WithLp.toLp 2 ![s₀ + t, y₁, w 0, w 1])) =
          Φ_tube (WithLp.toLp 2 ![s₁ + t, y₁, w 0, w 1])) := by
  intro boxOpen
  let K_box : Set Euc4 :=
    {z : Euc4 | z 0 ∈ Set.Icc (s₀ - r_t - δ_t) (s₁ + r_t + δ_t) ∧
      z 1 ∈ Set.Icc (-r_s) r_s ∧ ‖(euc4ToEuc2Prod z).2‖ ≤ r_out}
  have hB_open : IsOpen boxOpen :=
    (isOpen_Ioo.preimage (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 4)).continuous).inter
      ((isOpen_Ioo.preimage (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 4)).continuous).inter
        (isOpen_lt euc4SndCLM.continuous.norm continuous_const))
  have hBK : boxOpen ⊆ K_box := fun _ hz => ⟨Set.Ioo_subset_Icc_self hz.1, Set.Ioo_subset_Icc_self hz.2.1, hz.2.2.le⟩
  have hK_cpt : IsCompact K_box := by
    have hcl : IsClosed K_box :=
      (isClosed_Icc.preimage (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 4)).continuous).inter
        ((isClosed_Icc.preimage (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 4)).continuous).inter
          (isClosed_le euc4SndCLM.continuous.norm continuous_const))
    let R : ℝ := max (max |s₀ - r_t - δ_t| |s₁ + r_t + δ_t|) (max r_s (max r_out 1))
    refine (isCompact_closedBall (0 : Euc4) (2 * R + 1)).of_isClosed_subset hcl fun z hz => ?_
    rw [mem_closedBall_zero_iff]
    have hR0 : 0 ≤ R := le_trans (by norm_num) ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _)))
    have h0 : |z 0| ≤ R := by
      have ha : |s₀ - r_t - δ_t| ≤ R := (le_max_left _ _).trans (le_max_left _ _)
      have hb : |s₁ + r_t + δ_t| ≤ R := (le_max_right _ _).trans (le_max_left _ _)
      exact abs_le.mpr ⟨by linarith [hz.1.1, (abs_le.mp ha).1], by linarith [hz.1.2, (abs_le.mp hb).2]⟩
    have h1 : |z 1| ≤ R := (abs_le.mpr hz.2.1).trans ((le_max_left _ _).trans (le_max_right _ _))
    have h23 : ‖euc4SndCLM z‖ ≤ R := hz.2.2.trans (((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_right _ _))
    have hsq : ‖z‖ ^ 2 = (z 0) ^ 2 + (z 1) ^ 2 + ‖euc4SndCLM z‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_four, s1sg_snd_norm_sq]; simp [Real.norm_eq_abs, sq_abs]; ring
    have h0s : (z 0) ^ 2 ≤ R ^ 2 := by rw [← sq_abs]; nlinarith [abs_nonneg (z 0)]
    have h1s : (z 1) ^ 2 ≤ R ^ 2 := by rw [← sq_abs]; nlinarith [abs_nonneg (z 1)]
    have h23s : ‖euc4SndCLM z‖ ^ 2 ≤ R ^ 2 := by nlinarith [norm_nonneg (euc4SndCLM z)]
    nlinarith [norm_nonneg z]
  let m₀ : ℝ := (s₀ + s₁) / 2
  let a₀ : ℝ := (s₁ - s₀) / 2 + r_t
  let b₀ : ℝ := (s₁ - s₀) / 2 + r_t + δ_t
  have ha₀ : 0 < a₀ := by dsimp only [a₀]; linarith
  have hab₀ : a₀ < b₀ := by dsimp only [a₀, b₀]; linarith
  let c_vec : Euc4 := WithLp.toLp 2 ![m₀, 0, 0, 0]
  have hsub0 (z : Euc4) : (z - c_vec) 0 = z 0 - m₀ := by simp [c_vec]
  have hsub1 (z : Euc4) : (z - c_vec) 1 = z 1 := by simp [c_vec]
  have hsub2 (z : Euc4) : (z - c_vec) 2 = z 2 := by simp [c_vec]
  have hsub3 (z : Euc4) : (z - c_vec) 3 = z 3 := by simp [c_vec]
  let χ₀ : Euc4 → ℝ := fun z =>
    swBBPushPlateau1D (r_s / 3) r_s (z 1) *
      swBBPushPlateau1D (r_in ^ 2) (r_out ^ 2) ((z 2) ^ 2 + (z 3) ^ 2)
  have hχ_cd : ContDiff ℝ ∞ χ₀ :=
    ((swBBPushPlateau1D_contDiff _ _).comp (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 4)).contDiff).mul
      ((swBBPushPlateau1D_contDiff _ _).comp
        (((EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 4)).contDiff.pow 2).add
          ((EuclideanSpace.proj (𝕜 := ℝ) (3 : Fin 4)).contDiff.pow 2)))
  have hχ_ind (z : Euc4) (t : ℝ) : χ₀ (z + t • EuclideanSpace.single (0 : Fin 4) (1 : ℝ)) = χ₀ z := by
    simp [χ₀, EuclideanSpace.single]
  have hχ_bd (z : Euc4) : |χ₀ z| ≤ 1 := by
    have h1 := swBBPushPlateau1D_bounds (r_s / 3) r_s (z 1)
    have h2 := swBBPushPlateau1D_bounds (r_in ^ 2) (r_out ^ 2) ((z 2) ^ 2 + (z 3) ^ 2)
    rw [abs_of_nonneg (mul_nonneg h1.1 h2.1)]; nlinarith
  obtain ⟨Φ₀, hΦ₀_cd, hΦ₀_symm, hΦ₀_keep, hΦ₀_fix, hΦ₀_lin⟩ :=
    swBBPush_kStep_coordShift4D (0 : Fin 4) hχ_cd hχ_ind hχ_bd ha₀ hab₀ (s₁ - s₀)
  let T : Euc4 ≃ₜ Euc4 := (Homeomorph.subRight c_vec).trans (Φ₀.trans (Homeomorph.addRight c_vec))
  let ψ : SmoothEucDiffeo 4 :=
    ⟨T.toEquiv, (hΦ₀_cd.comp (contDiff_id.sub contDiff_const)).add contDiff_const,
      (hΦ₀_symm.comp (contDiff_id.sub contDiff_const)).add contDiff_const⟩
  have hψ_fix (z : Euc4) (hz : z ∉ boxOpen) : ψ.toEquiv z = z := by
    have hnot : z 0 ≤ s₀ - r_t - δ_t ∨ s₁ + r_t + δ_t ≤ z 0 ∨ r_s ≤ |z 1| ∨ r_out ≤ ‖euc4SndCLM z‖ := by
      by_contra h; push Not at h
      exact hz ⟨⟨h.1, h.2.1⟩, abs_lt.mp h.2.2.1, h.2.2.2⟩
    have hf : Φ₀ (z - c_vec) = z - c_vec := by
      apply (hΦ₀_fix (z - c_vec) _).1
      rcases hnot with h0a | h0b | h1 | h23
      · right; rw [hsub0, abs_of_nonpos (by dsimp only [m₀]; linarith)]; dsimp only [m₀, b₀]; linarith
      · right; rw [hsub0, abs_of_nonneg (by dsimp only [m₀]; linarith)]; dsimp only [m₀, b₀]; linarith
      · left; dsimp only [χ₀]; rw [hsub1, swBBPushPlateau1D_zero_of_ge (by positivity) (by linarith) h1, zero_mul]
      · left; dsimp only [χ₀]; rw [hsub2, hsub3]
        have hge : r_out ^ 2 ≤ |(z 2) ^ 2 + (z 3) ^ 2| := by
          rw [abs_of_nonneg (by positivity), ← s1sg_snd_norm_sq]; nlinarith [norm_nonneg (euc4SndCLM z)]
        rw [swBBPushPlateau1D_zero_of_ge (by positivity) (by nlinarith) hge, mul_zero]
    change Φ₀ (z - c_vec) + c_vec = z; rw [hf, sub_add_cancel]
  have hψ_keep (z : Euc4) : ψ.toEquiv z 1 = z 1 ∧ ψ.toEquiv z 2 = z 2 ∧ ψ.toEquiv z 3 = z 3 := by
    change (Φ₀ (z - c_vec) + c_vec) 1 = z 1 ∧ (Φ₀ (z - c_vec) + c_vec) 2 = z 2 ∧ (Φ₀ (z - c_vec) + c_vec) 3 = z 3
    exact ⟨by simp [hΦ₀_keep _ 1 (by decide)], by simp [hΦ₀_keep _ 2 (by decide)], by simp [hΦ₀_keep _ 3 (by decide)]⟩
  obtain ⟨Φ_slide, hΦs_on, hΦs_out, hΦs_map⟩ := exists_smoothDiffeo4D_of_compact_supported
    hU_open hB_open hK_cpt hBK hK_sub hΦ_cd hΦ_bij hΦ_inj ψ hψ_fix
  refine ⟨Φ_slide, hΦs_out, hΦs_map, fun z hzB => ?_, ?_⟩
  · have hψB : ψ.toEquiv z ∈ boxOpen := by
      by_contra hn; exact hn ((ψ.toEquiv.injective (hψ_fix (ψ.toEquiv z) hn)).symm ▸ hzB)
    exact ⟨ψ.toEquiv z, hψB, hΦs_on z (hBK hzB), (hψ_keep z).1, (hψ_keep z).2.1, (hψ_keep z).2.2⟩
  · intro t y₁ w ht hy₁ hw
    let z : Euc4 := WithLp.toLp 2 ![s₀ + t, y₁, w 0, w 1]
    have hzK : z ∈ K_box := ⟨⟨by change s₀ - r_t - δ_t ≤ s₀ + t; linarith [(abs_le.mp ht).1],
        by change s₀ + t ≤ s₁ + r_t + δ_t; linarith [(abs_le.mp ht).2]⟩,
      abs_le.mp (by change |y₁| ≤ r_s; linarith), by
        have hsq : ‖euc4SndCLM z‖ ^ 2 = ‖w‖ ^ 2 := by
          rw [s1sg_snd_norm_sq, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; simp [z, Real.norm_eq_abs, sq_abs]
        have hle : ‖euc4SndCLM z‖ ≤ ‖w‖ := by nlinarith [norm_nonneg (euc4SndCLM z), norm_nonneg w]
        exact hle.trans (hw.trans hrio.le)⟩
    have hχ1 : χ₀ (z - c_vec) = 1 := by
      dsimp only [χ₀]; rw [hsub1, hsub2, hsub3]
      have hwsq : |(z 2) ^ 2 + (z 3) ^ 2| ≤ r_in ^ 2 := by
        rw [abs_of_nonneg (by positivity)]
        have hsq : (z 2) ^ 2 + (z 3) ^ 2 = ‖w‖ ^ 2 := by
          rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; simp [z, Real.norm_eq_abs, sq_abs]
        rw [hsq]; nlinarith [norm_nonneg w]
      rw [swBBPushPlateau1D_one_of_le (by positivity) (by linarith) (by simpa [z] using hy₁),
        swBBPushPlateau1D_one_of_le (by positivity) (by nlinarith) hwsq, mul_one]
    have hl := hΦ₀_lin (z - c_vec)
      (by rw [hsub0, abs_le]; change -a₀ ≤ (s₀ + t) - m₀ ∧ (s₀ + t) - m₀ ≤ a₀; dsimp only [m₀, a₀]; constructor <;> linarith [(abs_le.mp ht).1, (abs_le.mp ht).2])
      (by rw [hsub0, hχ1, mul_one, abs_le]; change -a₀ ≤ (s₀ + t) - m₀ + (s₁ - s₀) ∧ (s₀ + t) - m₀ + (s₁ - s₀) ≤ a₀; dsimp only [m₀, a₀]; constructor <;> linarith [(abs_le.mp ht).1, (abs_le.mp ht).2])
    rw [hΦs_on z hzK]; congr 1
    change Φ₀ (z - c_vec) + c_vec = _
    rw [hl, hχ1, mul_one]; ext k; fin_cases k <;> (simp [z, c_vec, EuclideanSpace.single]; try ring)

/-- **`#689`/`#706` Monotone Dock Angles with A-Partner in `[-3/4, -11/16]` (`s1pr_monotone_dockAngles_A50`)**:
Rescales `Sub24Seal_10.sub24Seal10_simultaneous_monotone_dockAngles` so A-partner `t_p` lands in
`[-3/4, -11/16]` (clearing B-partner negative flank `θ ≥ π - 19/16 - 125/48 > -11/16` by `> 1/32`)
while keeping B-partner in `[-5/4, -3/4]`. -/
theorem s1pr_monotone_dockAngles_A50
    {M : Type} [MetricSpace M] [SecondCountableTopology M]
    [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {r : M → HalfLine} {K : Set M} {ι : Type} {η_fill : ControlRadius}
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius (stage4TwoRoundEta_v4 η_fill)) K ι}
    {Qv : P1APreparedStage3Output_v5 (stage4TwoRoundEta_v4 η_fill) P}
    {hLift : SwarmCliffordModelLiftEq_v5 Qv}
    {oc : Sub24OutwardCaps Qv hLift} {S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift}
    {sep : Extra05Round1SeparatedCapsV2 η_fill Qv hLift oc S1}
    (hFull : SwarmP1AStage3ExtraFull (stage4TwoRoundEta_v4 η_fill) P Qv hLift)
    (G : Extra05EGenericCapFamily (s2bParBdry (S1 := S1) (hG_eq := sep.hG_eq))
      (s2bInitCap sep) P.orient (s2bZopen Qv S1) (s2bZcore sep))
    (Sel : Extra05EPunctureSelection G)
    (r_src r_ch : S2BPuncIdx Sel → ℝ) (hr_src : ∀ p, 0 < r_src p) (hr_ch : ∀ p, 0 < r_ch p) :
    let y := fun p : S2BPuncIdx Sel => (Sel.partner p.1 p.2).1
    let v₀ := fun p : S2BPuncIdx Sel => (Sel.partner p.1 p.2).2
    let K_seg : Set Euc4 := {z : Euc4 | z 0 ∈ Set.Icc (0 : ℝ) 1 ∧ z 1 = 0 ∧ z 2 = 0 ∧ z 3 = 0}
    ∃ (d : SwarmV5.SwarmOblig2BParBranchIdx S1 sep.hG_eq → Euc 2)
      (t_max ε : S2BPuncIdx Sel → ℝ)
      (Ψ_aff : S2BPuncIdx Sel → SmoothEucDiffeo 4)
      (s_ring α_ring t_p lam : S2BPuncIdx Sel → ℝ),
      (∀ i, ‖d i‖ = 1) ∧ (∀ p, 0 < t_max p) ∧ (∀ p, 0 < ε p) ∧
      (∀ p (s : ℝ), (Ψ_aff p).toEquiv (WithLp.toLp 2 ![s, 0, 0, 0]) =
        euc2ProdToEuc4 ((v₀ p).1 + (s * t_max p) • d (y p), 0)) ∧
      let Φ_tube : S2BPuncIdx Sel → Euc4 → M := fun p => (G.C (y p)).disc.extMap ∘ (Ψ_aff p).toEquiv
      let U_tube : S2BPuncIdx Sel → Set Euc4 := fun p => Metric.thickening (ε p) K_seg
      (∀ p, Set.InjOn (Φ_tube p) (U_tube p)) ∧
      Pairwise (Disjoint on fun p => Φ_tube p '' U_tube p) ∧
      LocallyFinite (fun p => Φ_tube p '' U_tube p) ∧
      (∀ p, Disjoint (Φ_tube p '' U_tube p) (s2bZcore sep (y p))) ∧
      (∀ p i (q : ClosedD2), (G.C i).disc.core q ∈ Φ_tube p '' U_tube p →
        (i = p.1 ∧ q.1 ∈ Metric.ball p.2.1.1 (r_src p)) ∨
        (i = y p ∧ ∃ s ∈ Set.Icc (0 : ℝ) 1, dist q.1 ((v₀ p).1 + (s * t_max p) • d (y p)) < r_ch p)) ∧
      (∀ p, 0 < s_ring p ∧ s_ring p < 1 ∧
        ‖(v₀ p).1 + (s_ring p * t_max p) • d (y p)‖ = G.r_col (y p) ∧
        (∀ s ∈ Set.Ico (0 : ℝ) (s_ring p), ‖(v₀ p).1 + (s * t_max p) • d (y p)‖ < G.r_col (y p))) ∧
      (∀ p, 0 ≤ α_ring p ∧ α_ring p < 2 * Real.pi ∧
        G.r_col (y p) • rotAngle2D (α_ring p) torusBaseE0 = (v₀ p).1 + (s_ring p * t_max p) • d (y p)) ∧
      (∀ p, 0 < lam p ∧ lam p ≤ 1 / 4) ∧
      (∀ p, if (y p).2.1.isLeft then
          -(3 / 4 : ℝ) ≤ t_p p - lam p / 4 ∧ t_p p + lam p / 4 ≤ -(11 / 16)
        else -(5 / 4 : ℝ) ≤ t_p p - lam p / 4 ∧ t_p p + lam p / 4 ≤ -(3 / 4)) ∧
      (∀ p q : S2BPuncIdx Sel, p ≠ q → y p = y q →
        α_ring p ≠ α_ring q ∧ (α_ring p < α_ring q ↔ t_p p < t_p q) ∧
        lam p / 4 + lam q / 4 < |t_p p - t_p q| ∧ |t_p p - t_p q| < 2 * Real.pi) := by
  intro y v₀ K_seg
  obtain ⟨d, t_max, ε, _, Ψ_aff, s_ring, α_ring, t_p₀, lam₀,
    hd, ht0, hε0, _, haxis, hinj, hpw, hlf, hZc, hthird, hs_ring, hα_ring, hlam0, htp0, hsep0⟩ :=
    sub24Seal10_simultaneous_monotone_dockAngles hFull G Sel r_src r_ch hr_src hr_ch
  let t_p (p : S2BPuncIdx Sel) : ℝ := if (y p).2.1.isLeft then (t_p₀ p - 21 / 4) / 8 else t_p₀ p
  let lam (p : S2BPuncIdx Sel) : ℝ := if (y p).2.1.isLeft then lam₀ p / 8 else lam₀ p
  refine ⟨d, t_max, ε, Ψ_aff, s_ring, α_ring, t_p, lam, hd, ht0, hε0, haxis, hinj, hpw, hlf, hZc, hthird,
    hs_ring, hα_ring, ?_, ?_, ?_⟩
  · intro p; dsimp only [lam]; split_ifs
    · exact ⟨by linarith [(hlam0 p).1], by linarith [(hlam0 p).2]⟩
    · exact hlam0 p
  · intro p; have hp := htp0 p; change if (y p).2.1.isLeft then _ else _ at hp
    dsimp only [t_p, lam]; split_ifs with hL <;> simp only [hL, ↓reduceIte] at hp
    · exact ⟨by linarith, by linarith⟩
    · exact hp
  · intro p q hpq hy
    obtain ⟨hαne, hmono, hsep⟩ := hsep0 p q hpq hy
    have hL : (y p).2.1.isLeft = (y q).2.1.isLeft := by rw [hy]
    have hpi := Real.pi_gt_three
    have hbd (a : S2BPuncIdx Sel) : -(5 / 4 : ℝ) ≤ t_p a ∧ t_p a ≤ -(11 / 16 : ℝ) := by
      have ha := htp0 a; change if (y a).2.1.isLeft then _ else _ at ha
      dsimp only [t_p]
      cases hLa : (y a).2.1.isLeft
      · simp only [hLa, Bool.false_eq_true, ↓reduceIte] at ha ⊢
        exact ⟨by linarith [(hlam0 a).1], by linarith [(hlam0 a).1]⟩
      · simp only [hLa, ↓reduceIte] at ha ⊢
        exact ⟨by linarith [(hlam0 a).1], by linarith [(hlam0 a).1]⟩
    refine ⟨hαne, ?_, ?_, by rw [abs_lt]; constructor <;> linarith [(hbd p).1, (hbd p).2, (hbd q).1, (hbd q).2]⟩
    · dsimp only [t_p]; rw [hL]; split_ifs
      · exact hmono.trans ⟨fun h => by linarith, fun h => by linarith⟩
      · exact hmono
    · dsimp only [t_p, lam]; rw [hL]; split_ifs
      · rw [show (t_p₀ p - 21 / 4) / 8 - (t_p₀ q - 21 / 4) / 8 = (t_p₀ p - t_p₀ q) / 8 by ring,
          abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 8)]
        linarith
      · exact hsep

end PreRouteA

#print axioms Poincare4DModern.Core.s1pr_guidedTube_slide_keepW
#print axioms Poincare4DModern.Core.s1pr_monotone_dockAngles_A50

end Poincare4DModern.Core
