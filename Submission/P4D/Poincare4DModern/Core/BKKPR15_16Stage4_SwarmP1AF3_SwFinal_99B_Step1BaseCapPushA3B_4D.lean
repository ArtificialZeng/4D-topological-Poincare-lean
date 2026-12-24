/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_SwFinal_99B_Step1BaseCapPushA3A_4D

set_option maxSynthPendingDepth 3

noncomputable section


/-!
# Endgame Step 1 Slice A3B: Vertical Drop & Radial In-Ball Expansion (`SwFinal_99B_Step1BaseCapPushA3B_4D`)
(`BKKPR15_16Stage4_SwarmP1AF3_SwFinal_99B_Step1BaseCapPushA3B_4D`)

Compact (`≤ 16 KiB`), zero-`SwFinal_99B`-dependency Stage-1 B1 primitives:
1. `s1bp_a3_verticalDrop_diffeo`: fiber-preserving vertical drop `Φ_drop` supported in `K_drop ⊆ s1bpKShiftCore`,
   exporting `w 2 = 11/8 → 5/4 ≤ w' 2` and `w 2 ≤ 39/32 ∨ 45/32 ≤ w 2 → w' = w`.
2. `s1bp_a3_expand_regular_dock_radial`: radial expansion on `ball 0 R` exporting `c • z ∈ ball 0 R`
   and `a * r < ‖z‖ → r < ‖c • z‖`.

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

section Stage1DropAndRadialExpand

variable {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]

private lemma s1bp_a3b_cont_uproj (c₁ : ℝ) :
    Continuous (fun w : Euc4 => WithLp.toLp 2 ![w 1 - c₁, w 3] : Euc4 → Euc 2) :=
  (EuclideanSpace.equiv (Fin 2) ℝ).symm.continuous.comp (continuous_pi fun k => by
    fin_cases k
    · exact (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 4)).continuous.sub continuous_const
    · exact (EuclideanSpace.proj (𝕜 := ℝ) (3 : Fin 4)).continuous)

/-- **Theorem 1 (`s1bp_a3_verticalDrop_diffeo`)**:
Fiber-preserving vertical drop `Φ_drop` supported strictly inside `Φ_ch '' K_drop c₁ ⊆ Φ_ch '' s1bpKShiftCore c₁`,
exporting `w 2 = 11/8 → 5/4 ≤ w' 2` and `w 2 ≤ 39/32 ∨ 45/32 ≤ w 2 → w' = w`. -/
theorem s1bp_a3_verticalDrop_diffeo
    {Φ_ch : Euc4 → M} {c₁ : ℝ} (hc1 : |c₁| ≤ 57 / 200)
    (hΦ_cd : ContMDiffOn (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ Φ_ch swFinalGroupA4Usub)
    (hΦ_bij : ∀ z ∈ swFinalGroupA4Usub,
      Function.Bijective (fderiv ℝ (chartAt Euc4 (Φ_ch z) ∘ Φ_ch) z))
    (hΦ_inj : Set.InjOn Φ_ch swFinalGroupA4Usub) :
    let K_drop : Set Euc4 := {w : Euc4 | |w 0| ≤ 1 / 32 ∧
      ‖WithLp.toLp 2 ![w 1 - c₁, w 3]‖ ≤ 7 / 160 ∧ 39 / 32 ≤ w 2 ∧ w 2 ≤ 45 / 32}
    ∃ Φ_drop : SmoothDiffeo4D M,
      (∀ y : M, y ∉ Φ_ch '' K_drop → Φ_drop y = y) ∧
      (∀ w ∈ swFinalGroupA4Usub, ∃ w' ∈ swFinalGroupA4Usub,
        Φ_drop (Φ_ch w) = Φ_ch w' ∧ w' 0 = w 0 ∧ w' 1 = w 1 ∧ w' 3 = w 3 ∧
        (w 2 = 11 / 8 → 5 / 4 ≤ w' 2) ∧
        (w 2 ≤ 39 / 32 ∨ 179 / 128 ≤ w 2 → w' = w)) ∧
      (∀ w : Euc4, |w 0| ≤ 1 / 64 → ‖WithLp.toLp 2 ![w 1 - c₁, w 3]‖ ≤ 3 / 80 → |w 2 - 11 / 8| ≤ 1 / 64 →
        Φ_drop (Φ_ch w) = Φ_ch (WithLp.toLp 2 ![w 0, w 1, w 2 - 1 / 8, w 3])) := by
  intro K_drop
  have hU_open : IsOpen swFinalGroupA4Usub :=
    (isOpen_lt (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 4)).continuous.abs continuous_const).inter
      ((isOpen_lt (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 4)).continuous.abs continuous_const).inter
        (isOpen_lt euc4SndCLM.continuous.norm continuous_const))
  let B_drop : Set Euc4 := {w : Euc4 | |w 0| < 1 / 32 ∧
    ‖WithLp.toLp 2 ![w 1 - c₁, w 3]‖ < 7 / 160 ∧ 157 / 128 < w 2 ∧ w 2 < 179 / 128}
  have hB_open : IsOpen B_drop :=
    (isOpen_lt (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 4)).continuous.abs continuous_const).inter
      ((isOpen_lt (s1bp_a3b_cont_uproj c₁).norm continuous_const).inter
        ((isOpen_lt continuous_const (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 4)).continuous).inter
          (isOpen_lt (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 4)).continuous continuous_const)))
  have hBK : B_drop ⊆ K_drop := fun _ h => ⟨h.1.le, h.2.1.le, by linarith [h.2.2.1], by linarith [h.2.2.2]⟩
  have hK_cpt : IsCompact K_drop := by
    have hcl : IsClosed K_drop :=
      (isClosed_le (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 4)).continuous.abs continuous_const).inter
        ((isClosed_le (s1bp_a3b_cont_uproj c₁).norm continuous_const).inter
          ((isClosed_le continuous_const (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 4)).continuous).inter
            (isClosed_le (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 4)).continuous continuous_const)))
    exact (s1bp_isCompact_KShiftCore c₁).of_isClosed_subset hcl (s1bp_Kdrop_sub_KShiftCore c₁)
  have hKU : K_drop ⊆ swFinalGroupA4Usub :=
    (s1bp_Kdrop_sub_KShiftCore c₁).trans ((s1bp_KShiftCore_sub_KShiftTall c₁).trans (s1bp_KShiftTall_sub_Usub hc1))
  let c_vec : Euc4 := WithLp.toLp 2 ![0, c₁, 21 / 16, 0]
  let χ₀ : Euc4 → ℝ := fun z =>
    swBBPushPlateau1D (1 / 64) (1 / 32) (z 0) *
      swBBPushPlateau1D ((3 / 80 : ℝ) ^ 2) ((7 / 160 : ℝ) ^ 2) ((z 1) ^ 2 + (z 3) ^ 2)
  have hχ_cd : ContDiff ℝ ∞ χ₀ :=
    ((swBBPushPlateau1D_contDiff _ _).comp (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 4)).contDiff).mul
      ((swBBPushPlateau1D_contDiff _ _).comp
        (((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 4)).contDiff.pow 2).add
          ((EuclideanSpace.proj (𝕜 := ℝ) (3 : Fin 4)).contDiff.pow 2)))
  have hχ_indep (z : Euc4) (t : ℝ) : χ₀ (z + t • EuclideanSpace.single (2 : Fin 4) (1 : ℝ)) = χ₀ z := by
    simp [χ₀, EuclideanSpace.single]
  have hχ_bounds (z : Euc4) : 0 ≤ χ₀ z ∧ χ₀ z ≤ 1 := by
    have h0 := swBBPushPlateau1D_bounds (1 / 64) (1 / 32) (z 0)
    have h1 := swBBPushPlateau1D_bounds ((3 / 80 : ℝ) ^ 2) ((7 / 160 : ℝ) ^ 2) ((z 1) ^ 2 + (z 3) ^ 2)
    exact ⟨mul_nonneg h0.1 h1.1, by dsimp [χ₀]; nlinarith⟩
  have hχ_bd (z : Euc4) : |χ₀ z| ≤ 1 := by rw [abs_of_nonneg (hχ_bounds z).1]; exact (hχ_bounds z).2
  obtain ⟨Φ₀, hΦ₀_cd, hΦ₀_symm, hΦ₀_keep, hΦ₀_fix, hΦ₀_lin⟩ :=
    swBBPush_kStep_coordShift4D (2 : Fin 4) hχ_cd hχ_indep hχ_bd
      (a := 5 / 64) (b := 11 / 128) (by norm_num) (by norm_num) (-(1 / 8 : ℝ))
  let T : Euc4 ≃ₜ Euc4 := (Homeomorph.subRight c_vec).trans (Φ₀.trans (Homeomorph.addRight c_vec))
  let ψ : SmoothEucDiffeo 4 :=
    ⟨T.toEquiv, (hΦ₀_cd.comp (contDiff_id.sub contDiff_const)).add contDiff_const,
      (hΦ₀_symm.comp (contDiff_id.sub contDiff_const)).add contDiff_const⟩
  have hψ_keep (w : Euc4) (k : Fin 4) (hk : k ≠ 2) : ψ.toEquiv w k = w k := by
    change (Φ₀ (w - c_vec) + c_vec) k = w k; simp [hΦ₀_keep _ k hk]
  have hψ_fix (w : Euc4) (hw : w ∉ B_drop) : ψ.toEquiv w = w := by
    have hnot : 1 / 32 ≤ |w 0| ∨ 7 / 160 ≤ ‖WithLp.toLp 2 ![w 1 - c₁, w 3]‖ ∨ w 2 ≤ 157 / 128 ∨ 179 / 128 ≤ w 2 := by
      by_contra h; push Not at h; exact hw ⟨h.1, h.2.1, h.2.2.1, h.2.2.2⟩
    have hfix0 : Φ₀ (w - c_vec) = w - c_vec := by
      apply (hΦ₀_fix (w - c_vec) _).1
      rcases hnot with h0 | h13 | h2a | h2b
      · left; dsimp only [χ₀]
        rw [swBBPushPlateau1D_zero_of_ge (by norm_num) (by norm_num) (by simpa [c_vec] using h0), zero_mul]
      · left; dsimp only [χ₀]
        have hsq : ((w - c_vec) 1) ^ 2 + ((w - c_vec) 3) ^ 2 = ‖WithLp.toLp 2 ![w 1 - c₁, w 3]‖ ^ 2 := by
          rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; simp [c_vec, Real.norm_eq_abs, sq_abs]
        have hge : (7 / 160 : ℝ) ^ 2 ≤ |((w - c_vec) 1) ^ 2 + ((w - c_vec) 3) ^ 2| := by
          rw [hsq, abs_of_nonneg (sq_nonneg _)]; nlinarith [norm_nonneg (WithLp.toLp 2 ![w 1 - c₁, w 3])]
        rw [swBBPushPlateau1D_zero_of_ge (by positivity) (by norm_num) hge, mul_zero]
      · right; change 11 / 128 ≤ |w 2 - 21 / 16|; rw [abs_of_nonpos (by linarith)]; linarith
      · right; change 11 / 128 ≤ |w 2 - 21 / 16|; rw [abs_of_nonneg (by linarith)]; linarith
    change Φ₀ (w - c_vec) + c_vec = w; rw [hfix0, sub_add_cancel]
  obtain ⟨Φ_drop, hΦd_on, hΦd_out, _⟩ := exists_smoothDiffeo4D_of_compact_supported
    hU_open hB_open hK_cpt hBK hKU hΦ_cd hΦ_bij hΦ_inj ψ hψ_fix
  refine ⟨Φ_drop, fun y hy => hΦd_out y fun h => hy (Set.image_mono hBK h), ?_, ?_⟩
  · intro w hwU
    have hΦd_eq : Φ_drop (Φ_ch w) = Φ_ch (ψ.toEquiv w) ∧ ψ.toEquiv w ∈ swFinalGroupA4Usub := by
      by_cases hwB : w ∈ B_drop
      · have hψB : ψ.toEquiv w ∈ B_drop := by
          by_contra hnot; exact hnot ((ψ.toEquiv.injective (hψ_fix _ hnot)).symm ▸ hwB)
        exact ⟨hΦd_on w (hBK hwB), hKU (hBK hψB)⟩
      · rw [hψ_fix w hwB]
        exact ⟨hΦd_out _ (by rintro ⟨z, hzB, hEq⟩; exact hwB (hΦ_inj (hKU (hBK hzB)) hwU hEq ▸ hzB)), hwU⟩
    refine ⟨ψ.toEquiv w, hΦd_eq.2, hΦd_eq.1,
      hψ_keep w 0 (by decide), hψ_keep w 1 (by decide), hψ_keep w 3 (by decide), ?_, ?_⟩
    · intro hw2
      obtain ⟨hχ0, hχ1⟩ := hχ_bounds (w - c_vec)
      have h2s : (w - c_vec) 2 = 1 / 16 := by simp [c_vec, hw2]; norm_num
      have hlin := hΦ₀_lin (w - c_vec) (by rw [h2s]; norm_num) (by
        rw [h2s]; exact abs_le.mpr ⟨by linarith, by linarith⟩)
      change (Φ₀ (w - c_vec) + c_vec) 2 ≥ 5 / 4
      rw [hlin]; simp [c_vec, EuclideanSpace.single, hw2]; linarith
    · intro h2out
      exact hψ_fix w (fun hwB => by rcases h2out with h | h <;> linarith [hwB.2.2.1, hwB.2.2.2])
  · intro w hw0 hw13 hw2
    have h2b := abs_le.mp hw2
    have hwK : w ∈ K_drop := ⟨hw0.trans (by norm_num), hw13.trans (by norm_num), by linarith, by linarith⟩
    rw [hΦd_on w hwK]; congr 1
    have hsq : ((w - c_vec) 1) ^ 2 + ((w - c_vec) 3) ^ 2 = ‖WithLp.toLp 2 ![w 1 - c₁, w 3]‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; simp [c_vec, Real.norm_eq_abs, sq_abs]
    have hχ1 : χ₀ (w - c_vec) = 1 := by
      dsimp only [χ₀]
      have h0 : swBBPushPlateau1D (1 / 64) (1 / 32) ((w - c_vec) 0) = 1 :=
        swBBPushPlateau1D_one_of_le (by norm_num) (by norm_num) (by simpa [c_vec] using hw0)
      have h1 : swBBPushPlateau1D ((3 / 80 : ℝ) ^ 2) ((7 / 160 : ℝ) ^ 2) (((w - c_vec) 1) ^ 2 + ((w - c_vec) 3) ^ 2) = 1 :=
        swBBPushPlateau1D_one_of_le (by positivity) (by norm_num) (by
          rw [hsq, abs_of_nonneg (sq_nonneg _)]; nlinarith [norm_nonneg (WithLp.toLp 2 ![w 1 - c₁, w 3])])
      rw [h0, h1, mul_one]
    have hlin := hΦ₀_lin (w - c_vec)
      (by change |w 2 - 21 / 16| ≤ 5 / 64; exact abs_le.mpr ⟨by linarith, by linarith⟩)
      (by rw [hχ1, mul_one]; change |w 2 - 21 / 16 + -(1 / 8)| ≤ 5 / 64; exact abs_le.mpr ⟨by linarith, by linarith⟩)
    rw [hχ1, mul_one] at hlin
    change Φ₀ (w - c_vec) + c_vec = _
    rw [hlin]; ext k; fin_cases k <;> (simp [c_vec, EuclideanSpace.single]; try ring)

/-- **Theorem 2 (`s1bp_a3_expand_regular_dock_radial`)**:
Radial expansion on `ball 0 R` exporting `c • z ∈ ball 0 R` and `a * r < ‖z‖ → r < ‖c • z‖`. -/
theorem s1bp_a3_expand_regular_dock_radial
    {U : Set Euc4} {F : Euc4 → M} (hU : IsOpen U)
    (hcd : ContMDiffOn (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ F U)
    (hbij : ∀ z ∈ U, Function.Bijective (fderiv ℝ (chartAt Euc4 (F z) ∘ F) z))
    (hinj : Set.InjOn F U)
    {r R ε : ℝ} (hr : 0 < r) (hrR : r < R) (hε : 0 < ε)
    (hRoom : Metric.closedBall (0 : Euc4) R ⊆ U) :
    ∃ (a : ℝ) (Φ : SmoothDiffeo4D M),
      0 < a ∧ a ≤ 1 ∧ a * r < ε ∧
      (∀ z ∈ Metric.closedBall (0 : Euc4) r, Φ (F (a • z)) = F z) ∧
      (∀ x ∉ F '' Metric.ball (0 : Euc4) R, Φ x = x) ∧
      (∀ z ∈ Metric.ball (0 : Euc4) R, ∃ c : ℝ, 0 < c ∧ c • z ∈ Metric.ball (0 : Euc4) R ∧
        Φ (F z) = F (c • z) ∧ (a * r < ‖z‖ → r < ‖c • z‖)) := by
  classical
  let β : ContDiffBump (0 : Euc4) := ⟨r, R, hr, hrR⟩
  let w : Euc4 → Euc4 := fun z => -(β z) • z
  have hcdw : ContDiff ℝ ∞ w := β.contDiff.neg.smul contDiff_id
  obtain ⟨B, hB⟩ := (isCompact_closedBall (0 : Euc4) R).exists_bound_of_continuousOn
    (hcdw.continuous_fderiv (by simp)).continuousOn
  let C : ℝ := max 1 B
  have hC : 0 < C := zero_lt_one.trans_le (le_max_left _ _)
  have hbound (z : Euc4) : ‖fderiv ℝ w z‖ ≤ C := by
    by_cases hz : ‖z‖ ≤ R
    · exact (hB z (mem_closedBall_zero_iff.mpr hz)).trans (le_max_right _ _)
    · have he : w =ᶠ[𝓝 z] (fun _ => (0 : Euc4)) := by
        filter_upwards [(isOpen_lt continuous_const continuous_norm).mem_nhds (lt_of_not_ge hz)] with x hx
        have hb : β x = 0 := β.zero_of_le_dist (by simpa [dist_zero_right] using hx.le)
        simp [w, hb]
      rw [he.fderiv_eq, fderiv_fun_const]; simpa using hC.le
  let t : ℝ := 1 / (4 * C)
  have ht : 0 < t := by positivity
  have ht1 : t < 1 := (div_lt_iff₀ (by positivity)).mpr (by linarith [le_max_left (1 : ℝ) B])
  let s := 1 - t
  have hs : 0 < s := sub_pos.mpr ht1
  have hs1 : s < 1 := by dsimp [s]; linarith
  have hd : ∀ z, ‖fderiv ℝ (fun x => t • w x) z‖ ≤ 1 / 2 := fun z => by
    rw [fderiv_fun_const_smul (hcdw.differentiable (by simp) z), norm_smul, Real.norm_of_nonneg ht.le]
    calc t * ‖fderiv ℝ w z‖ ≤ t * C := mul_le_mul_of_nonneg_left (hbound z) ht.le
      _ = 1 / 4 := by dsimp [t]; field_simp
      _ ≤ 1 / 2 := by norm_num
  let φ := banachContractionDiffeoEuc (fun x => t • w x) (hcdw.const_smul t) hd
  have hφ (z : Euc4) : φ.toEquiv z = (1 - t * β z) • z := by
    change z + t • (-(β z) • z) = _
    rw [smul_smul]; calc z + (t * -(β z)) • z = (1 : ℝ) • z + (t * -(β z)) • z := by rw [one_smul]
      _ = (1 - t * β z) • z := by rw [← add_smul]; congr 1; ring
  have hfix1 (z : Euc4) (hz : R ≤ ‖z‖) : φ.toEquiv z = z := by
    rw [hφ, β.zero_of_le_dist (by simpa [dist_zero_right] using hz), mul_zero, sub_zero, one_smul]
  have hlin1 (z : Euc4) (hz : ‖z‖ ≤ r) : φ.toEquiv z = s • z := by
    rw [hφ, β.one_of_mem_closedBall (mem_closedBall_zero_iff.mpr hz), mul_one]
  have hnorm1 (z : Euc4) : ‖φ.toEquiv z‖ ≤ ‖z‖ := by
    rw [hφ, norm_smul, Real.norm_eq_abs, abs_of_nonneg (by nlinarith [β.nonneg (x := z), β.le_one (x := z)])]
    exact mul_le_of_le_one_left (norm_nonneg _) (by nlinarith [β.nonneg (x := z)])
  have hrad1 (z : Euc4) : ∃ c : ℝ, 0 < c ∧ φ.toEquiv z = c • z :=
    ⟨1 - t * β z, by nlinarith [β.nonneg (x := z), β.le_one (x := z)], hφ z⟩
  have hΨ (n : ℕ) : ∃ Ψ : SmoothEucDiffeo 4,
      (∀ z : Euc4, R ≤ ‖z‖ → Ψ.toEquiv z = z) ∧
      (∀ z : Euc4, ‖z‖ ≤ r → Ψ.toEquiv z = s ^ n • z) ∧
      (∀ z : Euc4, ‖Ψ.toEquiv z‖ ≤ ‖z‖) ∧
      (∀ z : Euc4, ∃ c : ℝ, 0 < c ∧ Ψ.toEquiv z = c • z) := by
    induction n with
    | zero => exact ⟨SmoothEucDiffeo.refl 4, fun _ _ => rfl,
        fun z _ => by simp [SmoothEucDiffeo.refl], fun _ => le_rfl,
        fun z => ⟨1, zero_lt_one, by simp [SmoothEucDiffeo.refl]⟩⟩
    | succ n ih =>
      obtain ⟨Ψ, hout, hin, hN, hR_rad⟩ := ih
      refine ⟨Ψ.trans φ, fun z hz => by change φ.toEquiv (Ψ.toEquiv z) = z; rw [hout z hz, hfix1 z hz],
        fun z hz => by
          change φ.toEquiv (Ψ.toEquiv z) = _; rw [hlin1 _ ((hN z).trans hz), hin z hz, smul_smul, pow_succ, mul_comm],
        fun z => (hnorm1 (Ψ.toEquiv z)).trans (hN z),
        fun z => by
          obtain ⟨c₁, hc₁, h1⟩ := hR_rad z; obtain ⟨c₂, hc₂, h2⟩ := hrad1 (Ψ.toEquiv z)
          exact ⟨c₂ * c₁, mul_pos hc₂ hc₁, by change φ.toEquiv (Ψ.toEquiv z) = _; rw [h2, h1, smul_smul]⟩⟩
  obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one (div_pos hε hr) hs1
  let a := s ^ n
  have ha : 0 < a := pow_pos hs _
  have ha1 : a ≤ 1 := pow_le_one₀ hs.le hs1.le
  obtain ⟨ψ, hfix, hin, _, hrad⟩ := hΨ n
  have hfix' : ∀ z ∉ Metric.ball (0 : Euc4) R, ψ.symm.toEquiv z = z := fun z hz =>
    ψ.toEquiv.symm_apply_eq.mpr (hfix z (le_of_not_gt fun h => hz (mem_ball_zero_iff.mpr h))).symm
  obtain ⟨Φ, hΦ, hout, _⟩ := exists_smoothDiffeo4D_of_compact_supported
    hU isOpen_ball (isCompact_closedBall _ _) ball_subset_closedBall hRoom hcd hbij hinj ψ.symm hfix'
  refine ⟨a, Φ, ha, ha1, (lt_div_iff₀ hr).mp hn, ?_, hout, ?_⟩
  · intro z hz
    have hnorm' : ‖a • z‖ ≤ a * r := by
      rw [norm_smul, Real.norm_of_nonneg ha.le]; exact mul_le_mul_of_nonneg_left (mem_closedBall_zero_iff.mp hz) ha.le
    have hmem : a • z ∈ Metric.closedBall (0 : Euc4) R := mem_closedBall_zero_iff.mpr
      (hnorm'.trans ((mul_le_of_le_one_left hr.le ha1).trans hrR.le))
    rw [hΦ (a • z) hmem]; change F (ψ.toEquiv.symm (a • z)) = F z
    have hsym : ψ.toEquiv.symm (a • z) = z := ψ.toEquiv.symm_apply_eq.mpr (hin z (mem_closedBall_zero_iff.mp hz)).symm
    rw [hsym]
  · intro z hz
    obtain ⟨c, hc, hce⟩ := hrad (ψ.toEquiv.symm z)
    have hinv_eq : ψ.toEquiv.symm z = c⁻¹ • z :=
      (eq_inv_smul_iff₀ hc.ne').mpr (by rw [← hce]; exact ψ.toEquiv.apply_symm_apply z)
    have hmemB : ψ.toEquiv.symm z ∈ Metric.ball (0 : Euc4) R := by
      by_contra hnot
      have hge : R ≤ ‖ψ.toEquiv.symm z‖ := le_of_not_gt fun h => hnot (mem_ball_zero_iff.mpr h)
      have hEq : z = ψ.toEquiv.symm z := (ψ.toEquiv.apply_symm_apply z).symm.trans (hfix _ hge)
      exact hnot (hEq ▸ hz)
    refine ⟨c⁻¹, inv_pos.mpr hc, hinv_eq ▸ hmemB,
      by rw [hΦ z (Metric.ball_subset_closedBall hz)]; change F (ψ.toEquiv.symm z) = _; rw [hinv_eq], fun hgt => ?_⟩
    by_contra hle; push Not at hle
    have hEq := hin (ψ.toEquiv.symm z) (by rwa [hinv_eq])
    rw [ψ.toEquiv.apply_symm_apply] at hEq
    have hnb : ‖z‖ ≤ a * r := by
      rw [hEq, norm_smul, Real.norm_of_nonneg ha.le]; exact mul_le_mul_of_nonneg_left (by rwa [hinv_eq]) ha.le
    linarith

end Stage1DropAndRadialExpand

#print axioms s1bp_a3_verticalDrop_diffeo
#print axioms s1bp_a3_expand_regular_dock_radial

end Poincare4DModern.Core
