/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_SwFinal_99B_Step1BaseCapPushB2_4D

set_option maxSynthPendingDepth 3

noncomputable section


/-!
# Endgame Step 1 Slice A2A: `A_kept` Pencil Separation, Vertical Drop & `D_1` Clearance (`SwFinal_99B_Step1BaseCapPushA2A_4D`)
(`BKKPR15_16Stage4_SwarmP1AF3_SwFinal_99B_Step1BaseCapPushA2A_4D`)

Compact (`≤ 20 KiB`), zero-`SwFinal_99B`-dependency helper slice for `Step1BaseCapPushA2_4D`:
1. **`swFinal99B_step1_pencil_disj_keptPush`**: compactness separation of `K_kept` (`Φ_push`
   image of `A_kept`) from `{![0, c₁, t, 0] | t ∈ [1, 43/32]}` yielding `δ_pen > 0`.
2. **`swFinal99B_step1_verticalDrop_diffeo`**: fiber-preserving vertical shift `Φ_drop` dropping
   `z₂₀ = 11/8` (`> 43/32`, strictly above `B_push`) down to `5/4` on `‖(w 1 - c₁, w 3)‖ ≤ 3/80`,
   supported strictly inside `{|w 0| ≤ 1/32 ∧ ‖(w 1 - c₁, w 3)‖ ≤ 7/160 ∧ 39/32 ≤ w 2 ≤ 45/32}`.
3. **`swFinal99B_step1_stage1_D1_clear_set`**: 5-line universal obstacle clearance for `D_1`
   (instantiates directly to `Z := v6StepDKbB Qv` for `#642`).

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

section PencilDropAndClear

variable {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]

omit [SecondCountableTopology M] in
/-- **Theorem 1 (`swFinal99B_step1_pencil_disj_keptPush`)**:
Pure compactness separation of `K_kept` from `{![0, c₁, t, 0] | t ∈ [1, 43/32]}` with zero edits to `GroupA0B4`. -/
theorem swFinal99B_step1_pencil_disj_keptPush
    {Φ_ch : Euc4 → M} {Φ_push : SmoothDiffeo4D M} {c₁ : ℝ} (hc1 : |c₁| ≤ 3 / 8)
    (hΦ_cd : ContMDiffOn (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ Φ_ch swFinalGroupA4Usub)
    (hΦ_inj : Set.InjOn Φ_ch swFinalGroupA4Usub)
    (hPush_kept : ∀ (u_k : Euc 2), ‖u_k‖ ≤ 1 / 64 →
      (17 / 16 : ℝ) * (1 / 4096) ≤ ‖u_k - swFinalGroupA3_flankOffset true‖ →
      (17 / 16 : ℝ) * (1 / 4096) ≤ ‖u_k - swFinalGroupA3_flankOffset false‖ →
      ∃ w ∈ swFinalGroupA4Usub,
        Φ_push (Φ_ch (WithLp.toLp 2 ![0, c₁ + u_k 0, 5 / 4, u_k 1])) = Φ_ch w ∧
        ¬(w 1 = c₁ ∧ w 3 = 0 ∧ 1 ≤ w 2)) :
    ∃ δ_pen : ℝ, 0 < δ_pen ∧ δ_pen ≤ 1 / 2048 ∧
      ∀ (u_k : Euc 2), ‖u_k‖ ≤ 1 / 64 →
        (17 / 16 : ℝ) * (1 / 4096) ≤ ‖u_k - swFinalGroupA3_flankOffset true‖ →
        (17 / 16 : ℝ) * (1 / 4096) ≤ ‖u_k - swFinalGroupA3_flankOffset false‖ →
        ∀ w ∈ swFinalGroupA4Usub, |w 0| ≤ δ_pen → |w 1 - c₁| ≤ δ_pen →
          1 ≤ w 2 → w 2 ≤ 43 / 32 → |w 3| ≤ δ_pen →
          Φ_push (Φ_ch (WithLp.toLp 2 ![0, c₁ + u_k 0, 5 / 4, u_k 1])) ≠ Φ_ch w := by
  have hU_open : IsOpen swFinalGroupA4Usub :=
    (isOpen_lt (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 4)).continuous.abs continuous_const).inter
      ((isOpen_lt (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 4)).continuous.abs continuous_const).inter
        (isOpen_lt euc4SndCLM.continuous.norm continuous_const))
  let A_kept : Set (Euc 2) :=
    {u : Euc 2 | ‖u‖ ≤ 1 / 64 ∧ (17 / 16 : ℝ) * (1 / 4096) ≤ ‖u - swFinalGroupA3_flankOffset true‖ ∧
      (17 / 16 : ℝ) * (1 / 4096) ≤ ‖u - swFinalGroupA3_flankOffset false‖}
  have hA_cpt : IsCompact A_kept := by
    have hcl : IsClosed A_kept :=
      (isClosed_le continuous_norm continuous_const).inter
        ((isClosed_le continuous_const (continuous_id.sub continuous_const).norm).inter
          (isClosed_le continuous_const (continuous_id.sub continuous_const).norm))
    exact (isCompact_closedBall (0 : Euc 2) (1 / 64)).of_isClosed_subset hcl fun _ h => mem_closedBall_zero_iff.mpr h.1
  let g_u : Euc 2 → Euc4 := fun u => WithLp.toLp 2 ![0, c₁ + u 0, 5 / 4, u 1]
  have hgu_cont : Continuous g_u :=
    (EuclideanSpace.equiv (Fin 4) ℝ).symm.continuous.comp (continuous_pi fun k => by
      fin_cases k
      · exact continuous_const
      · exact continuous_const.add (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous
      · exact continuous_const
      · exact (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).continuous)
  have hgu_maps : MapsTo g_u A_kept swFinalGroupA4Usub := fun u hu => by
    have hu0 : |u 0| ≤ 1 / 64 := (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le u 0).trans hu.1
    have hu1 : |u 1| ≤ 1 / 64 := (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le u 1).trans hu.1
    refine ⟨by simp [g_u], by simp [g_u]; exact (abs_add_le c₁ (u 0)).trans_lt (by linarith), ?_⟩
    have hsq := s1bp_snd_norm_sq (g_u u); change ‖euc4SndCLM (g_u u)‖ ^ 2 = (5 / 4 : ℝ) ^ 2 + (u 1) ^ 2 at hsq
    have h1s : (u 1) ^ 2 ≤ (1 / 64 : ℝ) ^ 2 := by rw [← sq_abs]; nlinarith [abs_nonneg (u 1)]
    nlinarith [norm_nonneg (euc4SndCLM (g_u u))]
  let K_kept : Set M := (Φ_push ∘ Φ_ch ∘ g_u) '' A_kept
  have hK_cl : IsClosed K_kept :=
    (hA_cpt.image_of_continuousOn
      ((Φ_push.toHomeomorph.continuous.comp_continuousOn (hΦ_cd.continuousOn.comp hgu_cont.continuousOn hgu_maps)))).isClosed
  let U_clean : Set Euc4 := swFinalGroupA4Usub ∩ Φ_ch ⁻¹' K_keptᶜ
  have hUclean_open : IsOpen U_clean :=
    ContinuousOn.isOpen_inter_preimage hΦ_cd.continuousOn hU_open hK_cl.isOpen_compl
  let seg : ℝ → Euc4 := fun t => WithLp.toLp 2 ![0, c₁, t, 0]
  have hseg_cont : Continuous seg :=
    (EuclideanSpace.equiv (Fin 4) ℝ).symm.continuous.comp (continuous_pi fun k => by
      fin_cases k <;> first | exact continuous_const | exact continuous_id)
  let K_seg : Set Euc4 := seg '' Icc (1 : ℝ) (43 / 32)
  have hKseg_cpt : IsCompact K_seg := isCompact_Icc.image hseg_cont
  have hKseg_sub : K_seg ⊆ U_clean := by
    rintro _ ⟨t, ht, rfl⟩
    have hmemU : seg t ∈ swFinalGroupA4Usub := by
      refine ⟨by simp [seg], by simp [seg]; linarith, ?_⟩
      have hsq := s1bp_snd_norm_sq (seg t); change ‖euc4SndCLM (seg t)‖ ^ 2 = t ^ 2 + 0 ^ 2 at hsq
      nlinarith [norm_nonneg (euc4SndCLM (seg t)), ht.1, ht.2]
    refine ⟨hmemU, fun hmemK => ?_⟩
    rcases hmemK with ⟨u_k, huk, hEq⟩
    obtain ⟨w, hwU, hwEq, hwSig⟩ := hPush_kept u_k huk.1 huk.2.1 huk.2.2
    have hws := hΦ_inj hwU hmemU (hwEq.symm.trans hEq)
    exact hwSig ⟨by rw [hws]; rfl, by rw [hws]; rfl, by rw [hws]; exact ht.1⟩
  obtain ⟨ε, hε0, hthick⟩ := hKseg_cpt.exists_thickening_subset_open hUclean_open hKseg_sub
  refine ⟨min (1 / 2048) (ε / 4), lt_min (by norm_num) (by positivity), min_le_left _ _, ?_⟩
  intro u_k hu64 huP huM w _ hw0 hw1 hw2_lo hw2_hi hw3 hEq
  set δ := min (1 / 2048) (ε / 4)
  have hδ_le : δ ≤ ε / 4 := min_le_right _ _
  have hdist : dist w (seg (w 2)) < ε := by
    rw [dist_eq_norm]
    have hsq : ‖w - seg (w 2)‖ ^ 2 = (w 0) ^ 2 + (w 1 - c₁) ^ 2 + (w 3) ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_four]
      simp [seg, Real.norm_eq_abs, sq_abs]
    have h0 : (w 0) ^ 2 ≤ δ ^ 2 := by rw [← sq_abs]; nlinarith [abs_nonneg (w 0)]
    have h1 : (w 1 - c₁) ^ 2 ≤ δ ^ 2 := by rw [← sq_abs]; nlinarith [abs_nonneg (w 1 - c₁)]
    have h3 : (w 3) ^ 2 ≤ δ ^ 2 := by rw [← sq_abs]; nlinarith [abs_nonneg (w 3)]
    nlinarith [norm_nonneg (w - seg (w 2)), lt_min (by norm_num : (0 : ℝ) < 1 / 2048) (by positivity : (0 : ℝ) < ε / 4)]
  have hw_clean : w ∈ U_clean := hthick (Metric.mem_thickening_iff.mpr ⟨seg (w 2), ⟨w 2, ⟨hw2_lo, hw2_hi⟩, rfl⟩, hdist⟩)
  exact hw_clean.2 ⟨u_k, ⟨hu64, huP, huM⟩, hEq⟩

omit [SecondCountableTopology M] in
/-- **Theorem 2 (`swFinal99B_step1_verticalDrop_diffeo`)**:
Fiber-preserving vertical shift `Φ_drop` dropping `z₂₀ = 11/8` (`> 43/32`) down by `-1/8` to `5/4`
on `|w 0| ≤ 1/64 ∧ ‖(w 1 - c₁, w 3)‖ ≤ 3/80 ∧ |w 2 - 11/8| ≤ 1/256`, supported strictly inside
`Φ_ch '' {|w 0| ≤ 1/32 ∧ ‖(w 1 - c₁, w 3)‖ ≤ 7/160 ∧ 39/32 ≤ w 2 ≤ 45/32} ⊆ Φ_ch '' Usub`. -/
theorem swFinal99B_step1_verticalDrop_diffeo
    {Φ_ch : Euc4 → M} {c₁ : ℝ} (hc1 : |c₁| ≤ 57 / 200)
    (hΦ_cd : ContMDiffOn (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ Φ_ch swFinalGroupA4Usub)
    (hΦ_bij : ∀ z ∈ swFinalGroupA4Usub,
      Function.Bijective (fderiv ℝ (chartAt Euc4 (Φ_ch z) ∘ Φ_ch) z))
    (hΦ_inj : Set.InjOn Φ_ch swFinalGroupA4Usub) :
    let K_drop : Set Euc4 := {w : Euc4 | |w 0| ≤ 1 / 32 ∧
      ‖WithLp.toLp 2 ![w 1 - c₁, w 3]‖ ≤ 7 / 160 ∧ 39 / 32 ≤ w 2 ∧ w 2 ≤ 45 / 32}
    ∃ Φ_drop : SmoothDiffeo4D M,
      IsCompact K_drop ∧ K_drop ⊆ swFinalGroupA4Usub ∧
      (∀ y : M, y ∉ Φ_ch '' K_drop → Φ_drop y = y) ∧
      MapsTo Φ_drop (Φ_ch '' K_drop) (Φ_ch '' K_drop) ∧
      (∀ w ∈ swFinalGroupA4Usub, ∃ w' ∈ swFinalGroupA4Usub,
        Φ_drop (Φ_ch w) = Φ_ch w' ∧ w' 0 = w 0 ∧ w' 1 = w 1 ∧ w' 3 = w 3) ∧
      (∀ w : Euc4, |w 0| ≤ 1 / 64 → ‖WithLp.toLp 2 ![w 1 - c₁, w 3]‖ ≤ 3 / 80 →
        |w 2 - 11 / 8| ≤ 1 / 256 →
        Φ_drop (Φ_ch w) = Φ_ch (WithLp.toLp 2 ![w 0, w 1, w 2 - 1 / 8, w 3])) := by
  intro K_drop
  have hU_open : IsOpen swFinalGroupA4Usub :=
    (isOpen_lt (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 4)).continuous.abs continuous_const).inter
      ((isOpen_lt (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 4)).continuous.abs continuous_const).inter
        (isOpen_lt euc4SndCLM.continuous.norm continuous_const))
  let B_drop : Set Euc4 := {w : Euc4 | |w 0| < 1 / 32 ∧
    ‖WithLp.toLp 2 ![w 1 - c₁, w 3]‖ < 7 / 160 ∧ 39 / 32 < w 2 ∧ w 2 < 45 / 32}
  have hproj_u : Continuous (fun w : Euc4 => WithLp.toLp 2 ![w 1 - c₁, w 3] : Euc4 → Euc 2) :=
    (EuclideanSpace.equiv (Fin 2) ℝ).symm.continuous.comp (continuous_pi fun k => by
      fin_cases k
      · exact (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 4)).continuous.sub continuous_const
      · exact (EuclideanSpace.proj (𝕜 := ℝ) (3 : Fin 4)).continuous)
  have hB_open : IsOpen B_drop :=
    (isOpen_lt (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 4)).continuous.abs continuous_const).inter
      ((isOpen_lt hproj_u.norm continuous_const).inter
        ((isOpen_lt continuous_const (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 4)).continuous).inter
          (isOpen_lt (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 4)).continuous continuous_const)))
  have hBK : B_drop ⊆ K_drop := fun _ h => ⟨h.1.le, h.2.1.le, h.2.2.1.le, h.2.2.2.le⟩
  have hK_cpt : IsCompact K_drop := by
    have hcl : IsClosed K_drop :=
      (isClosed_le (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 4)).continuous.abs continuous_const).inter
        ((isClosed_le hproj_u.norm continuous_const).inter
          ((isClosed_le continuous_const (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 4)).continuous).inter
            (isClosed_le (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 4)).continuous continuous_const)))
    refine (isCompact_closedBall (0 : Euc4) 4).of_isClosed_subset hcl fun w hw => ?_
    rw [mem_closedBall_zero_iff]
    have hw1 : |w 1 - c₁| ≤ 7 / 160 := (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le (WithLp.toLp 2 ![w 1 - c₁, w 3]) 0).trans hw.2.1
    have hw3 : |w 3| ≤ 7 / 160 := (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le (WithLp.toLp 2 ![w 1 - c₁, w 3]) 1).trans hw.2.1
    have hw1a : |w 1| ≤ 57 / 200 + 7 / 160 := by
      have := abs_add_le (w 1 - c₁) c₁; rw [sub_add_cancel] at this; linarith
    have hsq : ‖w‖ ^ 2 = (w 0) ^ 2 + (w 1) ^ 2 + (w 2) ^ 2 + (w 3) ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_four]; simp [Real.norm_eq_abs, sq_abs]
    have h0s : (w 0) ^ 2 ≤ (1 / 32 : ℝ) ^ 2 := by rw [← sq_abs]; nlinarith [abs_nonneg (w 0), hw.1]
    have h1s : (w 1) ^ 2 ≤ (57 / 200 + 7 / 160 : ℝ) ^ 2 := by rw [← sq_abs]; nlinarith [abs_nonneg (w 1)]
    have h2s : (w 2) ^ 2 ≤ (45 / 32 : ℝ) ^ 2 := by nlinarith [hw.2.2.1, hw.2.2.2]
    have h3s : (w 3) ^ 2 ≤ (7 / 160 : ℝ) ^ 2 := by rw [← sq_abs]; nlinarith [abs_nonneg (w 3)]
    nlinarith [norm_nonneg w]
  have hKU : K_drop ⊆ swFinalGroupA4Usub := fun w hw => by
    have hw1 : |w 1 - c₁| ≤ 7 / 160 := (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le (WithLp.toLp 2 ![w 1 - c₁, w 3]) 0).trans hw.2.1
    have hw3 : |w 3| ≤ 7 / 160 := (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le (WithLp.toLp 2 ![w 1 - c₁, w 3]) 1).trans hw.2.1
    have hw1a : |w 1| < 11 / 16 := by
      have := abs_add_le (w 1 - c₁) c₁; rw [sub_add_cancel] at this; linarith
    refine ⟨hw.1.trans_lt (by norm_num), hw1a, ?_⟩
    have hsq := s1bp_snd_norm_sq w
    have h3s : (w 3) ^ 2 ≤ (7 / 160 : ℝ) ^ 2 := by rw [← sq_abs]; nlinarith [abs_nonneg (w 3)]
    nlinarith [norm_nonneg (euc4SndCLM w), hw.2.2.1, hw.2.2.2]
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
  have hχ_bd (z : Euc4) : |χ₀ z| ≤ 1 := by
    have h0 := swBBPushPlateau1D_bounds (1 / 64) (1 / 32) (z 0)
    have h1 := swBBPushPlateau1D_bounds ((3 / 80 : ℝ) ^ 2) ((7 / 160 : ℝ) ^ 2) ((z 1) ^ 2 + (z 3) ^ 2)
    rw [abs_of_nonneg (mul_nonneg h0.1 h1.1)]; nlinarith
  obtain ⟨Φ₀, hΦ₀_cd, hΦ₀_symm, hΦ₀_keep, hΦ₀_fix, hΦ₀_lin⟩ :=
    swBBPush_kStep_coordShift4D (2 : Fin 4) hχ_cd hχ_indep hχ_bd
      (a := 5 / 64) (b := 3 / 32) (by norm_num) (by norm_num) (-(1 / 8 : ℝ))
  let T : Euc4 ≃ₜ Euc4 := (Homeomorph.subRight c_vec).trans (Φ₀.trans (Homeomorph.addRight c_vec))
  let ψ : SmoothEucDiffeo 4 :=
    ⟨T.toEquiv, (hΦ₀_cd.comp (contDiff_id.sub contDiff_const)).add contDiff_const,
      (hΦ₀_symm.comp (contDiff_id.sub contDiff_const)).add contDiff_const⟩
  have hψ_keep (w : Euc4) (k : Fin 4) (hk : k ≠ 2) : ψ.toEquiv w k = w k := by
    change (Φ₀ (w - c_vec) + c_vec) k = w k; simp [hΦ₀_keep _ k hk]
  have hψ_fix (w : Euc4) (hw : w ∉ B_drop) : ψ.toEquiv w = w := by
    have hnot : 1 / 32 ≤ |w 0| ∨ 7 / 160 ≤ ‖WithLp.toLp 2 ![w 1 - c₁, w 3]‖ ∨ w 2 ≤ 39 / 32 ∨ 45 / 32 ≤ w 2 := by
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
      · right; change 3 / 32 ≤ |w 2 - 21 / 16|; rw [abs_of_nonpos (by linarith)]; linarith
      · right; change 3 / 32 ≤ |w 2 - 21 / 16|; rw [abs_of_nonneg (by linarith)]; linarith
    change Φ₀ (w - c_vec) + c_vec = w; rw [hfix0, sub_add_cancel]
  obtain ⟨Φ_drop, hΦd_on, hΦd_out, hΦd_map⟩ := exists_smoothDiffeo4D_of_compact_supported
    hU_open hB_open hK_cpt hBK hKU hΦ_cd hΦ_bij hΦ_inj ψ hψ_fix
  refine ⟨Φ_drop, hK_cpt, hKU, fun y hy => hΦd_out y fun h => hy (Set.image_mono hBK h), ?_, ?_, ?_⟩
  · rintro _ ⟨w, hwK, rfl⟩
    by_cases hwB : w ∈ B_drop
    · exact Set.image_mono hBK (hΦd_map ⟨w, hwB, rfl⟩)
    · rw [hΦd_on w hwK, hψ_fix w hwB]; exact ⟨w, hwK, rfl⟩
  · intro w hwU
    by_cases hwK : w ∈ K_drop
    · have hψK : ψ.toEquiv w ∈ K_drop := by
        by_cases hwB : w ∈ B_drop
        · by_contra hnotK
          have hnotB : ψ.toEquiv w ∉ B_drop := fun h => hnotK (hBK h)
          have hfix2 : ψ.toEquiv (ψ.toEquiv w) = ψ.toEquiv w := hψ_fix (ψ.toEquiv w) hnotB
          exact hnotB ((ψ.toEquiv.injective hfix2).symm ▸ hwB)
        · rw [hψ_fix w hwB]; exact hwK
      exact ⟨ψ.toEquiv w, hKU hψK, hΦd_on w hwK, hψ_keep w 0 (by decide), hψ_keep w 1 (by decide), hψ_keep w 3 (by decide)⟩
    · exact ⟨w, hwU, hΦd_out _ fun ⟨w', hw'B, hEq⟩ => hwK (hΦ_inj (hKU (hBK hw'B)) hwU hEq ▸ hBK hw'B), rfl, rfl, rfl⟩
  · intro w hw0 hw13 hw2
    have hwK : w ∈ K_drop := ⟨by linarith, by linarith, by linarith [(abs_le.mp hw2).1], by linarith [(abs_le.mp hw2).2]⟩
    rw [hΦd_on w hwK]; congr 1
    have hχ1 : χ₀ (w - c_vec) = 1 := by
      dsimp only [χ₀]
      have h0 : swBBPushPlateau1D (1 / 64) (1 / 32) ((w - c_vec) 0) = 1 :=
        swBBPushPlateau1D_one_of_le (by norm_num) (by norm_num) (by simpa [c_vec] using hw0)
      have hsq : ((w - c_vec) 1) ^ 2 + ((w - c_vec) 3) ^ 2 = ‖WithLp.toLp 2 ![w 1 - c₁, w 3]‖ ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; simp [c_vec, Real.norm_eq_abs, sq_abs]
      have h1 : swBBPushPlateau1D ((3 / 80 : ℝ) ^ 2) ((7 / 160 : ℝ) ^ 2) (((w - c_vec) 1) ^ 2 + ((w - c_vec) 3) ^ 2) = 1 :=
        swBBPushPlateau1D_one_of_le (by positivity) (by norm_num) (by
          rw [hsq, abs_of_nonneg (sq_nonneg _)]; nlinarith [norm_nonneg (WithLp.toLp 2 ![w 1 - c₁, w 3])])
      rw [h0, h1, mul_one]
    have hlin := hΦ₀_lin (w - c_vec)
      (by change |w 2 - 21 / 16| ≤ 5 / 64; exact abs_le.mpr ⟨by linarith [(abs_le.mp hw2).1], by linarith [(abs_le.mp hw2).2]⟩)
      (by rw [hχ1, mul_one]; change |w 2 - 21 / 16 + -(1 / 8)| ≤ 5 / 64
          exact abs_le.mpr ⟨by linarith [(abs_le.mp hw2).1], by linarith [(abs_le.mp hw2).2]⟩)
    rw [hχ1, mul_one] at hlin
    change Φ₀ (w - c_vec) + c_vec = _; rw [hlin]
    ext k; fin_cases k <;> (simp [c_vec, EuclideanSpace.single]; try ring)

variable {r : M → HalfLine} {K : Set M} {ι : Type} {η_fill : ControlRadius}
  {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius (stage4TwoRoundEta_v4 η_fill)) K ι}
  {Qv : P1APreparedStage3Output_v5 (stage4TwoRoundEta_v4 η_fill) P}
  {hLift : SwarmCliffordModelLiftEq_v5 Qv}
  {oc : Sub24OutwardCaps Qv hLift}
  {S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift}
  {sep : Extra05Round1SeparatedCapsV2 η_fill Qv hLift oc S1}
  {G : Extra05EGenericCapFamily (s2bParBdry (S1 := S1) (hG_eq := sep.hG_eq))
    (s2bInitCap sep) P.orient (s2bZopen Qv S1) (s2bZcore sep)}

/-- **Theorem 3 (`swFinal99B_step1_stage1_D1_clear_set`)**:
5-line universal obstacle clearance for Stage-1 `D_1` (instantiates directly to `Z := v6StepDKbB Qv` for `#642`). -/
theorem swFinal99B_step1_stage1_D1_clear_set
    {Sel : Extra05EPunctureSelection G}
    {a : ∀ x : SwFinalGroupFPosIdx Sel, Fin (swFinalGroupF_n Sel x) → ℝ}
    {D_1 : ∀ x : SwFinalGroupFPosIdx Sel, SmoothCap4D (extra05E_sub25_parBdry x.1)}
    {Φ_1 : S2BPuncIdx Sel → SmoothDiffeo4D M} {S_1 : S2BPuncIdx Sel → Set M} {Z : Set M}
    (hFix : ∀ p y, y ∉ S_1 p → Φ_1 p y = y)
    (hS1_disj : ∀ p, Disjoint (S_1 p) Z)
    (hD1_in : ∀ x (i : Fin (swFinalGroupF_n Sel x)) (u' : ClosedD2),
      ‖u'.1 - (swFinalGroupF_puncEquiv Sel x i).1.1‖ < a x i →
      (D_1 x).disc.core u' = Φ_1 ⟨x.1, swFinalGroupF_puncEquiv Sel x i⟩ ((G.C x.1).disc.core u'))
    (hD1_out : ∀ x (u' : ClosedD2),
      (∀ i, a x i ≤ ‖u'.1 - (swFinalGroupF_puncEquiv Sel x i).1.1‖) →
      (D_1 x).disc.core u' = (G.C x.1).disc.core u')
    (hGC_clear : ∀ (x : SwFinalGroupFPosIdx Sel) (u' : ClosedD2), ‖u'.1‖ < 1 → (G.C x.1).disc.core u' ∉ Z)
    (x : SwFinalGroupFPosIdx Sel) (u' : ClosedD2) (hu' : ‖u'.1‖ < 1) :
    (D_1 x).disc.core u' ∉ Z := by
  by_cases hnear : ∃ i : Fin (swFinalGroupF_n Sel x), ‖u'.1 - (swFinalGroupF_puncEquiv Sel x i).1.1‖ < a x i
  · obtain ⟨i, hi⟩ := hnear
    let p : S2BPuncIdx Sel := ⟨x.1, swFinalGroupF_puncEquiv Sel x i⟩
    rw [hD1_in x i u' hi]; intro hmem
    have hfix : Φ_1 p (Φ_1 p ((G.C x.1).disc.core u')) = Φ_1 p ((G.C x.1).disc.core u') :=
      hFix p _ (Set.disjoint_right.mp (hS1_disj p) hmem)
    exact hGC_clear x u' hu' ((Φ_1 p).toHomeomorph.injective hfix ▸ hmem)
  · push Not at hnear; rw [hD1_out x u' hnear]; exact hGC_clear x u' hu'

end PencilDropAndClear

#print axioms Poincare4DModern.Core.swFinal99B_step1_pencil_disj_keptPush
#print axioms Poincare4DModern.Core.swFinal99B_step1_verticalDrop_diffeo
#print axioms Poincare4DModern.Core.swFinal99B_step1_stage1_D1_clear_set

end Poincare4DModern.Core
