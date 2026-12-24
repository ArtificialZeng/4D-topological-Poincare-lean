/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_Sub24_08B1_MultiPunctureBaseSeam4D
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_Sub24_07B_HalfIdMultiPuncture4D
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_SwRootWire_04_EnrichedV3BControlledSupplyToHP1A_4D

set_option maxSynthPendingDepth 3

noncomputable section


/-!
# Frontier #3 Path Alpha — `Sub24_08B`: Multi-Puncture Tube Absorption → Literal `SmoothModelSurfaceStage4D` & `CdxAstraV3BStagePaths`
(`BKKPR15_16Stage4_SwarmP1AF3_Sub24_08B_MultiPunctureTubeStageV3B4D`)

Compact (~26 KB) multi-puncture builder uniting compiled `Sub24_08B1`, `Sub24_08A`, `Sub24_07B`,
and `SwRootWire_04`:
1. **`sub24_08B_multiPuncture_tubes_to_surfaceStage`**: glues `g ≥ 1` pairwise-disjoint regular
   tubes `A j : Cdx25B2RegularAnnulus M` and donor punctured tori `(T_map j, U_T j)` onto a
   punctured base `(F, UF)` with **ZERO seam-germ assumption**, preserving `torusBasisA/BMap`
   verbatim and `F ∘ (ψ × id)` outside the tiny puncture collars.
2. **`sub24_08B_multiPuncture_tubes_to_v3bStagePaths`**: upgrades `sub24_08B_multiPuncture_tubes_to_surfaceStage`
   at any `R_out ∈ (1/4, 3/4]` to certify BOTH `Sub24V3BStageClearAt S R_out wall` AND
   `CdxAstraV3B_01B4.CdxAstraV3BStagePaths S wall` directly for `SwV3BSub32_02.SwV3BSub32P1Good`!

All declarations depend strictly on `[propext, Classical.choice, Quot.sound]`.
-/

set_option autoImplicit false
set_option linter.unusedVariables true
set_option maxHeartbeats 2000000

noncomputable section

namespace Poincare4DModern.Core

open Set Metric Topology Function Filter
open Poincare4DModern.DiffTop
open scoped Manifold ContDiff Classical

section MultiPunctureTubeStage

variable {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]

private lemma sub24_08B_torusChordMap_mem_int {q v : Euc 2}
    (hq_lo : 1 / 4 < ‖q‖) (hq_hi : ‖q‖ < 3 / 8) (hv : ‖v‖ < 1) :
    torusChordMap (euc2ProdToEuc4 (q, v)) ∈ modelPuncturedTorus4DInt := by
  have hq0 : |q 0| ≤ 2 := ((Real.norm_eq_abs _ ▸ PiLp.norm_apply_le q 0).trans hq_hi.le).trans (by norm_num)
  have hq1 : |q 1| ≤ 2 := ((Real.norm_eq_abs _ ▸ PiLp.norm_apply_le q 1).trans hq_hi.le).trans (by norm_num)
  refine ⟨((⟨chordS1 (q 0), mem_sphere_zero_iff_norm.mpr (norm_chordS1 hq0)⟩,
    ⟨chordS1 (q 1), mem_sphere_zero_iff_norm.mpr (norm_chordS1 hq1)⟩),
    ⟨v, mem_closedBall_zero_iff.mpr hv.le⟩), ⟨?_, mem_ball_zero_iff.mpr hv⟩, by simp [torusChordMap]⟩
  change (1 / 16 : ℝ) < ‖chordS1 (q 0) - torusBaseE0‖ ^ 2 + ‖chordS1 (q 1) - torusBaseE0‖ ^ 2
  rw [norm_sq_chordS1_sub_e0 hq0, norm_sq_chordS1_sub_e0 hq1]
  have hsq : q 0 ^ 2 + q 1 ^ 2 = ‖q‖ ^ 2 := by
    have h := (EuclideanSpace.norm_sq_eq q).symm; rw [Fin.sum_univ_two] at h
    simpa [Real.norm_eq_abs, sq_abs] using h
  rw [hsq]; nlinarith

/-- **Multi-Puncture Regular-Tube Absorption → Literal `SmoothModelSurfaceStage4D b`**:
Glues `g ≥ 1` pairwise-disjoint regular tubes `A j : Cdx25B2RegularAnnulus M` and donor punctured
tori `T_map j` onto a punctured base `(F, UF)` with **ZERO seam-germ assumption**, preserving
`torusBasisAMap`/`torusBasisBMap` verbatim and `F ∘ (ψ × id)` outside the tiny puncture collars. -/
theorem sub24_08B_multiPuncture_tubes_to_surfaceStage
    {K : Set M} {b : FramedDiskBoundary M K}
    {g : ℕ} (hg : 1 ≤ g)
    {R_src R_out : ℝ} (hRsrc0 : 0 < R_src) (hRsrc1 : R_src < 1)
    (hRout_gt : (1 / 4 : ℝ) < R_out) (hRout1 : R_out < 1)
    (u : Fin g → Euc 2) (δ ε : Fin g → ℝ)
    (hδ0 : ∀ j, 0 < δ j) (hε0 : ∀ j, 0 < ε j) (hε_le : ∀ j, ε j ≤ 1 / 2)
    (hu_col_in : ∀ j, ‖u j‖ + (1 + ε j) * δ j < R_src)
    (hu_col_disj : Pairwise fun j₁ j₂ => (1 + ε j₁) * δ j₁ + (1 + ε j₂) * δ j₂ < ‖u j₁ - u j₂‖)
    (F : Euc4 → M) (UF : Set Euc4)
    (hUF_open : IsOpen UF)
    (hF_cd : ContMDiffOn (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ F UF)
    (hF_bij : ∀ x ∈ UF, Function.Bijective (fderiv ℝ (chartAt Euc4 (F x) ∘ F) x))
    (hF_dom : handleToEuc4 '' {p : StandardHandle | ∀ j : Fin g, δ j ≤ ‖(p.1 : Euc 2) - u j‖} ⊆ UF)
    (hF_inj : Set.InjOn F (handleToEuc4 '' {p : StandardHandle | ∀ j : Fin g, δ j ≤ ‖(p.1 : Euc 2) - u j‖}))
    (hF_K : Disjoint (F '' (handleToEuc4 '' {p : StandardHandle | ∀ j : Fin g, δ j ≤ ‖(p.1 : Euc 2) - u j‖})) K)
    (hF_b : ∀ p : attachingRegion, F (handleToEuc4 p.1) = b.map p)
    (A : Fin g → Cdx25B2RegularAnnulus M)
    (T_map : Fin g → Euc4 → M) (U_T : Fin g → Set Euc4)
    (hUT_open : ∀ j, IsOpen (U_T j))
    (hT_cd : ∀ j, ContMDiffOn (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ (T_map j) (U_T j))
    (hT_bij : ∀ j, ∀ x ∈ U_T j, Function.Bijective (fderiv ℝ (chartAt Euc4 (T_map j x) ∘ T_map j) x))
    (hT_dom : ∀ j, modelPuncturedTorus4D ⊆ U_T j)
    (hT_inj : ∀ j, Set.InjOn (T_map j) modelPuncturedTorus4D)
    (hRim_in : ∀ (j : Fin g) (q : attachingRegion),
      (A j).F (handleToEuc4 q.1) = F (euc2ProdToEuc4 (u j + δ j • q.1.1.1, q.1.2.1)))
    (hRim_out : ∀ (j : Fin g) (q : attachingRegion),
      (A j).F (euc2ProdToEuc4 ((3 / 2 : ℝ) • q.1.1.1, q.1.2.1)) =
        T_map j (torusChordMap (euc2ProdToEuc4 ((1 / 4 : ℝ) • q.1.1.1, q.1.2.1))))
    (V_in V_out : Fin g → Set M)
    (hVin_open : ∀ j, IsOpen (V_in j))
    (hVin_rim : ∀ (j : Fin g) (q : attachingRegion),
      F (euc2ProdToEuc4 (u j + δ j • q.1.1.1, q.1.2.1)) ∈ V_in j)
    (hVout_open : ∀ j, IsOpen (V_out j))
    (hVout_rim : ∀ (j : Fin g) (q : attachingRegion),
      T_map j (torusChordMap (euc2ProdToEuc4 ((1 / 4 : ℝ) • q.1.1.1, q.1.2.1))) ∈ V_out j)
    (hDisj_A_T : ∀ j, Disjoint ((A j).F '' cdx25B_openAnnulus ∪ V_in j) (T_map j '' modelPuncturedTorus4D))
    (hDisj_tube_base : ∀ j,
      Disjoint ((A j).F '' {z ∈ cdx25B_annulus | 1 < ‖(euc4ToEuc2Prod z).1‖} ∪ V_out j ∪
        T_map j '' modelPuncturedTorus4D)
        (F '' (handleToEuc4 '' {p : StandardHandle | ∀ l : Fin g, δ l ≤ ‖(p.1 : Euc 2) - u l‖})))
    (hArm_pw : Pairwise fun j₁ j₂ : Fin g =>
      Disjoint ((A j₁).F '' cdx25B_annulus ∪ V_in j₁ ∪ V_out j₁ ∪ T_map j₁ '' modelPuncturedTorus4D)
        ((A j₂).F '' cdx25B_annulus ∪ V_in j₂ ∪ V_out j₂ ∪ T_map j₂ '' modelPuncturedTorus4D))
    (hArm_K : ∀ j, Disjoint ((A j).F '' cdx25B_annulus ∪ V_in j ∪ V_out j ∪ T_map j '' modelPuncturedTorus4D) K) :
    ∃ (S : SmoothModelSurfaceStage4D b) (hG : S.toThickened.genus = g) (ψ : SmoothEucDiffeo 2),
      (∀ z : Euc 2, (1 + max R_out R_src) / 2 ≤ ‖z‖ → ψ.toEquiv z = z) ∧
      (∀ z : Euc 2, R_out ≤ ‖z‖ → R_src ≤ ‖ψ.toEquiv z‖) ∧
      (∀ (j : Fin g) (w : Euc 2), ‖w‖ ≤ 1 →
        ψ.toEquiv (punctureCenter g j + punctureRadius g • w) = u j + δ j • w) ∧
      (∀ (z : Euc4), (∀ j : Fin g, (1 + ε j / 2) * δ j ≤ ‖ψ.toEquiv (euc4ToEuc2Prod z).1 - u j‖) →
        S.baseMap z = F (euc2ProdToEuc4 (ψ.toEquiv (euc4ToEuc2Prod z).1, (euc4ToEuc2Prod z).2))) ∧
      (∀ (j : Fin g) (u' : Euc 2) (v : ClosedD2),
        δ j ≤ ‖ψ.toEquiv u' - u j‖ → ‖ψ.toEquiv u' - u j‖ ≤ (1 + ε j) * δ j →
        S.baseMap (euc2ProdToEuc4 (u', v.1)) ∈
          F '' {w : Euc4 | δ j ≤ ‖(euc4ToEuc2Prod w).1 - u j‖ ∧
            ‖(euc4ToEuc2Prod w).1 - u j‖ ≤ (1 + ε j) * δ j ∧ ‖(euc4ToEuc2Prod w).2‖ ≤ 1}) ∧
      (∀ (j : Fin g) (p : attachingRegion),
        S.torusMap (j.cast hG.symm) (torusBasisAMap p) = T_map j (torusBasisAMap p) ∧
        S.torusMap (j.cast hG.symm) (torusBasisBMap p) = T_map j (torusBasisBMap p)) ∧
      (∀ j : Fin g, S.torusMap (j.cast hG.symm) '' modelPuncturedTorus4D ⊆
        (A j).F '' cdx25B_annulus ∪ V_in j ∪ V_out j ∪ T_map j '' modelPuncturedTorus4D) ∧
      S.toThickened.thickening ⊆
        F '' (handleToEuc4 '' {p : StandardHandle | ∀ j : Fin g, δ j ≤ ‖(p.1 : Euc 2) - u j‖}) ∪
          ⋃ j : Fin g, ((A j).F '' cdx25B_annulus ∪ V_in j ∪ V_out j ∪ T_map j '' modelPuncturedTorus4D) := by
  classical
  let baseDom : Set Euc4 := handleToEuc4 '' {p : StandardHandle | ∀ j : Fin g, δ j ≤ ‖(p.1 : Euc 2) - u j‖}
  let colDom (j : Fin g) : Set Euc4 :=
    {z : Euc4 | δ j ≤ ‖(euc4ToEuc2Prod z).1 - u j‖ ∧
      ‖(euc4ToEuc2Prod z).1 - u j‖ ≤ (1 + ε j) * δ j ∧ ‖(euc4ToEuc2Prod z).2‖ ≤ 1}
  have hu_in (j : Fin g) : ‖u j‖ + δ j < R_src := by nlinarith [hu_col_in j, hε0 j, hδ0 j]
  have hu_disj : Pairwise fun j₁ j₂ => δ j₁ + δ j₂ < ‖u j₁ - u j₂‖ := fun j₁ j₂ hne => by
    have hgap : (1 + ε j₁) * δ j₁ + (1 + ε j₂) * δ j₂ < ‖u j₁ - u j₂‖ := hu_col_disj hne
    nlinarith [hgap, hε0 j₁, hε0 j₂, hδ0 j₁, hδ0 j₂]
  have hCol_sub_base (j : Fin g) : colDom j ⊆ baseDom := by
    intro z hz
    have hx_lt1 : ‖(euc4ToEuc2Prod z).1‖ < 1 := by
      have htri := norm_add_le ((euc4ToEuc2Prod z).1 - u j) (u j)
      rw [sub_add_cancel] at htri; linarith [hz.2.1, hu_col_in j, hRsrc1]
    refine ⟨(⟨(euc4ToEuc2Prod z).1, mem_closedBall_zero_iff.mpr hx_lt1.le⟩,
      ⟨(euc4ToEuc2Prod z).2, mem_closedBall_zero_iff.mpr hz.2.2⟩), fun l => ?_, by
      simp [handleToEuc4, euc2ProdToEuc4_euc4ToEuc2Prod]⟩
    by_cases hlj : l = j
    · subst hlj; exact hz.1
    · have hgap : (1 + ε l) * δ l + (1 + ε j) * δ j < ‖u l - u j‖ := hu_col_disj hlj
      have htri := norm_sub_le_norm_sub_add_norm_sub (u l) (euc4ToEuc2Prod z).1 (u j)
      rw [norm_sub_rev (u l) (euc4ToEuc2Prod z).1] at htri
      change δ l ≤ ‖(euc4ToEuc2Prod z).1 - u l‖
      nlinarith [hz.2.1, hε0 l, hδ0 l]
  -- Step 1: Smooth all `g` base puncture seams via compiled `Sub24_08B1`.
  obtain ⟨F', UF', W_j, G_j, A'_j, V_in', hUF'_open, hF'_dom, hF'_cd, hF'_bij, hF'_inj, hF'_img_sub,
      hF'_eq_out_le, hF'_col_img, hF'_eq_G_on_col, hG_props, hA'_props, hVin'_props⟩ :=
    sub24_08B1_smooth_multiPuncture_base_seams hRsrc1 u δ ε hδ0 hε0 hε_le hu_col_in hu_col_disj
      F UF hUF_open hF_cd hF_bij hF_dom hF_inj A hRim_in V_in hVin_open hVin_rim
      (fun j => (hDisj_tube_base j).mono_left (subset_union_left.trans subset_union_left))
  -- Step 2: Absorb each smoothed annulus `A'_j` into `T_map j` via compiled `Sub24_08A`.
  have hStep2 (j : Fin g) :=
    sub24_08A_absorb_annulus_into_puncturedTorus (hUT_open j) (hT_cd j) (hT_bij j) (hT_dom j) (hT_inj j)
      (A'_j j) (fun q => ((hA'_props j).2.2.1 q).trans (hRim_out j q))
      ((hDisj_A_T j).mono_left (((hA'_props j).2.2.2.2).trans (union_subset_union_right _ (hVin'_props j).2.1)))
      (hVout_open j) (hVout_rim j)
  choose torusF' U_T' hUT'_open hTor'_dom hTor'_cd hTor'_bij hTor'_inj hTor'_col hTor'_seam
    hTor'_basis hTor'_img hTor'_openImg using hStep2
  have hTor'_img_arm (j : Fin g) : torusF' j '' modelPuncturedTorus4D ⊆
      (A j).F '' cdx25B_annulus ∪ V_in j ∪ V_out j ∪ T_map j '' modelPuncturedTorus4D := by
    refine (hTor'_img j).trans ?_
    have h1 : (A'_j j).F '' cdx25B_annulus ⊆ (A j).F '' cdx25B_annulus ∪ V_in j :=
      ((hA'_props j).2.2.2.1).trans (union_subset_union_right _ (hVin'_props j).2.1)
    exact union_subset (union_subset (h1.trans (subset_union_left.trans subset_union_left))
      (subset_union_right.trans subset_union_left)) subset_union_right
  have hSeamPt_mem (j : Fin g) (p : attachingRegion) : u j + δ j • (p.1.1 : Euc 2) ∈ ClosedD2 := by
    rw [mem_closedBall_zero_iff]
    calc ‖u j + δ j • (p.1.1 : Euc 2)‖ ≤ ‖u j‖ + ‖δ j • (p.1.1 : Euc 2)‖ := norm_add_le _ _
      _ = ‖u j‖ + δ j := by rw [norm_smul, Real.norm_eq_abs, abs_of_pos (hδ0 j),
          mem_sphere_zero_iff_norm.mp p.2, mul_one]
      _ ≤ 1 := ((hu_in j).trans hRsrc1).le
  have hSeam_glue (j : Fin g) (p : attachingRegion) :
      F' (handleToEuc4 (⟨u j + δ j • (p.1.1 : Euc 2), hSeamPt_mem j p⟩, p.1.2)) =
      torusF' j (torusThickMap (swarmNeckSeamParam true ⟨p.1.1.1, p.2⟩).1.1.1
        (swarmNeckSeamParam true ⟨p.1.1.1, p.2⟩).1.2.1 p.1.2.1) := by
    rw [hTor'_seam j p, (hA'_props j).2.1 p]
    have hmem : handleToEuc4 (⟨u j + δ j • (p.1.1 : Euc 2), hSeamPt_mem j p⟩, p.1.2) ∈ colDom j := by
      refine ⟨?_, ?_, by simpa [handleToEuc4, euc4ToEuc2Prod_euc2ProdToEuc4] using mem_closedBall_zero_iff.mp p.1.2.2⟩
      · simp only [handleToEuc4, euc4ToEuc2Prod_euc2ProdToEuc4, add_sub_cancel_left, norm_smul,
          Real.norm_of_nonneg (hδ0 j).le, mem_sphere_zero_iff_norm.mp p.2, mul_one]; exact le_rfl
      · simp only [handleToEuc4, euc4ToEuc2Prod_euc2ProdToEuc4, add_sub_cancel_left, norm_smul,
          Real.norm_of_nonneg (hδ0 j).le, mem_sphere_zero_iff_norm.mp p.2, mul_one]; nlinarith [hε0 j, hδ0 j]
    rw [(hF'_eq_G_on_col j _ hmem).1]
    congr 1; simp only [sub24_08B1_invAff, handleToEuc4, euc4ToEuc2Prod_euc2ProdToEuc4, add_sub_cancel_left,
      smul_smul, inv_mul_cancel₀ (hδ0 j).ne', one_smul]
  have hBase_inter_torus (j : Fin g) :
      (F' '' baseDom) ∩ (torusF' j '' modelPuncturedTorus4D) =
        F' '' (handleToEuc4 '' {p : StandardHandle | ‖(p.1 : Euc 2) - u j‖ = δ j}) := by
    apply le_antisymm
    · rintro y ⟨⟨z, hzB, rfl⟩, ⟨w, hwM, hwEq⟩⟩
      by_cases hwSeam : w ∈ torusChordMap '' {x : Euc4 | ‖(euc4ToEuc2Prod x).1‖ = 1 / 4 ∧ ‖(euc4ToEuc2Prod x).2‖ ≤ 1}
      · rcases hwSeam with ⟨x, ⟨hx14, hxv⟩, rfl⟩
        obtain ⟨q, rfl⟩ := cdx25B2_at_radius (1 / 4) (by norm_num) hx14 hxv
        have hseam_eq : torusChordMap (euc2ProdToEuc4 ((1 / 4 : ℝ) • q.1.1.1, q.1.2.1)) =
            torusThickMap (swarmNeckSeamParam true ⟨q.1.1.1, q.2⟩).1.1.1
              (swarmNeckSeamParam true ⟨q.1.1.1, q.2⟩).1.2.1 q.1.2.1 := by
          have ht : tgReflX2D true q.1.1.1 = q.1.1.1 := by ext i; fin_cases i <;> simp [tgReflX2D]
          change torusThickMap (chordS1 ((euc4ToEuc2Prod (euc2ProdToEuc4 ((1 / 4 : ℝ) • q.1.1.1, q.1.2.1))).1 0))
              (chordS1 ((euc4ToEuc2Prod (euc2ProdToEuc4 ((1 / 4 : ℝ) • q.1.1.1, q.1.2.1))).1 1))
              (euc4ToEuc2Prod (euc2ProdToEuc4 ((1 / 4 : ℝ) • q.1.1.1, q.1.2.1))).2 =
            torusThickMap (chordS1 (((1 / 4 : ℝ) • tgReflX2D true q.1.1.1) 0))
              (chordS1 (((1 / 4 : ℝ) • tgReflX2D true q.1.1.1) 1)) q.1.2.1
          rw [ht, euc4ToEuc2Prod_euc2ProdToEuc4]
        rw [hseam_eq, ← hSeam_glue j q] at hwEq
        refine ⟨_, ⟨(⟨u j + δ j • q.1.1.1, hSeamPt_mem j q⟩, q.1.2), ?_, rfl⟩, hwEq⟩
        change ‖u j + δ j • q.1.1.1 - u j‖ = δ j
        simp only [add_sub_cancel_left, norm_smul, Real.norm_of_nonneg (hδ0 j).le,
          mem_sphere_zero_iff_norm.mp q.2, mul_one]
      · exfalso
        have hopen := hTor'_openImg j ⟨w, ⟨hwM, hwSeam⟩, rfl⟩
        rcases hopen with (⟨x, ⟨hxA, hx1⟩, hxEq⟩ | hVout) | hTm
        · by_cases hzCol : z ∈ colDom j
          · have hg := hF'_eq_G_on_col j z hzCol
            rw [(hA'_props j).1 x hxA] at hxEq
            have hxA1 : 1 ≤ ‖(euc4ToEuc2Prod x).1‖ := hxA.1
            have hxA2 : ‖(euc4ToEuc2Prod x).1‖ ≤ 3 / 2 := hxA.2.1
            have hn := sub24_08A_revRad4D_norm (z := x) (by linarith) (by linarith)
            have hrev_in : 1 / 2 ≤ ‖(euc4ToEuc2Prod (sub24_08A_revRad4D x)).1‖ ∧
                ‖(euc4ToEuc2Prod (sub24_08A_revRad4D x)).1‖ ≤ 1 + ε j ∧
                ‖(euc4ToEuc2Prod (sub24_08A_revRad4D x)).2‖ ≤ 1 :=
              ⟨by linarith, by linarith [hε0 j],
                by simpa [sub24_08A_revRad4D, euc4ToEuc2Prod_euc2ProdToEuc4] using hxA.2.2⟩
            have hinvEq := (hG_props j).2.2.2.2 ⟨by linarith [hg.2.1], hg.2.2.1, hg.2.2.2⟩ hrev_in
              (hg.1.symm.trans (hwEq.symm.trans hxEq.symm))
            have hnorm := congrArg (fun a => ‖(euc4ToEuc2Prod a).1‖) hinvEq
            rw [hn] at hnorm
            linarith [hg.2.1, hx1]
          · have hge_j : (1 + ε j / 2) * δ j ≤ ‖(euc4ToEuc2Prod z).1 - u j‖ := by
              rcases hzB with ⟨p, hp, rfl⟩; by_contra! hlt; apply hzCol
              exact ⟨by simpa [handleToEuc4, euc4ToEuc2Prod_euc2ProdToEuc4] using hp j,
                by nlinarith [hε0 j, hδ0 j],
                by simpa [handleToEuc4, euc4ToEuc2Prod_euc2ProdToEuc4] using mem_closedBall_zero_iff.mp p.2.2⟩
            have hFz_far : F' z ∈ F '' (baseDom ∩ {a : Euc4 | (1 + ε j / 2) * δ j ≤ ‖(euc4ToEuc2Prod a).1 - u j‖}) := by
              by_cases hex : ∃ k, z ∈ colDom k
              · rcases hex with ⟨k, hk⟩
                have hkj : k ≠ j := fun h => hzCol (h ▸ hk)
                obtain ⟨w₂, hw₂, hw₂Eq⟩ := hF'_col_img k z hk
                refine ⟨w₂, ⟨hCol_sub_base k hw₂, ?_⟩, hw₂Eq⟩
                have hgap : (1 + ε j) * δ j + (1 + ε k) * δ k < ‖u j - u k‖ := hu_col_disj hkj.symm
                have htri := norm_sub_le_norm_sub_add_norm_sub (u j) (euc4ToEuc2Prod w₂).1 (u k)
                rw [norm_sub_rev (u j) (euc4ToEuc2Prod w₂).1] at htri
                change (1 + ε j / 2) * δ j ≤ ‖(euc4ToEuc2Prod w₂).1 - u j‖
                nlinarith [hgap, hw₂.2.1, hε0 j, hδ0 j]
              · have hge_all : ∀ l, (1 + ε l / 2) * δ l ≤ ‖(euc4ToEuc2Prod z).1 - u l‖ := fun l => by
                  rcases hzB with ⟨p, hp, rfl⟩; by_contra! hlt; apply hex
                  exact ⟨l, by simpa [handleToEuc4, euc4ToEuc2Prod_euc2ProdToEuc4] using hp l,
                    by nlinarith [hε0 l, hδ0 l],
                    by simpa [handleToEuc4, euc4ToEuc2Prod_euc2ProdToEuc4] using mem_closedBall_zero_iff.mp p.2.2⟩
                rw [hF'_eq_out_le z hge_all]; exact ⟨z, ⟨hzB, hge_j⟩, rfl⟩
            rcases (hA'_props j).2.2.2.1 ⟨x, hxA, rfl⟩ with ⟨a, haA, haEq⟩ | hVin'
            · by_cases ha1 : 1 < ‖(euc4ToEuc2Prod a).1‖
              · exact Set.disjoint_left.mp (hDisj_tube_base j)
                  (Or.inl (Or.inl ⟨a, ⟨haA, ha1⟩, haEq.trans (hxEq.trans hwEq)⟩)) (hF'_img_sub ⟨z, hzB, rfl⟩)
              · have ha_eq1 : ‖(euc4ToEuc2Prod a).1‖ = 1 := le_antisymm (not_lt.mp ha1) haA.1
                obtain ⟨q, rfl⟩ := cdx25B2_at_radius 1 zero_lt_one ha_eq1 haA.2.2
                have hrim := hRim_in j q
                have hrim_mem : euc2ProdToEuc4 (u j + δ j • q.1.1.1, q.1.2.1) ∈ colDom j := by
                  refine ⟨?_, ?_, by simpa [euc4ToEuc2Prod_euc2ProdToEuc4] using mem_closedBall_zero_iff.mp q.1.2.2⟩
                  · simp only [euc4ToEuc2Prod_euc2ProdToEuc4, add_sub_cancel_left, norm_smul,
                      Real.norm_of_nonneg (hδ0 j).le, mem_sphere_zero_iff_norm.mp q.2, mul_one]; exact le_rfl
                  · simp only [euc4ToEuc2Prod_euc2ProdToEuc4, add_sub_cancel_left, norm_smul,
                      Real.norm_of_nonneg (hδ0 j).le, mem_sphere_zero_iff_norm.mp q.2, mul_one]; nlinarith [hε0 j, hδ0 j]
                obtain ⟨w₂, ⟨hw₂B, hw₂ge⟩, hw₂Eq⟩ := hFz_far
                have heqF : F w₂ = F (euc2ProdToEuc4 (u j + δ j • q.1.1.1, q.1.2.1)) :=
                  hw₂Eq.trans (hwEq.symm.trans (hxEq.symm.trans (haEq.symm.trans (by simpa [handleToEuc4] using hrim))))
                have hw₂_eq := hF_inj hw₂B (hCol_sub_base j hrim_mem) heqF
                have h1 := congrArg (fun b => ‖(euc4ToEuc2Prod b).1 - u j‖) hw₂_eq
                simp only [euc4ToEuc2Prod_euc2ProdToEuc4, add_sub_cancel_left, norm_smul,
                  Real.norm_of_nonneg (hδ0 j).le, mem_sphere_zero_iff_norm.mp q.2, mul_one] at h1
                have hw2ge' : (1 + ε j / 2) * δ j ≤ ‖(euc4ToEuc2Prod w₂).1 - u j‖ := hw₂ge
                nlinarith [hε0 j, hδ0 j, hw2ge', h1]
            · exact Set.disjoint_left.mp (hVin'_props j).2.2 ((hxEq.trans hwEq) ▸ hVin') hFz_far
        · exact Set.disjoint_left.mp (hDisj_tube_base j) (Or.inl (Or.inr (hwEq ▸ hVout)))
            (hF'_img_sub ⟨z, hzB, rfl⟩)
        · exact Set.disjoint_left.mp (hDisj_tube_base j) (Or.inr (hwEq ▸ hTm))
            (hF'_img_sub ⟨z, hzB, rfl⟩)
    · rintro y ⟨_, ⟨p, hp, rfl⟩, rfl⟩
      have hp' : ‖(p.1 : Euc 2) - u j‖ = δ j := hp
      have hp_col : handleToEuc4 p ∈ colDom j := by
        refine ⟨by simpa [handleToEuc4, euc4ToEuc2Prod_euc2ProdToEuc4] using hp'.ge,
          by simpa [handleToEuc4, euc4ToEuc2Prod_euc2ProdToEuc4] using (by nlinarith [hp', hε0 j, hδ0 j] : _ ≤ _),
          by simpa [handleToEuc4, euc4ToEuc2Prod_euc2ProdToEuc4] using mem_closedBall_zero_iff.mp p.2.2⟩
      refine ⟨⟨handleToEuc4 p, hCol_sub_base j hp_col, rfl⟩, ?_⟩
      let θ : Euc 2 := (δ j)⁻¹ • ((p.1 : Euc 2) - u j)
      have hθ : ‖θ‖ = 1 := by
        dsimp [θ]; rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (hδ0 j).le), hp, inv_mul_cancel₀ (hδ0 j).ne']
      let q : attachingRegion := ⟨(⟨θ, mem_closedBall_zero_iff.mpr hθ.le⟩, p.2), mem_sphere_zero_iff_norm.mpr hθ⟩
      have hp_eq : u j + δ j • q.1.1.1 = p.1.1 := by
        simp [q, θ, smul_smul, mul_inv_cancel₀ (hδ0 j).ne']
      have hsg := hSeam_glue j q
      have hh_eq : handleToEuc4 (⟨u j + δ j • q.1.1.1, hSeamPt_mem j q⟩, q.1.2) = handleToEuc4 p := by
        simp [handleToEuc4, hp_eq, q]
      rw [hh_eq] at hsg
      rw [hsg]
      exact ⟨_, ⟨((swarmNeckSeamParam true ⟨q.1.1.1, q.2⟩).1, q.1.2),
        ⟨(swarmNeckSeamParam true ⟨q.1.1.1, q.2⟩).2.ge, trivial⟩, rfl⟩, rfl⟩
  -- Step 3: Automatic `hseam_open` via `G_j` on an open band around `‖s‖ = 1`!
  have hSeam_open (j : Fin g) (p : StandardHandle)
      (hp_seam : ‖(p.1 : Euc 2) - u j‖ = δ j) (hp_v : (p.2 : Euc 2) ∈ OpenD2) :
      ∃ W : Set M, IsOpen W ∧ F' (handleToEuc4 p) ∈ W ∧
        W ⊆ F' '' (handleToEuc4 '' (handleInterior ∩ {q : StandardHandle | ∀ l : Fin g, δ l < ‖(q.1 : Euc 2) - u l‖})) ∪
          (torusF' j '' modelPuncturedTorus4DInt) ∪
          F' '' (handleToEuc4 '' ({q : StandardHandle | ‖(q.1 : Euc 2) - u j‖ = δ j} ∩
            {q : StandardHandle | (q.2 : Euc 2) ∈ OpenD2})) := by
    let η : ℝ := min (1 / 16) (ε j / 2)
    have hη0 : 0 < η := lt_min (by norm_num) (half_pos (hε0 j))
    let B : Set Euc4 := {s : Euc4 | 1 - η < ‖(euc4ToEuc2Prod s).1‖ ∧
      ‖(euc4ToEuc2Prod s).1‖ < 1 + η ∧ ‖(euc4ToEuc2Prod s).2‖ < 1}
    have hB_open : IsOpen B :=
      (isOpen_lt continuous_const euc4FstCLM.continuous.norm).inter
        ((isOpen_lt euc4FstCLM.continuous.norm continuous_const).inter
          (isOpen_lt euc4SndCLM.continuous.norm continuous_const))
    have hB_sub : B ⊆ W_j j := fun s hs =>
      (hG_props j).2.1 ⟨by linarith [hs.1, min_le_left (1 / 16 : ℝ) (ε j / 2)],
        by linarith [hs.2.1, min_le_right (1 / 16 : ℝ) (ε j / 2), hε0 j], hs.2.2.le⟩
    have hp_col : handleToEuc4 p ∈ colDom j := by
      refine ⟨by simpa [handleToEuc4, euc4ToEuc2Prod_euc2ProdToEuc4] using hp_seam.ge,
        by simpa [handleToEuc4, euc4ToEuc2Prod_euc2ProdToEuc4] using (by nlinarith [hp_seam, hε0 j, hδ0 j] : _ ≤ _),
        by simpa [handleToEuc4, euc4ToEuc2Prod_euc2ProdToEuc4] using mem_closedBall_zero_iff.mp p.2.2⟩
    have hpB : sub24_08B1_invAff (u j) (δ j) (handleToEuc4 p) ∈ B := by
      refine ⟨?_, ?_, by simpa [sub24_08B1_invAff, handleToEuc4, euc4ToEuc2Prod_euc2ProdToEuc4] using mem_ball_zero_iff.mp hp_v⟩
      · rw [sub24_08B1_invAff_norm (u j) (hδ0 j)]; simp only [handleToEuc4, euc4ToEuc2Prod_euc2ProdToEuc4, hp_seam,
          div_self (hδ0 j).ne']; linarith
      · rw [sub24_08B1_invAff_norm (u j) (hδ0 j)]; simp only [handleToEuc4, euc4ToEuc2Prod_euc2ProdToEuc4, hp_seam,
          div_self (hδ0 j).ne']; linarith
    refine ⟨G_j j '' B, isOpen_image_of_contMDiffOn_bijective_fderiv (hG_props j).1 (hG_props j).2.2.1
      (hG_props j).2.2.2.1 hB_open hB_sub,
      ⟨sub24_08B1_invAff (u j) (δ j) (handleToEuc4 p), hpB, ((hF'_eq_G_on_col j _ hp_col).1).symm⟩, ?_⟩
    rintro _ ⟨s, hs, rfl⟩
    set s1 := (euc4ToEuc2Prod s).1
    set s2 := (euc4ToEuc2Prod s).2
    rcases lt_trichotomy ‖s1‖ 1 with hlt | heq | hgt
    · left; right
      have hs0 : 0 < ‖s1‖ := by linarith [hs.1, min_le_left (1 / 16 : ℝ) (ε j / 2)]
      have hs2 : ‖s1‖ < 2 := by linarith
      let w := sub24_08A_revRad4D s
      have hw_norm : ‖(euc4ToEuc2Prod w).1‖ = 2 - ‖s1‖ := sub24_08A_revRad4D_norm hs0 hs2
      have hw_v : (euc4ToEuc2Prod w).2 = s2 := by simp [w, sub24_08A_revRad4D, euc4ToEuc2Prod_euc2ProdToEuc4, s2]
      have hwA : w ∈ cdx25B_annulus := ⟨by linarith, by linarith [hs.1, min_le_left (1 / 16 : ℝ) (ε j / 2)],
        by rw [hw_v]; exact hs.2.2.le⟩
      let q : Euc 2 := (1 / 4 : ℝ) • (euc4ToEuc2Prod w).1
      have hq_norm : ‖q‖ = (1 / 4 : ℝ) * (2 - ‖s1‖) := by simp [q, norm_smul, hw_norm]
      have hq_lo : 1 / 4 < ‖q‖ := by rw [hq_norm]; linarith
      have hq_hi : ‖q‖ ≤ 9 / 32 := by rw [hq_norm]; linarith [hs.1, min_le_left (1 / 16 : ℝ) (ε j / 2)]
      refine ⟨torusChordMap (euc2ProdToEuc4 (q, s2)),
        sub24_08B_torusChordMap_mem_int hq_lo (hq_hi.trans_lt (by norm_num)) hs.2.2, ?_⟩
      rw [hTor'_col j q s2 hq_lo.le hq_hi hs.2.2.le]
      have h4q : euc2ProdToEuc4 ((4 : ℝ) • q, s2) = w := by
        simp only [q, smul_smul]
        rw [show (4 : ℝ) * (1 / 4) = 1 by norm_num, one_smul, ← hw_v, euc2ProdToEuc4_euc4ToEuc2Prod]
      rw [h4q, (hA'_props j).1 w hwA, sub24_08A_revRad4D_invol hs0 hs2]
    · right
      let x : Euc 2 := u j + δ j • s1
      have hxu : ‖x - u j‖ = δ j := by simp [x, norm_smul, Real.norm_of_nonneg (hδ0 j).le, heq]
      have hx_lt1 : ‖x‖ < 1 := by
        calc ‖x‖ ≤ ‖u j‖ + ‖δ j • s1‖ := norm_add_le _ _
          _ = ‖u j‖ + δ j := by rw [norm_smul, Real.norm_of_nonneg (hδ0 j).le, heq, mul_one]
          _ < 1 := (hu_in j).trans hRsrc1
      let qH : StandardHandle := (⟨x, mem_closedBall_zero_iff.mpr hx_lt1.le⟩,
        ⟨s2, mem_closedBall_zero_iff.mpr hs.2.2.le⟩)
      have hq_col : handleToEuc4 qH ∈ colDom j := ⟨by simpa [handleToEuc4, euc4ToEuc2Prod_euc2ProdToEuc4] using hxu.ge,
        by simpa [handleToEuc4, euc4ToEuc2Prod_euc2ProdToEuc4] using (by nlinarith [hxu, hε0 j, hδ0 j] : _ ≤ _),
        by simpa [handleToEuc4, euc4ToEuc2Prod_euc2ProdToEuc4] using hs.2.2.le⟩
      have hinv_eq : sub24_08B1_invAff (u j) (δ j) (handleToEuc4 qH) = s := by
        simp only [sub24_08B1_invAff, handleToEuc4, qH, x, euc4ToEuc2Prod_euc2ProdToEuc4, add_sub_cancel_left,
          smul_smul, inv_mul_cancel₀ (hδ0 j).ne', one_smul]
        exact euc2ProdToEuc4_euc4ToEuc2Prod s
      refine ⟨handleToEuc4 qH, ⟨qH, ⟨hxu, mem_ball_zero_iff.mpr hs.2.2⟩, rfl⟩, ?_⟩
      rw [(hF'_eq_G_on_col j _ hq_col).1, hinv_eq]
    · left; left
      let x : Euc 2 := u j + δ j • s1
      have hxu : ‖x - u j‖ = δ j * ‖s1‖ := by simp [x, norm_smul, Real.norm_of_nonneg (hδ0 j).le]
      have hx_le_col : ‖x - u j‖ ≤ (1 + ε j) * δ j := by
        rw [hxu]; nlinarith [hs.2.1, min_le_right (1 / 16 : ℝ) (ε j / 2), hε0 j, hδ0 j]
      have hx_lt1 : ‖x‖ < 1 := by
        have htri := norm_add_le (x - u j) (u j); rw [sub_add_cancel] at htri
        linarith [hu_col_in j, hRsrc1]
      let qH : StandardHandle := (⟨x, mem_closedBall_zero_iff.mpr hx_lt1.le⟩,
        ⟨s2, mem_closedBall_zero_iff.mpr hs.2.2.le⟩)
      have hq_col : handleToEuc4 qH ∈ colDom j :=
        ⟨by simpa [handleToEuc4, euc4ToEuc2Prod_euc2ProdToEuc4, hxu] using (by nlinarith [hδ0 j, hgt] : δ j ≤ _),
         by simpa [handleToEuc4, euc4ToEuc2Prod_euc2ProdToEuc4] using hx_le_col,
         by simpa [handleToEuc4, euc4ToEuc2Prod_euc2ProdToEuc4] using hs.2.2.le⟩
      have hinv_eq : sub24_08B1_invAff (u j) (δ j) (handleToEuc4 qH) = s := by
        simp only [sub24_08B1_invAff, handleToEuc4, qH, x, euc4ToEuc2Prod_euc2ProdToEuc4, add_sub_cancel_left,
          smul_smul, inv_mul_cancel₀ (hδ0 j).ne', one_smul]
        exact euc2ProdToEuc4_euc4ToEuc2Prod s
      refine ⟨handleToEuc4 qH, ⟨qH, ⟨⟨mem_ball_zero_iff.mpr hx_lt1, mem_ball_zero_iff.mpr hs.2.2⟩, fun l => ?_⟩, rfl⟩, ?_⟩
      · by_cases hlj : l = j
        · subst hlj; change δ l < ‖x - u l‖; rw [hxu]; nlinarith [hδ0 l, hgt]
        · have hgap : (1 + ε l) * δ l + (1 + ε j) * δ j < ‖u l - u j‖ := hu_col_disj hlj
          have htri := norm_sub_le_norm_sub_add_norm_sub (u l) x (u j)
          rw [norm_sub_rev (u l) x] at htri
          change δ l < ‖x - u l‖; nlinarith [hgap, hx_le_col, hε0 l, hδ0 l]
      · rw [(hF'_eq_G_on_col j _ hq_col).1, hinv_eq]
  -- Step 4: Assemble literal `SmoothModelSurfaceStage4D b` via compiled `Sub24_07B`.
  have hF'_b (p : attachingRegion) : F' (handleToEuc4 p.1) = b.map p := by
    rw [hF'_eq_out_le (handleToEuc4 p.1) fun j => ?_, hF_b p]
    have htri := norm_add_le ((p.1.1 : Euc 2) - u j) (u j); rw [sub_add_cancel] at htri
    have hp1 : ‖(p.1.1 : Euc 2)‖ = 1 := mem_sphere_zero_iff_norm.mp p.2
    simp only [handleToEuc4, euc4ToEuc2Prod_euc2ProdToEuc4]
    nlinarith [hu_col_in j, hRsrc1, hε0 j, hδ0 j]
  obtain ⟨S, hG, ψ, hψ_fix, hψ_outer, hψ_map, hS_base, hS_tor, hS_thick, _, _⟩ :=
    sub24_07B_ofMultiPuncturedBase_outerAnnulus hg hRsrc0 hRsrc1 hRout_gt hRout1
      u δ hδ0 hu_in hu_disj F' UF' hUF'_open hF'_cd hF'_bij hF'_dom hF'_inj
      (hF_K.mono_left hF'_img_sub) hF'_b torusF' U_T' hUT'_open hTor'_cd hTor'_bij
      hTor'_dom hTor'_inj (fun j₁ j₂ hne => (hArm_pw hne).mono (hTor'_img_arm j₁) (hTor'_img_arm j₂))
      (fun j => (hArm_K j).mono_left (hTor'_img_arm j)) (fun _ => swarmNeckSeamParam true)
      hSeam_glue hBase_inter_torus hSeam_open
  refine ⟨S, hG, ψ, hψ_fix, hψ_outer, hψ_map, ?_, ?_, ?_, ?_, ?_⟩
  · intro z hge
    rw [hS_base z, hF'_eq_out_le _ fun j => by simpa [euc4ToEuc2Prod_euc2ProdToEuc4] using hge j]
  · intro j u' v hlo hhi
    rw [hS_base (euc2ProdToEuc4 (u', v.1)), euc4ToEuc2Prod_euc2ProdToEuc4]
    exact hF'_col_img j (euc2ProdToEuc4 (ψ.toEquiv u', v.1))
      ⟨by simpa [euc4ToEuc2Prod_euc2ProdToEuc4] using hlo,
       by simpa [euc4ToEuc2Prod_euc2ProdToEuc4] using hhi,
       by simpa [euc4ToEuc2Prod_euc2ProdToEuc4] using mem_closedBall_zero_iff.mp v.2⟩
  · intro j p; rw [hS_tor j]; exact hTor'_basis j p
  · intro j; rw [hS_tor j]; exact hTor'_img_arm j
  · rw [hS_thick]
    exact union_subset_union hF'_img_sub (iUnion_mono hTor'_img_arm)

/-- **Multi-Puncture Regular-Tube Absorption → Literal `CdxAstraV3BStagePaths S wall` (`Sub24V3BStageClearAt S R_out wall`)**:
Upgrades `sub24_08B_multiPuncture_tubes_to_surfaceStage` at any `R_out ∈ (1/4, 3/4]` to certify
BOTH `Sub24V3BStageClearAt S R_out wall` AND `CdxAstraV3B_01B4.CdxAstraV3BStagePaths S wall`. -/
theorem sub24_08B_multiPuncture_tubes_to_v3bStagePaths
    {K wall : Set M} {b : FramedDiskBoundary M K}
    {g : ℕ} (hg : 1 ≤ g)
    {R_src R_out : ℝ} (hRsrc0 : 0 < R_src) (hRsrc1 : R_src < 1)
    (hRout_gt : (1 / 4 : ℝ) < R_out) (hRout_le : R_out ≤ 3 / 4)
    (u : Fin g → Euc 2) (δ ε : Fin g → ℝ)
    (hδ0 : ∀ j, 0 < δ j) (hε0 : ∀ j, 0 < ε j) (hε_le : ∀ j, ε j ≤ 1 / 2)
    (hu_col_in : ∀ j, ‖u j‖ + (1 + ε j) * δ j < R_src)
    (hu_col_disj : Pairwise fun j₁ j₂ => (1 + ε j₁) * δ j₁ + (1 + ε j₂) * δ j₂ < ‖u j₁ - u j₂‖)
    (F : Euc4 → M) (UF : Set Euc4)
    (hUF_open : IsOpen UF)
    (hF_cd : ContMDiffOn (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ F UF)
    (hF_bij : ∀ x ∈ UF, Function.Bijective (fderiv ℝ (chartAt Euc4 (F x) ∘ F) x))
    (hF_dom : handleToEuc4 '' {p : StandardHandle | ∀ j : Fin g, δ j ≤ ‖(p.1 : Euc 2) - u j‖} ⊆ UF)
    (hF_inj : Set.InjOn F (handleToEuc4 '' {p : StandardHandle | ∀ j : Fin g, δ j ≤ ‖(p.1 : Euc 2) - u j‖}))
    (hF_K : Disjoint (F '' (handleToEuc4 '' {p : StandardHandle | ∀ j : Fin g, δ j ≤ ‖(p.1 : Euc 2) - u j‖})) K)
    (hF_b : ∀ p : attachingRegion, F (handleToEuc4 p.1) = b.map p)
    (A : Fin g → Cdx25B2RegularAnnulus M)
    (T_map : Fin g → Euc4 → M) (U_T : Fin g → Set Euc4)
    (hUT_open : ∀ j, IsOpen (U_T j))
    (hT_cd : ∀ j, ContMDiffOn (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ (T_map j) (U_T j))
    (hT_bij : ∀ j, ∀ x ∈ U_T j, Function.Bijective (fderiv ℝ (chartAt Euc4 (T_map j x) ∘ T_map j) x))
    (hT_dom : ∀ j, modelPuncturedTorus4D ⊆ U_T j)
    (hT_inj : ∀ j, Set.InjOn (T_map j) modelPuncturedTorus4D)
    (hRim_in : ∀ (j : Fin g) (q : attachingRegion),
      (A j).F (handleToEuc4 q.1) = F (euc2ProdToEuc4 (u j + δ j • q.1.1.1, q.1.2.1)))
    (hRim_out : ∀ (j : Fin g) (q : attachingRegion),
      (A j).F (euc2ProdToEuc4 ((3 / 2 : ℝ) • q.1.1.1, q.1.2.1)) =
        T_map j (torusChordMap (euc2ProdToEuc4 ((1 / 4 : ℝ) • q.1.1.1, q.1.2.1))))
    (V_in V_out : Fin g → Set M)
    (hVin_open : ∀ j, IsOpen (V_in j))
    (hVin_rim : ∀ (j : Fin g) (q : attachingRegion),
      F (euc2ProdToEuc4 (u j + δ j • q.1.1.1, q.1.2.1)) ∈ V_in j)
    (hVout_open : ∀ j, IsOpen (V_out j))
    (hVout_rim : ∀ (j : Fin g) (q : attachingRegion),
      T_map j (torusChordMap (euc2ProdToEuc4 ((1 / 4 : ℝ) • q.1.1.1, q.1.2.1))) ∈ V_out j)
    (hDisj_A_T : ∀ j, Disjoint ((A j).F '' cdx25B_openAnnulus ∪ V_in j) (T_map j '' modelPuncturedTorus4D))
    (hDisj_tube_base : ∀ j,
      Disjoint ((A j).F '' {z ∈ cdx25B_annulus | 1 < ‖(euc4ToEuc2Prod z).1‖} ∪ V_out j ∪
        T_map j '' modelPuncturedTorus4D)
        (F '' (handleToEuc4 '' {p : StandardHandle | ∀ l : Fin g, δ l ≤ ‖(p.1 : Euc 2) - u l‖})))
    (hArm_pw : Pairwise fun j₁ j₂ : Fin g =>
      Disjoint ((A j₁).F '' cdx25B_annulus ∪ V_in j₁ ∪ V_out j₁ ∪ T_map j₁ '' modelPuncturedTorus4D)
        ((A j₂).F '' cdx25B_annulus ∪ V_in j₂ ∪ V_out j₂ ∪ T_map j₂ '' modelPuncturedTorus4D))
    (hArm_K : ∀ j, Disjoint ((A j).F '' cdx25B_annulus ∪ V_in j ∪ V_out j ∪ T_map j '' modelPuncturedTorus4D) K)
    (hArm_wall : ∀ j, Disjoint ((A j).F '' cdx25B_annulus ∪ V_in j ∪ V_out j ∪ T_map j '' modelPuncturedTorus4D) wall)
    (hCol_wall : ∀ (j : Fin g) (u' : Euc 2) (v : ClosedD2),
      δ j ≤ ‖u' - u j‖ → ‖u' - u j‖ ≤ (1 + ε j) * δ j → F (euc2ProdToEuc4 (u', v.1)) ∉ wall)
    (hOuter_pre : ∀ (u' : Euc 2) (v : ClosedD2), R_src ≤ ‖u'‖ → ‖u'‖ < 1 →
      F (euc2ProdToEuc4 (u', v.1)) ∉ wall)
    (hFiber_pre : ∀ (u' : Euc 2), ‖u'‖ < 1 → (∀ j : Fin g, δ j ≤ ‖u' - u j‖) →
      ∀ v : ClosedD2, F (euc2ProdToEuc4 (u', v.1)) ∈ wall ↔ F (euc2ProdToEuc4 (u', 0)) ∈ wall)
    (hPath_pre : ∀ (u₀' u₁' : Euc 2), ‖u₀'‖ < 1 → ‖u₁'‖ < 1 →
      (∀ j : Fin g, δ j < ‖u₀' - u j‖) → (∀ j : Fin g, δ j < ‖u₁' - u j‖) →
      F (euc2ProdToEuc4 (u₀', 0)) ∉ wall → F (euc2ProdToEuc4 (u₁', 0)) ∉ wall →
      ∃ β : C(unitInterval, Euc 2), β 0 = u₀' ∧ β 1 = u₁' ∧
        ∀ s : unitInterval, ‖β s‖ < 1 ∧ (∀ j : Fin g, δ j < ‖β s - u j‖) ∧
          F (euc2ProdToEuc4 (β s, 0)) ∉ wall) :
    ∃ (S : SmoothModelSurfaceStage4D b) (hG : S.toThickened.genus = g),
      Sub24V3BStageClearAt S R_out wall ∧
      CdxAstraV3BStagePaths S wall ∧
      (∀ (j : Fin g) (p : attachingRegion),
        S.torusMap (j.cast hG.symm) (torusBasisAMap p) = T_map j (torusBasisAMap p) ∧
        S.torusMap (j.cast hG.symm) (torusBasisBMap p) = T_map j (torusBasisBMap p)) ∧
      S.toThickened.thickening ⊆
        F '' (handleToEuc4 '' {p : StandardHandle | ∀ j : Fin g, δ j ≤ ‖(p.1 : Euc 2) - u j‖}) ∪
          ⋃ j : Fin g, ((A j).F '' cdx25B_annulus ∪ V_in j ∪ V_out j ∪ T_map j '' modelPuncturedTorus4D) := by
  have hRout1 : R_out < 1 := hRout_le.trans_lt (by norm_num)
  obtain ⟨S, hG, ψ, hψ_fix, hψ_outer, hψ_map, hBase_out, hBase_col, hBasis, hTor_arm, hThick⟩ :=
    sub24_08B_multiPuncture_tubes_to_surfaceStage hg hRsrc0 hRsrc1 hRout_gt hRout1
      u δ ε hδ0 hε0 hε_le hu_col_in hu_col_disj F UF hUF_open hF_cd hF_bij hF_dom hF_inj hF_K hF_b
      A T_map U_T hUT_open hT_cd hT_bij hT_dom hT_inj hRim_in hRim_out V_in V_out
      hVin_open hVin_rim hVout_open hVout_rim hDisj_A_T hDisj_tube_base hArm_pw hArm_K
  let F_eff : Euc4 → M := fun z =>
    S.baseMap (euc2ProdToEuc4 (ψ.toEquiv.symm (euc4ToEuc2Prod z).1, (euc4ToEuc2Prod z).2))
  have hS_base_eff (z : Euc4) :
      S.baseMap z = F_eff (euc2ProdToEuc4 (ψ.toEquiv (euc4ToEuc2Prod z).1, (euc4ToEuc2Prod z).2)) := by
    simp only [F_eff, euc4ToEuc2Prod_euc2ProdToEuc4, Equiv.symm_apply_apply]
    exact congrArg S.baseMap (euc2ProdToEuc4_euc4ToEuc2Prod z).symm
  have hFeff_wall_iff (u' : Euc 2) (hpunc : ∀ j : Fin g, δ j ≤ ‖u' - u j‖) (v : ClosedD2) :
      F_eff (euc2ProdToEuc4 (u', v.1)) ∈ wall ↔ F (euc2ProdToEuc4 (u', v.1)) ∈ wall := by
    by_cases hex : ∃ j : Fin g, ‖u' - u j‖ ≤ (1 + ε j) * δ j
    · rcases hex with ⟨j, hj⟩
      have h1 : F_eff (euc2ProdToEuc4 (u', v.1)) ∉ wall := by
        have hm := hBase_col j (ψ.toEquiv.symm u') v (by simpa using hpunc j) (by simpa using hj)
        rcases hm with ⟨w, hw, hwEq⟩
        intro hmem
        dsimp only [F_eff] at hmem
        rw [euc4ToEuc2Prod_euc2ProdToEuc4] at hmem
        have hwv : w = euc2ProdToEuc4 ((euc4ToEuc2Prod w).1, (euc4ToEuc2Prod w).2) :=
          (euc2ProdToEuc4_euc4ToEuc2Prod w).symm
        rw [← hwEq, hwv] at hmem
        exact hCol_wall j (euc4ToEuc2Prod w).1 ⟨(euc4ToEuc2Prod w).2, mem_closedBall_zero_iff.mpr hw.2.2⟩
          hw.1 hw.2.1 hmem
      have h2 : F (euc2ProdToEuc4 (u', v.1)) ∉ wall := hCol_wall j u' v (hpunc j) hj
      exact ⟨fun h => (h1 h).elim, fun h => (h2 h).elim⟩
    · push Not at hex
      have hEq : F_eff (euc2ProdToEuc4 (u', v.1)) = F (euc2ProdToEuc4 (u', v.1)) := by
        dsimp only [F_eff]
        rw [euc4ToEuc2Prod_euc2ProdToEuc4, hBase_out]
        · simp [euc4ToEuc2Prod_euc2ProdToEuc4]
        · intro j; simp only [euc4ToEuc2Prod_euc2ProdToEuc4, Equiv.apply_symm_apply]
          nlinarith [hex j, hε0 j, hδ0 j]
      rw [hEq]
  have hClear : Sub24V3BStageClearAt S R_out wall := by
    refine sub24_07B_v3bStageClear_of_outerAnnulus hg hRsrc1 hRout1 u δ hδ0 F_eff
      (fun j => S.torusMap (j.cast hG.symm)) S hG ψ hψ_fix hψ_outer hψ_map hS_base_eff
      (fun _ => rfl) (fun j => (hArm_wall j).mono_left (hTor_arm j)) ?_ ?_ ?_
    · intro u' v hlo hhi
      have hpunc : ∀ j : Fin g, δ j ≤ ‖u' - u j‖ := fun j => by
        have htri := norm_add_le (u' - u j) (u j); rw [sub_add_cancel] at htri
        nlinarith [hu_col_in j, hε0 j, hδ0 j]
      rw [hFeff_wall_iff u' hpunc v]; exact hOuter_pre u' v hlo hhi
    · intro u' hu1 hpunc v
      let z0 : ClosedD2 := ⟨0, mem_closedBall_self zero_le_one⟩
      rw [hFeff_wall_iff u' hpunc v, show (0 : Euc 2) = z0.1 from rfl, hFeff_wall_iff u' hpunc z0]
      exact hFiber_pre u' hu1 hpunc v
    · intro u₀' u₁' h0 h1 hp0 hp1 hnw0 hnw1
      let z0 : ClosedD2 := ⟨0, mem_closedBall_self zero_le_one⟩
      have hnw0' : F (euc2ProdToEuc4 (u₀', 0)) ∉ wall :=
        fun h => hnw0 ((hFeff_wall_iff u₀' (fun j => (hp0 j).le) z0).mpr h)
      have hnw1' : F (euc2ProdToEuc4 (u₁', 0)) ∉ wall :=
        fun h => hnw1 ((hFeff_wall_iff u₁' (fun j => (hp1 j).le) z0).mpr h)
      obtain ⟨β, hβ0, hβ1, hβok⟩ := hPath_pre u₀' u₁' h0 h1 hp0 hp1 hnw0' hnw1'
      refine ⟨β, hβ0, hβ1, fun s => ⟨(hβok s).1, (hβok s).2.1, fun h =>
        (hβok s).2.2 ((hFeff_wall_iff (β s) (fun j => ((hβok s).2.1 j).le) z0).mp h)⟩⟩
  exact ⟨S, hG, hClear, swRootWire_stagePaths_of_sub24_07B hRout_le hClear, hBasis, hThick⟩

end MultiPunctureTubeStage

#print axioms sub24_08B_multiPuncture_tubes_to_surfaceStage
#print axioms sub24_08B_multiPuncture_tubes_to_v3bStagePaths

end Poincare4DModern.Core
