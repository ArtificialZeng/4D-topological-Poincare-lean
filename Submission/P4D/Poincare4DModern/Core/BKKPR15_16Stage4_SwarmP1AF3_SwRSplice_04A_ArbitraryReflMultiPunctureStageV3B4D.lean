/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_SwRSplice_02B_ArbitraryReflHandleSplice4D
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_Sub24_08B1_MultiPunctureBaseSeam4D
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_Sub24_07B_HalfIdMultiPuncture4D
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_SwRootWire_04_EnrichedV3BControlledSupplyToHP1A_4D
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_CdxSolUltra_04B_SimultaneousPositiveCapCoreClearance4D

set_option maxSynthPendingDepth 3

noncomputable section


/-!
# Arbitrary-Reflection `(b_q, b_w)` Multi-Puncture `V3B` Stage & Half-Branch Builder (`SwRSplice_04A`)
(`BKKPR15_16Stage4_SwarmP1AF3_SwRSplice_04A_ArbitraryReflMultiPunctureStageV3B4D`)

Compact (`≤20 KB`) upgrade of `Sub24_08B` + `Sub24_08C` to **arbitrary `(b_q, b_w : Bool)`**
reflections on **literal `d = 1 / 2`** donors via compiled `Sub24_08B1` + `SwRSplice_02B` +
`Sub24_07B` + `CdxSolUltra_04A`:

1. **`swRSplice04A_bw_multiPuncture_tubes_to_v3bStagePaths`**:
   Absorbs `g ≥ 1` regular arrival tubes `A j : Cdx25B2RegularAnnulus M` matching a punctured base
   `(F, UF)` at `s = 1` and literal `d = 1/2` donors `(T j).torusMap ∘ torusNormalScale (1/2)` with
   arbitrary `(b_q j, b_w j : Bool)` at `s = 3/2` into a literal `SmoothModelSurfaceStage4D b`
   carrying BOTH `Sub24V3BStageClearAt S R_out wall` and `CdxAstraV3BStagePaths S wall`, **ZERO
   `hseam_open` germ assumption**, and exact reframed basis curves
   `swRSpliceReflBoundary (sub25BInj_thinDonorBoundary (T j) (1/2) _) (b_w j)`.
2. **`swRSplice04A_bw_positiveBranch_halfBranch_of_baseAndTubes`**:
   Packages Theorem 1 + reframed top caps (`swRSpliceReflCap`) + automatic own-branch normal
   thinning via `CdxSolUltra_04A.cdxSolUltra_topCap_thin_clear_closed` (requiring ONLY **2D open-core**
   avoidance of the own punctured base and arrival tubes!) directly into a
   `CdxSolUltraHalfBranch (sep := sep) x` preserving the exact 2D top-cap cores for `CdxSolUltra_04B`.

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

section ArbitraryReflMultiPunctureStage

variable {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
  {r : M → HalfLine} {K : Set M} {ι : Type} {η_fill : ControlRadius}
  {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius (stage4TwoRoundEta_v4 η_fill)) K ι}
  {Qv : P1APreparedStage3Output_v5 (stage4TwoRoundEta_v4 η_fill) P}
  {hLift : SwarmCliffordModelLiftEq_v5 Qv}

private lemma swRSplice04A_torusChordMap_mem_int {q v : Euc 2}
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

/-- **Arbitrary-Reflection `(b_q, b_w)` Multi-Puncture Tube Absorption → Literal `SmoothModelSurfaceStage4D` & `CdxAstraV3BStagePaths`**:
Upgrades `Sub24_08B.sub24_08B_multiPuncture_tubes_to_v3bStagePaths` via `SwRSplice_02B` to arbitrary
`(b_q j, b_w j : Bool)` on literal `d = 1 / 2` donors `T j`, with **ZERO `hseam_open` germ assumption**
and exact reframed basis curves `swRSpliceReflBoundary (sub25BInj_thinDonorBoundary (T j) (1/2) _) (b_w j)`. -/
theorem swRSplice04A_bw_multiPuncture_tubes_to_v3bStagePaths
    {K_obs wall : Set M} {b : FramedDiskBoundary M K_obs}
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
    (hF_K : Disjoint (F '' (handleToEuc4 '' {p : StandardHandle | ∀ j : Fin g, δ j ≤ ‖(p.1 : Euc 2) - u j‖})) K_obs)
    (hF_b : ∀ p : attachingRegion, F (handleToEuc4 p.1) = b.map p)
    (l_d : Fin g → Qv.Q.S.κ) (sgn_d : Fin g → Bool) (α_d w_d : Fin g → ℝ)
    (hα_d : ∀ j, |α_d j| ≤ 1 / 16) (hw0_d : ∀ j, 0 < w_d j) (hw32_d : ∀ j, w_d j ≤ 1 / 32)
    (T : ∀ j : Fin g, SwarmV5.SwarmLiftedParallelTorus Qv (l_d j) (sgn_d j) (α_d j) (w_d j)
      (hα_d j) (hw0_d j) (hw32_d j))
    (b_q b_w : Fin g → Bool)
    (A : Fin g → Cdx25B2RegularAnnulus M)
    (hRim_in : ∀ (j : Fin g) (q : attachingRegion),
      (A j).F (handleToEuc4 q.1) = F (euc2ProdToEuc4 (u j + δ j • q.1.1.1, q.1.2.1)))
    (hRim_out : ∀ (j : Fin g) (q : attachingRegion),
      (A j).F (euc2ProdToEuc4 ((3 / 2 : ℝ) • q.1.1.1, q.1.2.1)) =
        (((T j).torusMap ∘ torusNormalScale (1 / 2)) ∘ torusChordMap)
          (euc2ProdToEuc4 ((1 / 4 : ℝ) • tgReflX2D (b_q j) q.1.1.1, tgReflX2D (b_w j) q.1.2.1)))
    (V_in V_out : Fin g → Set M)
    (hVin_open : ∀ j, IsOpen (V_in j))
    (hVin_rim : ∀ (j : Fin g) (q : attachingRegion),
      F (euc2ProdToEuc4 (u j + δ j • q.1.1.1, q.1.2.1)) ∈ V_in j)
    (hVout_open : ∀ j, IsOpen (V_out j))
    (hVout_rim : ∀ (j : Fin g) (q : attachingRegion),
      (((T j).torusMap ∘ torusNormalScale (1 / 2)) ∘ torusChordMap)
        (euc2ProdToEuc4 ((1 / 4 : ℝ) • q.1.1.1, q.1.2.1)) ∈ V_out j)
    (hDisj_A_T : ∀ j, Disjoint ((A j).F '' cdx25B_openAnnulus ∪ V_in j)
      (((T j).torusMap ∘ torusNormalScale (1 / 2)) '' modelPuncturedTorus4D))
    (hDisj_tube_base : ∀ j,
      Disjoint ((A j).F '' {z ∈ cdx25B_annulus | 1 < ‖(euc4ToEuc2Prod z).1‖} ∪ V_out j ∪
        (((T j).torusMap ∘ torusNormalScale (1 / 2)) '' modelPuncturedTorus4D))
        (F '' (handleToEuc4 '' {p : StandardHandle | ∀ l : Fin g, δ l ≤ ‖(p.1 : Euc 2) - u l‖})))
    (hArm_pw : Pairwise fun j₁ j₂ : Fin g =>
      Disjoint ((A j₁).F '' cdx25B_annulus ∪ V_in j₁ ∪ V_out j₁ ∪
          (((T j₁).torusMap ∘ torusNormalScale (1 / 2)) '' modelPuncturedTorus4D))
        ((A j₂).F '' cdx25B_annulus ∪ V_in j₂ ∪ V_out j₂ ∪
          (((T j₂).torusMap ∘ torusNormalScale (1 / 2)) '' modelPuncturedTorus4D)))
    (hArm_K : ∀ j, Disjoint ((A j).F '' cdx25B_annulus ∪ V_in j ∪ V_out j ∪
      (((T j).torusMap ∘ torusNormalScale (1 / 2)) '' modelPuncturedTorus4D)) K_obs)
    (hArm_wall : ∀ j, Disjoint ((A j).F '' cdx25B_annulus ∪ V_in j ∪ V_out j ∪
      (((T j).torusMap ∘ torusNormalScale (1 / 2)) '' modelPuncturedTorus4D)) wall)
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
        S.torusMap (j.cast hG.symm) (torusBasisAMap p) =
          ((T j).torusMap ∘ torusNormalScale (1 / 2)) (torusBasisAMap (swRSpliceReflAttach (b_w j) p)) ∧
        S.torusMap (j.cast hG.symm) (torusBasisBMap p) =
          ((T j).torusMap ∘ torusNormalScale (1 / 2)) (torusBasisBMap (swRSpliceReflAttach (b_w j) p))) ∧
      S.toThickened.thickening ⊆
        F '' (handleToEuc4 '' {p : StandardHandle | ∀ j : Fin g, δ j ≤ ‖(p.1 : Euc 2) - u j‖}) ∪
          ⋃ j : Fin g, ((A j).F '' cdx25B_annulus ∪ V_in j ∪ V_out j ∪
            (((T j).torusMap ∘ torusNormalScale (1 / 2)) '' modelPuncturedTorus4D)) := by
  classical
  have hRout1 : R_out < 1 := hRout_le.trans_lt (by norm_num)
  let baseDom : Set Euc4 := handleToEuc4 '' {p : StandardHandle | ∀ j : Fin g, δ j ≤ ‖(p.1 : Euc 2) - u j‖}
  let colDom (j : Fin g) : Set Euc4 :=
    {z : Euc4 | δ j ≤ ‖(euc4ToEuc2Prod z).1 - u j‖ ∧
      ‖(euc4ToEuc2Prod z).1 - u j‖ ≤ (1 + ε j) * δ j ∧ ‖(euc4ToEuc2Prod z).2‖ ≤ 1}
  let D_thin (j : Fin g) : Set M := ((T j).torusMap ∘ torusNormalScale (1 / 2)) '' modelPuncturedTorus4D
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
  -- Step 1: Smooth all `g` base puncture seams (`Sub24_08B1`).
  obtain ⟨F', UF', W_j, G_j, A'_j, V_in', hUF'_open, hF'_dom, hF'_cd, hF'_bij, hF'_inj, hF'_img_sub,
      hF'_eq_out_le, hF'_col_img, hF'_eq_G_on_col, hG_props, hA'_props, hVin'_props⟩ :=
    sub24_08B1_smooth_multiPuncture_base_seams hRsrc1 u δ ε hδ0 hε0 hε_le hu_col_in hu_col_disj
      F UF hUF_open hF_cd hF_bij hF_dom hF_inj A hRim_in V_in hVin_open hVin_rim
      (fun j => (hDisj_tube_base j).mono_left (subset_union_left.trans subset_union_left))
  -- Step 2: Absorb each `A'_j j` into `T j` at `d = 1/2` with arbitrary `(b_q j, b_w j)` (`SwRSplice_02B`)!
  have hStep2 (j : Fin g) :=
    swRSplice_glue_annulus_onto_thinDonor_torusMap_bw (T j)
      (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (1 / 2 : ℝ) ≤ 1)
      (b_q j) (b_w j) (A'_j j)
      (fun q => ((hA'_props j).2.2.1 q).trans (hRim_out j q))
      ((hDisj_A_T j).mono_left (((hA'_props j).2.2.2.2).trans (union_subset_union_right _ (hVin'_props j).2.1)))
      (hVout_open j) (hVout_rim j)
  choose torusF' U_T' hUT'_open hTor'_dom hTor'_cd hTor'_bij hTor'_inj hTor'_seam
    hTor'_inw hTor'_basA hTor'_basB hTor'_img hTor'_nonBdry using hStep2
  have hTor'_img_arm (j : Fin g) : torusF' j '' modelPuncturedTorus4D ⊆
      (A j).F '' cdx25B_annulus ∪ V_in j ∪ V_out j ∪ D_thin j := by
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
      torusF' j (torusThickMap (SwarmV5.swarmNeckSeamParam (b_q j) ⟨p.1.1.1, p.2⟩).1.1.1
        (SwarmV5.swarmNeckSeamParam (b_q j) ⟨p.1.1.1, p.2⟩).1.2.1 p.1.2.1) := by
    rw [← hTor'_seam j p, (hA'_props j).2.1 p]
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
      by_cases hwSeam : w ∈ (fun q : BoundaryS1 × BoundaryS1 × ClosedD2 =>
          torusThickMap q.1.1 q.2.1.1 q.2.2.1) '' {q | (q.1, q.2.1) ∈ torusPuncturedBdry}
      · rcases hwSeam with ⟨⟨θ, φ, v⟩, hbdry, rfl⟩
        let s : BoundaryS1 := (SwarmV5.swarmNeckSeamParam (b_q j)).symm ⟨(θ, φ), hbdry⟩
        let p_att : attachingRegion :=
          ⟨(⟨s.1, mem_closedBall_zero_iff.mpr (mem_sphere_zero_iff_norm.mp s.2).le⟩, v), s.2⟩
        have hsp := (SwarmV5.swarmNeckSeamParam (b_q j)).apply_symm_apply ⟨(θ, φ), hbdry⟩
        have h1 : (SwarmV5.swarmNeckSeamParam (b_q j) ⟨p_att.1.1.1, p_att.2⟩).1.1.1 = θ.1 :=
          congrArg (fun x : torusPuncturedBdry => x.1.1.1) hsp
        have h2 : (SwarmV5.swarmNeckSeamParam (b_q j) ⟨p_att.1.1.1, p_att.2⟩).1.2.1 = φ.1 :=
          congrArg (fun x : torusPuncturedBdry => x.1.2.1) hsp
        have hsg := hSeam_glue j p_att
        rw [h1, h2] at hsg
        refine ⟨_, ⟨(⟨u j + δ j • p_att.1.1.1, hSeamPt_mem j p_att⟩, p_att.1.2), ?_, rfl⟩, hsg.trans hwEq⟩
        change ‖u j + δ j • p_att.1.1.1 - u j‖ = δ j
        simp only [add_sub_cancel_left, norm_smul, Real.norm_of_nonneg (hδ0 j).le,
          mem_sphere_zero_iff_norm.mp p_att.2, mul_one]
      · exfalso
        rcases hTor'_nonBdry j ⟨w, ⟨hwM, hwSeam⟩, rfl⟩ with (⟨x, ⟨hxA, hx1⟩, hxEq⟩ | hVout) | hTm
        · by_cases hzCol : z ∈ colDom j
          · have hg := hF'_eq_G_on_col j z hzCol
            rw [(hA'_props j).1 x hxA] at hxEq
            have hn := sub24_08A_revRad4D_norm (z := x) (by linarith [hxA.1]) (by linarith [hxA.2.1])
            have hrev_in : 1 / 2 ≤ ‖(euc4ToEuc2Prod (sub24_08A_revRad4D x)).1‖ ∧
                ‖(euc4ToEuc2Prod (sub24_08A_revRad4D x)).1‖ ≤ 1 + ε j ∧
                ‖(euc4ToEuc2Prod (sub24_08A_revRad4D x)).2‖ ≤ 1 :=
              ⟨by linarith [hxA.2.1], by linarith [hxA.1, hε0 j],
                by simpa [sub24_08A_revRad4D, euc4ToEuc2Prod_euc2ProdToEuc4] using hxA.2.2⟩
            have hinvEq := (hG_props j).2.2.2.2 ⟨by linarith [hg.2.1], hg.2.2.1, hg.2.2.2⟩ hrev_in
              (hg.1.symm.trans (hwEq.symm.trans hxEq.symm))
            have hnorm := congrArg (fun a => ‖(euc4ToEuc2Prod a).1‖) hinvEq
            rw [hn] at hnorm; linarith [hg.2.1, hx1]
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
                have h1 := congrArg (fun a' => ‖(euc4ToEuc2Prod a').1 - u j‖) hw₂_eq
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
      rw [hh_eq] at hsg; rw [hsg]
      exact ⟨_, ⟨((SwarmV5.swarmNeckSeamParam (b_q j) ⟨q.1.1.1, q.2⟩).1, q.1.2),
        ⟨(SwarmV5.swarmNeckSeamParam (b_q j) ⟨q.1.1.1, q.2⟩).2.ge, trivial⟩, rfl⟩, rfl⟩
  -- Step 3: Automatic `hSeam_open` for arbitrary `(b_q j, b_w j)` via `G_j` + `SwRSplice_02B.hInward`!
  have hSeam_open (j : Fin g) (p : StandardHandle)
      (hp_seam : ‖(p.1 : Euc 2) - u j‖ = δ j) (hp_v : (p.2 : Euc 2) ∈ OpenD2) :
      ∃ W : Set M, IsOpen W ∧ F' (handleToEuc4 p) ∈ W ∧
        W ⊆ F' '' (handleToEuc4 '' (handleInterior ∩ {q : StandardHandle | ∀ l : Fin g, δ l < ‖(q.1 : Euc 2) - u l‖})) ∪
          (torusF' j '' modelPuncturedTorus4DInt) ∪
          F' '' (handleToEuc4 '' ({q : StandardHandle | ‖(q.1 : Euc 2) - u j‖ = δ j} ∩
            {q : StandardHandle | (q.2 : Euc 2) ∈ OpenD2})) := by
    obtain ⟨ε_in, hεin0, hεin64, hCol⟩ := hTor'_inw j
    let η : ℝ := min (min (1 / 16) (ε j / 2)) ε_in
    have hη0 : 0 < η := lt_min (lt_min (by norm_num) (half_pos (hε0 j))) hεin0
    have hη16 : η ≤ 1 / 16 := (min_le_left _ _).trans (min_le_left _ _)
    have hηε : η ≤ ε j / 2 := (min_le_left _ _).trans (min_le_right _ _)
    have hηin : η ≤ ε_in := min_le_right _ _
    let B : Set Euc4 := {s : Euc4 | 1 - η < ‖(euc4ToEuc2Prod s).1‖ ∧
      ‖(euc4ToEuc2Prod s).1‖ < 1 + η ∧ ‖(euc4ToEuc2Prod s).2‖ < 1}
    have hB_open : IsOpen B :=
      (isOpen_lt continuous_const euc4FstCLM.continuous.norm).inter
        ((isOpen_lt euc4FstCLM.continuous.norm continuous_const).inter
          (isOpen_lt euc4SndCLM.continuous.norm continuous_const))
    have hB_sub : B ⊆ W_j j := fun s hs =>
      (hG_props j).2.1 ⟨by linarith [hs.1], by linarith [hs.2.1, hε0 j], hs.2.2.le⟩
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
    set s1 := (euc4ToEuc2Prod s).1; set s2 := (euc4ToEuc2Prod s).2
    rcases lt_trichotomy ‖s1‖ 1 with hlt | heq | hgt
    · left; right
      have hs0 : 0 < ‖s1‖ := by linarith [hs.1]
      have hs2 : ‖s1‖ < 2 := by linarith
      let w := sub24_08A_revRad4D s
      have hw_norm : ‖(euc4ToEuc2Prod w).1‖ = 2 - ‖s1‖ := sub24_08A_revRad4D_norm hs0 hs2
      have hw_v : (euc4ToEuc2Prod w).2 = s2 := by simp [w, sub24_08A_revRad4D, euc4ToEuc2Prod_euc2ProdToEuc4, s2]
      have hwA : w ∈ cdx25B_annulus := ⟨by linarith, by linarith [hs.1], by rw [hw_v]; exact hs.2.2.le⟩
      have hw1_pos : 0 < ‖(euc4ToEuc2Prod w).1‖ := by linarith [hw_norm]
      let q : Euc 2 := (((‖(euc4ToEuc2Prod w).1‖ - 1 / 2) / 2) * ‖(euc4ToEuc2Prod w).1‖⁻¹) •
        tgReflX2D (b_q j) (euc4ToEuc2Prod w).1
      have hq_norm : ‖q‖ = (‖(euc4ToEuc2Prod w).1‖ - 1 / 2) / 2 := by
        dsimp only [q]
        rw [norm_smul, tgReflX2D_norm, Real.norm_of_nonneg (mul_nonneg (by linarith [hw_norm]) (inv_nonneg.mpr hw1_pos.le)),
          mul_assoc, inv_mul_cancel₀ hw1_pos.ne', mul_one]
      have hq_lo : 1 / 4 < ‖q‖ := by rw [hq_norm, hw_norm]; linarith
      have hq_hi : ‖q‖ < 1 / 4 + ε_in := by rw [hq_norm, hw_norm]; linarith [hs.1]
      have hq_pos : 0 < ‖q‖ := by linarith
      have hq_rec : euc2ProdToEuc4 (((2 * ‖q‖ + 1 / 2) * ‖q‖⁻¹) • tgReflX2D (b_q j) q, s2) = w := by
        have h1 : ((2 * ‖q‖ + 1 / 2) * ‖q‖⁻¹) • tgReflX2D (b_q j) q = (euc4ToEuc2Prod w).1 := by
          dsimp only [q]
          rw [map_smul, tgReflX2D_invol, smul_smul, hq_norm]
          have hnz1 : (‖(euc4ToEuc2Prod w).1‖ - 1 / 2) / 2 ≠ 0 := by linarith [hw_norm]
          have hcoeff : (2 * ((‖(euc4ToEuc2Prod w).1‖ - 1 / 2) / 2) + 1 / 2) *
              ((‖(euc4ToEuc2Prod w).1‖ - 1 / 2) / 2)⁻¹ *
              ((‖(euc4ToEuc2Prod w).1‖ - 1 / 2) / 2 * ‖(euc4ToEuc2Prod w).1‖⁻¹) = 1 := by
            rw [show 2 * ((‖(euc4ToEuc2Prod w).1‖ - 1 / 2) / 2) + 1 / 2 = ‖(euc4ToEuc2Prod w).1‖ by ring,
              mul_assoc, inv_mul_cancel_left₀ hnz1, mul_inv_cancel₀ hw1_pos.ne']
          rw [hcoeff, one_smul]
        rw [h1, ← hw_v, euc2ProdToEuc4_euc4ToEuc2Prod]
      refine ⟨torusChordMap (euc2ProdToEuc4 (q, s2)),
        swRSplice04A_torusChordMap_mem_int hq_lo (by linarith) hs.2.2, ?_⟩
      rw [(hCol q s2 (by linarith) hq_hi hs.2.2 (hq_rec.symm ▸ (A'_j j).hSub hwA)).2, hq_rec,
        (hA'_props j).1 w hwA, sub24_08A_revRad4D_invol hs0 hs2]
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
      have hx_le_col : ‖x - u j‖ ≤ (1 + ε j) * δ j := by rw [hxu]; nlinarith [hs.2.1, hε0 j, hδ0 j]
      have hx_lt1 : ‖x‖ < 1 := by
        have htri := norm_add_le (x - u j) (u j); rw [sub_add_cancel] at htri; linarith [hu_col_in j, hRsrc1]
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
  -- Step 4: Assemble `SmoothModelSurfaceStage4D b` + `Sub24V3BStageClearAt` + `CdxAstraV3BStagePaths` (`Sub24_07B`).
  have hF'_b (p : attachingRegion) : F' (handleToEuc4 p.1) = b.map p := by
    rw [hF'_eq_out_le (handleToEuc4 p.1) fun j => ?_, hF_b p]
    have htri := norm_add_le ((p.1.1 : Euc 2) - u j) (u j); rw [sub_add_cancel] at htri
    have hp1 : ‖(p.1.1 : Euc 2)‖ = 1 := mem_sphere_zero_iff_norm.mp p.2
    simp only [handleToEuc4, euc4ToEuc2Prod_euc2ProdToEuc4]; nlinarith [hu_col_in j, hRsrc1, hε0 j, hδ0 j]
  obtain ⟨S, hG, ψ, hψ_fix, hψ_outer, hψ_map, hS_base, hS_tor, hS_thick, _, _⟩ :=
    sub24_07B_ofMultiPuncturedBase_outerAnnulus hg hRsrc0 hRsrc1 hRout_gt hRout1
      u δ hδ0 hu_in hu_disj F' UF' hUF'_open hF'_cd hF'_bij hF'_dom hF'_inj
      (hF_K.mono_left hF'_img_sub) hF'_b torusF' U_T' hUT'_open hTor'_cd hTor'_bij
      hTor'_dom hTor'_inj (fun j₁ j₂ hne => (hArm_pw hne).mono (hTor'_img_arm j₁) (hTor'_img_arm j₂))
      (fun j => (hArm_K j).mono_left (hTor'_img_arm j)) (fun j => SwarmV5.swarmNeckSeamParam (b_q j))
      hSeam_glue hBase_inter_torus hSeam_open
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
        have hm := hF'_col_img j (euc2ProdToEuc4 (u', v.1))
          ⟨by simpa [euc4ToEuc2Prod_euc2ProdToEuc4] using hpunc j,
           by simpa [euc4ToEuc2Prod_euc2ProdToEuc4] using hj,
           by simpa [euc4ToEuc2Prod_euc2ProdToEuc4] using mem_closedBall_zero_iff.mp v.2⟩
        rcases hm with ⟨w, hw, hwEq⟩
        intro hmem
        have hFeq : F_eff (euc2ProdToEuc4 (u', v.1)) = F' (euc2ProdToEuc4 (u', v.1)) := by
          dsimp only [F_eff]; rw [euc4ToEuc2Prod_euc2ProdToEuc4, hS_base]
          simp [euc4ToEuc2Prod_euc2ProdToEuc4]
        rw [hFeq, ← hwEq, ← euc2ProdToEuc4_euc4ToEuc2Prod w] at hmem
        exact hCol_wall j (euc4ToEuc2Prod w).1 ⟨(euc4ToEuc2Prod w).2, mem_closedBall_zero_iff.mpr hw.2.2⟩
          hw.1 hw.2.1 hmem
      exact ⟨fun h => (h1 h).elim, fun h => (hCol_wall j u' v (hpunc j) hj h).elim⟩
    · push Not at hex
      have hEq : F_eff (euc2ProdToEuc4 (u', v.1)) = F (euc2ProdToEuc4 (u', v.1)) := by
        dsimp only [F_eff]; rw [euc4ToEuc2Prod_euc2ProdToEuc4, hS_base, hF'_eq_out_le]
        · simp [euc4ToEuc2Prod_euc2ProdToEuc4]
        · intro j; simp only [euc4ToEuc2Prod_euc2ProdToEuc4, Equiv.apply_symm_apply]
          nlinarith [hex j, hε0 j, hδ0 j]
      rw [hEq]
  have hClear : Sub24V3BStageClearAt S R_out wall := by
    refine sub24_07B_v3bStageClear_of_outerAnnulus hg hRsrc1 hRout1 u δ hδ0 F_eff
      (fun j => S.torusMap (j.cast hG.symm)) S hG ψ hψ_fix hψ_outer hψ_map hS_base_eff
      (fun _ => rfl) (fun j => (hArm_wall j).mono_left (hS_tor j ▸ hTor'_img_arm j)) ?_ ?_ ?_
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
  refine ⟨S, hG, hClear, swRootWire_stagePaths_of_sub24_07B hRout_le hClear,
    fun j p => ⟨by rw [hS_tor j]; exact hTor'_basA j p, by rw [hS_tor j]; exact hTor'_basB j p⟩, ?_⟩
  rw [hS_thick]; exact union_subset_union hF'_img_sub (iUnion_mono hTor'_img_arm)

private lemma swRSplice04A_topCapGood_castBoundary
    {oc : Sub24OutwardCaps Qv hLift} {S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift}
    {sep : Extra05Round1SeparatedCapsV2 η_fill Qv hLift oc S1}
    {b₁ b₂ : FramedDiskBoundary M (stage3WhitneyObstacle P Qv.Q.S.F')}
    (h : b₁ = b₂) (C : SmoothCap4D b₁) :
    CdxUltra25TopCapGood (sep := sep) (SwarmV5.swarmGuideCapCastBoundary h C) ↔
      CdxUltra25TopCapGood (sep := sep) C := by
  subst h; exact Iff.rfl

private lemma swRSplice04A_doublePoints_castBoundary
    {b₁ b₂ : FramedDiskBoundary M (stage3WhitneyObstacle P Qv.Q.S.F')}
    (h : b₁ = b₂) (C : SmoothCap4D b₁) :
    (SwarmV5.swarmGuideCapCastBoundary h C).disc.doublePoints = C.disc.doublePoints := by
  subst h; rfl

/-- **Single Positive-Branch Arbitrary-Reflection `(b_q, b_w)` Half-Branch Closure with Automatic
Own-Branch Open-Core Top-Cap Thinning (`swRSplice04A_bw_positiveBranch_halfBranch_of_baseAndTubes`)**:
Requires ONLY **2D open-core** top-cap avoidance of the own punctured base and arrival tubes
(automatically thinned via `CdxSolUltra_04A.cdxSolUltra_topCap_thin_clear_closed`), and outputs
a `CdxSolUltraHalfBranch (sep := sep) x` preserving the exact 2D top-cap cores for `CdxSolUltra_04B`! -/
theorem swRSplice04A_bw_positiveBranch_halfBranch_of_baseAndTubes
    {oc : Sub24OutwardCaps Qv hLift}
    {S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift}
    {sep : Extra05Round1SeparatedCapsV2 η_fill Qv hLift oc S1}
    (x : SwarmV5.SwarmOblig2BParBranchIdx S1 sep.hG_eq)
    (C : SmoothCap4D (extra05E_sub25_parBdry x)) {g : ℕ} (hg : 1 ≤ g)
    {R_src : ℝ} (hRsrc0 : 0 < R_src) (hRsrc1 : R_src < 1)
    (u : Fin g → Euc 2) (δ ε : Fin g → ℝ)
    (hδ0 : ∀ j, 0 < δ j) (hε0 : ∀ j, 0 < ε j) (hε_le : ∀ j, ε j ≤ 1 / 2)
    (hu_col_in : ∀ j, ‖u j‖ + (1 + ε j) * δ j < R_src)
    (hu_col_disj : Pairwise fun j₁ j₂ => (1 + ε j₁) * δ j₁ + (1 + ε j₂) * δ j₂ < ‖u j₁ - u j₂‖)
    (hC_inj : Set.InjOn C.disc.extMap
      (handleToEuc4 '' {p : StandardHandle | ∀ j : Fin g, δ j ≤ ‖(p.1 : Euc 2) - u j‖}))
    (hC_punc_lower : Disjoint
      (C.disc.framing '' {p : StandardHandle | (p.1 : Euc 2) ∈ OpenD2 ∧ ∀ j : Fin g, δ j ≤ ‖(p.1 : Euc 2) - u j‖})
      (S1.T x.1).stage.toThickened.thickening)
    (hCol_wall : ∀ (j : Fin g) (u' : Euc 2) (v : ClosedD2),
      δ j ≤ ‖u' - u j‖ → ‖u' - u j‖ ≤ (1 + ε j) * δ j →
      C.disc.extMap (euc2ProdToEuc4 (u', v.1)) ∉ v6StepDKbB Qv)
    (hOuter_pre : ∀ (u' : Euc 2) (v : ClosedD2), R_src ≤ ‖u'‖ → ‖u'‖ < 1 →
      C.disc.extMap (euc2ProdToEuc4 (u', v.1)) ∉ v6StepDKbB Qv)
    (hFiber_pre : ∀ (u' : Euc 2), ‖u'‖ < 1 → (∀ j : Fin g, δ j ≤ ‖u' - u j‖) →
      ∀ v : ClosedD2, C.disc.extMap (euc2ProdToEuc4 (u', v.1)) ∈ v6StepDKbB Qv ↔
        C.disc.extMap (euc2ProdToEuc4 (u', 0)) ∈ v6StepDKbB Qv)
    (hPath_pre : ∀ (u₀' u₁' : Euc 2), ‖u₀'‖ < 1 → ‖u₁'‖ < 1 →
      (∀ j : Fin g, δ j < ‖u₀' - u j‖) → (∀ j : Fin g, δ j < ‖u₁' - u j‖) →
      C.disc.extMap (euc2ProdToEuc4 (u₀', 0)) ∉ v6StepDKbB Qv →
      C.disc.extMap (euc2ProdToEuc4 (u₁', 0)) ∉ v6StepDKbB Qv →
      ∃ β : C(unitInterval, Euc 2), β 0 = u₀' ∧ β 1 = u₁' ∧
        ∀ s : unitInterval, ‖β s‖ < 1 ∧ (∀ j : Fin g, δ j < ‖β s - u j‖) ∧
          C.disc.extMap (euc2ProdToEuc4 (β s, 0)) ∉ v6StepDKbB Qv)
    (l_d : Fin g → Qv.Q.S.κ) (sgn_d : Fin g → Bool) (α_d w_d : Fin g → ℝ)
    (hα_d : ∀ j, |α_d j| ≤ 1 / 16) (hw0_d : ∀ j, 0 < w_d j) (hw32_d : ∀ j, w_d j ≤ 1 / 32)
    (T : ∀ j : Fin g, SwarmV5.SwarmLiftedParallelTorus Qv (l_d j) (sgn_d j) (α_d j) (w_d j)
      (hα_d j) (hw0_d j) (hw32_d j))
    (b_q b_w : Fin g → Bool)
    (A : Fin g → Cdx25B2RegularAnnulus M)
    (hRim_in : ∀ (j : Fin g) (q : attachingRegion),
      (A j).F (handleToEuc4 q.1) = C.disc.extMap (euc2ProdToEuc4 (u j + δ j • q.1.1.1, q.1.2.1)))
    (hRim_out : ∀ (j : Fin g) (q : attachingRegion),
      (A j).F (euc2ProdToEuc4 ((3 / 2 : ℝ) • q.1.1.1, q.1.2.1)) =
        (((T j).torusMap ∘ torusNormalScale (1 / 2)) ∘ torusChordMap)
          (euc2ProdToEuc4 ((1 / 4 : ℝ) • tgReflX2D (b_q j) q.1.1.1, tgReflX2D (b_w j) q.1.2.1)))
    (V_in V_out : Fin g → Set M)
    (hVin_open : ∀ j, IsOpen (V_in j))
    (hVin_rim : ∀ (j : Fin g) (q : attachingRegion),
      C.disc.extMap (euc2ProdToEuc4 (u j + δ j • q.1.1.1, q.1.2.1)) ∈ V_in j)
    (hVout_open : ∀ j, IsOpen (V_out j))
    (hVout_rim : ∀ (j : Fin g) (q : attachingRegion),
      (((T j).torusMap ∘ torusNormalScale (1 / 2)) ∘ torusChordMap)
        (euc2ProdToEuc4 ((1 / 4 : ℝ) • q.1.1.1, q.1.2.1)) ∈ V_out j)
    (hDisj_A_T : ∀ j, Disjoint ((A j).F '' cdx25B_openAnnulus ∪ V_in j)
      (((T j).torusMap ∘ torusNormalScale (1 / 2)) '' modelPuncturedTorus4D))
    (hDisj_tube_base : ∀ j,
      Disjoint ((A j).F '' {z ∈ cdx25B_annulus | 1 < ‖(euc4ToEuc2Prod z).1‖} ∪ V_out j ∪
        (((T j).torusMap ∘ torusNormalScale (1 / 2)) '' modelPuncturedTorus4D))
        (C.disc.framing '' {p : StandardHandle | ∀ l : Fin g, δ l ≤ ‖(p.1 : Euc 2) - u l‖}))
    (hArm_pw : Pairwise fun j₁ j₂ : Fin g =>
      Disjoint ((A j₁).F '' cdx25B_annulus ∪ V_in j₁ ∪ V_out j₁ ∪
          (((T j₁).torusMap ∘ torusNormalScale (1 / 2)) '' modelPuncturedTorus4D))
        ((A j₂).F '' cdx25B_annulus ∪ V_in j₂ ∪ V_out j₂ ∪
          (((T j₂).torusMap ∘ torusNormalScale (1 / 2)) '' modelPuncturedTorus4D)))
    (hArm_K : ∀ j, Disjoint ((A j).F '' cdx25B_annulus ∪ V_in j ∪ V_out j ∪
      (((T j).torusMap ∘ torusNormalScale (1 / 2)) '' modelPuncturedTorus4D))
      (stage3WhitneyObstacle P Qv.Q.S.F'))
    (hArm_wall : ∀ j, Disjoint ((A j).F '' cdx25B_annulus ∪ V_in j ∪ V_out j ∪
      (((T j).torusMap ∘ torusNormalScale (1 / 2)) '' modelPuncturedTorus4D)) (v6StepDKbB Qv))
    (hArm_ownS1 : ∀ j, Disjoint ((A j).F '' cdx25B_annulus ∪ V_in j ∪ V_out j ∪
      (((T j).torusMap ∘ torusNormalScale (1 / 2)) '' modelPuncturedTorus4D))
      (S1.T x.1).stage.toThickened.thickening)
    (CA_ext : ∀ j : Fin g, SmoothCap4D (sub25BInj_thinDonorBoundary (T j)
      (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (1 / 2 : ℝ) < 1) false))
    (CB_ext : ∀ j : Fin g, SmoothCap4D (sub25BInj_thinDonorBoundary (T j)
      (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (1 / 2 : ℝ) < 1) true))
    (hCA_fin : ∀ j, (CA_ext j).disc.doublePoints.Finite)
    (hCB_fin : ∀ j, (CB_ext j).disc.doublePoints.Finite)
    (hCA_good : ∀ j, CdxUltra25TopCapGood (sep := sep) (CA_ext j))
    (hCB_good : ∀ j, CdxUltra25TopCapGood (sep := sep) (CB_ext j))
    (hTop_open_disj_D : ∀ j l : Fin g,
      Disjoint ((CA_ext j).disc.framing '' {p : StandardHandle | (p.1 : Euc 2) ∈ OpenD2} ∪
        (CB_ext j).disc.framing '' {p : StandardHandle | (p.1 : Euc 2) ∈ OpenD2})
        (((T l).torusMap ∘ torusNormalScale (1 / 2)) '' modelPuncturedTorus4D))
    (hTop_core_disj_baseAndTubes : ∀ j : Fin g,
      Disjoint ((CA_ext j).disc.core '' {u : ClosedD2 | (u : Euc 2) ∈ OpenD2} ∪
        (CB_ext j).disc.core '' {u : ClosedD2 | (u : Euc 2) ∈ OpenD2})
        (C.disc.framing '' {p : StandardHandle | ∀ l : Fin g, δ l ≤ ‖(p.1 : Euc 2) - u l‖} ∪
          ⋃ l : Fin g, (A l).F '' cdx25B_annulus))
    (hBody_small : HasControlDiameter r (extra05E_r1BodyRadius η_fill)
      (C.disc.framing '' {p : StandardHandle | ∀ j : Fin g, δ j ≤ ‖(p.1 : Euc 2) - u j‖} ∪
        ⋃ j : Fin g, ((A j).F '' cdx25B_annulus ∪ V_in j ∪ V_out j ∪
          (((T j).torusMap ∘ torusNormalScale (1 / 2)) '' modelPuncturedTorus4D))))
    (hBody_forS1 : ∀ l : Qv.Q.S.κ, x.1 ≠ l →
      Disjoint (C.disc.framing '' {p : StandardHandle | ∀ j : Fin g, δ j ≤ ‖(p.1 : Euc 2) - u j‖} ∪
        ⋃ j : Fin g, ((A j).F '' cdx25B_annulus ∪ V_in j ∪ V_out j ∪
          (((T j).torusMap ∘ torusNormalScale (1 / 2)) '' modelPuncturedTorus4D)))
        (S1.T l).stage.toThickened.thickening)
    (hBody_locFill : Disjoint
      (C.disc.framing '' {p : StandardHandle | ∀ j : Fin g, δ j ≤ ‖(p.1 : Euc 2) - u j‖} ∪
        ⋃ j : Fin g, ((A j).F '' cdx25B_annulus ∪ V_in j ∪ V_out j ∪
          (((T j).torusMap ∘ torusNormalScale (1 / 2)) '' modelPuncturedTorus4D)))
      (s2bLocalFillGropeUnion S1))
    (hBody_ownCol : Disjoint
      (C.disc.framing '' {p : StandardHandle | ∀ j : Fin g, δ j ≤ ‖(p.1 : Euc 2) - u j‖} ∪
        ⋃ j : Fin g, ((A j).F '' cdx25B_annulus ∪ V_in j ∪ V_out j ∪
          (((T j).torusMap ∘ torusNormalScale (1 / 2)) '' modelPuncturedTorus4D)))
      ((Qv.Q.S.outerCollar x.1).collarMap '' outerCollarClosedHalf))
    (hBody_forCol : ∀ l : Qv.Q.S.κ, x.1 ≠ l →
      Disjoint (C.disc.framing '' {p : StandardHandle | ∀ j : Fin g, δ j ≤ ‖(p.1 : Euc 2) - u j‖} ∪
        ⋃ j : Fin g, ((A j).F '' cdx25B_annulus ∪ V_in j ∪ V_out j ∪
          (((T j).torusMap ∘ torusNormalScale (1 / 2)) '' modelPuncturedTorus4D)))
        (Set.range (Qv.Q.S.outerCollar l).collarMap))
    (hBody_exact : ∀ m' : Qv.Q.S.κ,
      Disjoint (C.disc.framing '' {p : StandardHandle | ∀ j : Fin g, δ j ≤ ‖(p.1 : Euc 2) - u j‖} ∪
        ⋃ j : Fin g, ((A j).F '' cdx25B_annulus ∪ V_in j ∪ V_out j ∪
          (((T j).torusMap ∘ torusNormalScale (1 / 2)) '' modelPuncturedTorus4D)))
        (SwarmV5.swarmRound2ExactDualCore Qv m' (sep.M_B1 m')))
    (hBody_cres : ∀ m' : Qv.Q.S.κ,
      Disjoint (C.disc.framing '' {p : StandardHandle | ∀ j : Fin g, δ j ≤ ‖(p.1 : Euc 2) - u j‖} ∪
        ⋃ j : Fin g, ((A j).F '' cdx25B_annulus ∪ V_in j ∪ V_out j ∪
          (((T j).torusMap ∘ torusNormalScale (1 / 2)) '' modelPuncturedTorus4D)))
        ((Qv.Q.cornerChart m').chart.scaledEmbed '' v0ModelArchedCrescent))
    (hOpen_S1 : ∀ l : Qv.Q.S.κ,
      Disjoint ((⋃ j : Fin g, (CA_ext j).disc.framing '' {p : StandardHandle | (p.1 : Euc 2) ∈ OpenD2}) ∪
        (⋃ j : Fin g, (CB_ext j).disc.framing '' {p : StandardHandle | (p.1 : Euc 2) ∈ OpenD2}))
        (S1.T l).stage.toThickened.thickening)
    (hOpen_locFill : Disjoint
      ((⋃ j : Fin g, (CA_ext j).disc.framing '' {p : StandardHandle | (p.1 : Euc 2) ∈ OpenD2}) ∪
       (⋃ j : Fin g, (CB_ext j).disc.framing '' {p : StandardHandle | (p.1 : Euc 2) ∈ OpenD2}))
      (s2bLocalFillGropeUnion S1))
    (hOpen_ownCol : Disjoint
      ((⋃ j : Fin g, (CA_ext j).disc.framing '' {p : StandardHandle | (p.1 : Euc 2) ∈ OpenD2}) ∪
       (⋃ j : Fin g, (CB_ext j).disc.framing '' {p : StandardHandle | (p.1 : Euc 2) ∈ OpenD2}))
      ((Qv.Q.S.outerCollar x.1).collarMap '' outerCollarClosedHalf))
    (hOpen_forCol : ∀ l : Qv.Q.S.κ, x.1 ≠ l →
      Disjoint ((⋃ j : Fin g, (CA_ext j).disc.framing '' {p : StandardHandle | (p.1 : Euc 2) ∈ OpenD2}) ∪
        (⋃ j : Fin g, (CB_ext j).disc.framing '' {p : StandardHandle | (p.1 : Euc 2) ∈ OpenD2}))
        (Set.range (Qv.Q.S.outerCollar l).collarMap)) :
    ∃ B : CdxSolUltraHalfBranch (sep := sep) x,
      CdxAstraV3BStagePaths B.1.stage (v6StepDKbB Qv) ∧
      B.1.bodyCarrier ⊆
        (C.disc.framing '' {p : StandardHandle | ∀ j : Fin g, δ j ≤ ‖(p.1 : Euc 2) - u j‖} ∪
         ⋃ j : Fin g, ((A j).F '' cdx25B_annulus ∪ V_in j ∪ V_out j ∪
           (((T j).torusMap ∘ torusNormalScale (1 / 2)) '' modelPuncturedTorus4D))) ∧
      B.1.openCapsCarrier ⊆
        ((⋃ j : Fin g, (CA_ext j).disc.framing '' {p : StandardHandle | (p.1 : Euc 2) ∈ OpenD2}) ∪
         (⋃ j : Fin g, (CB_ext j).disc.framing '' {p : StandardHandle | (p.1 : Euc 2) ∈ OpenD2})) ∧
      (∀ i : Fin B.1.stage.toThickened.genus, ∃ j : Fin g,
        (B.1.childA i).disc.core = (CA_ext j).disc.core ∧
        (B.1.childB i).disc.core = (CB_ext j).disc.core) := by
  classical
  let _ : CompactSpace ClosedD2 := isCompact_iff_compactSpace.mp (isCompact_closedBall (0 : Euc 2) 1)
  let _ : CompactSpace StandardHandle := instCompactSpaceProd
  let BasePunc : Set M := C.disc.framing '' {p : StandardHandle | ∀ j : Fin g, δ j ≤ ‖(p.1 : Euc 2) - u j‖}
  let D_thin (j : Fin g) : Set M := ((T j).torusMap ∘ torusNormalScale (1 / 2)) '' modelPuncturedTorus4D
  let Z_own : Set M := BasePunc ∪ ⋃ l : Fin g, (A l).F '' cdx25B_annulus
  have hBasePunc_cl : IsClosed BasePunc := by
    have hS : IsClosed {p : StandardHandle | ∀ j : Fin g, δ j ≤ ‖(p.1 : Euc 2) - u j‖} := by
      rw [show {p : StandardHandle | ∀ j : Fin g, δ j ≤ ‖(p.1 : Euc 2) - u j‖} =
          ⋂ j : Fin g, {p : StandardHandle | δ j ≤ ‖(p.1 : Euc 2) - u j‖} by ext p; simp]
      exact isClosed_iInter fun j => isClosed_le continuous_const
        (((continuous_subtype_val.comp continuous_fst).sub continuous_const).norm)
    exact (hS.isCompact.image C.disc.framing.continuous).isClosed
  have hAnn_cpt : IsCompact cdx25B_annulus := Metric.isCompact_of_isClosed_isBounded
    ((isClosed_le continuous_const euc4FstCLM.continuous.norm).inter
      ((isClosed_le euc4FstCLM.continuous.norm continuous_const).inter
        (isClosed_le euc4SndCLM.continuous.norm continuous_const)))
    ((Metric.isBounded_closedBall (x := (0 : Euc4)) (r := 2)).subset fun z hz => by
      rw [mem_closedBall_zero_iff]; have hs := v0_euc4_norm_sq_split z
      have h1 : ‖euc4FstCLM z‖ ≤ 3 / 2 := hz.2.1; have h2 : ‖euc4SndCLM z‖ ≤ 1 := hz.2.2
      nlinarith [norm_nonneg z, norm_nonneg (euc4FstCLM z), norm_nonneg (euc4SndCLM z)])
  have hZown_cl : IsClosed Z_own :=
    hBasePunc_cl.union (isClosed_iUnion_of_finite fun l =>
      (hAnn_cpt.image_of_continuousOn ((A l).hcd.continuousOn.mono (A l).hSub)).isClosed)
  have hRim_disj_Zown (j : Fin g) (isB : Bool) :
      Disjoint (Set.range (swRSpliceReflBoundary (sub25BInj_thinDonorBoundary (T j)
        (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (1 / 2 : ℝ) < 1) isB) (b_w j)).map) Z_own := by
    rw [Set.disjoint_left]; rintro _ ⟨p, rfl⟩ (hB | hA)
    · have hD : (sub25BInj_thinDonorBoundary (T j) (by norm_num : (0 : ℝ) < 1 / 2)
          (by norm_num : (1 / 2 : ℝ) < 1) isB).map (swRSpliceReflAttach (b_w j) p) ∈ D_thin j := by
        cases isB
        · exact ⟨torusBasisAMap _, (torusBasis_mem_and_not_bdry.1 _).1, rfl⟩
        · exact ⟨torusBasisBMap _, (torusBasis_mem_and_not_bdry.2 _).1, rfl⟩
      exact Set.disjoint_left.mp (hDisj_tube_base j) (Or.inr hD) hB
    · rcases Set.mem_iUnion.mp hA with ⟨l, ⟨z, hzA, hzEq⟩⟩
      have hD : (sub25BInj_thinDonorBoundary (T j) (by norm_num : (0 : ℝ) < 1 / 2)
          (by norm_num : (1 / 2 : ℝ) < 1) isB).map (swRSpliceReflAttach (b_w j) p) ∈ D_thin j := by
        cases isB
        · exact ⟨torusBasisAMap _, (torusBasis_mem_and_not_bdry.1 _).1, rfl⟩
        · exact ⟨torusBasisBMap _, (torusBasis_mem_and_not_bdry.2 _).1, rfl⟩
      by_cases hlj : l = j
      · subst hlj
        by_cases hz32 : ‖(euc4ToEuc2Prod z).1‖ < 3 / 2
        · exact Set.disjoint_left.mp ((hDisj_A_T l).mono_left subset_union_left)
            ⟨z, ⟨hzA.1, hz32, hzA.2.2⟩, hzEq⟩ hD
        · have hz_eq : ‖(euc4ToEuc2Prod z).1‖ = 3 / 2 := le_antisymm hzA.2.1 (not_lt.mp hz32)
          obtain ⟨q, rfl⟩ := cdx25B2_at_radius (3 / 2) (by norm_num) hz_eq hzA.2.2
          have hOut := hRim_out l q
          have hq14 : ‖(1 / 4 : ℝ) • tgReflX2D (b_q l) q.1.1.1‖ = 1 / 4 := by
            rw [norm_smul, Real.norm_of_nonneg (by norm_num), tgReflX2D_norm, mem_sphere_zero_iff_norm.mp q.2, mul_one]
          have hch_mod : torusChordMap (euc2ProdToEuc4 ((1 / 4 : ℝ) • tgReflX2D (b_q l) q.1.1.1,
              tgReflX2D (b_w l) q.1.2.1)) ∈ modelPuncturedTorus4D :=
            swRSplice_chord_mem_model (by rw [euc4ToEuc2Prod_euc2ProdToEuc4, hq14])
              (by rw [euc4ToEuc2Prod_euc2ProdToEuc4, hq14]; norm_num)
              (by rw [euc4ToEuc2Prod_euc2ProdToEuc4, tgReflX2D_norm]; exact mem_closedBall_zero_iff.mp q.1.2.2)
          have hFdon_inj : Set.InjOn ((T l).torusMap ∘ torusNormalScale (1 / 2)) modelPuncturedTorus4D :=
            fun x₁ hx₁ x₂ hx₂ hE =>
              torusNormalScale_injOn (by norm_num) (by norm_num) (modelPuncturedTorus4D_subset_openDom hx₁)
                (modelPuncturedTorus4D_subset_openDom hx₂)
                ((T l).htor_inj_full (modelPuncturedTorus4D_subset_swarmFullThickTorus4D
                  (torusNormalScale_mem_torus (by norm_num) (by norm_num) hx₁))
                  (modelPuncturedTorus4D_subset_swarmFullThickTorus4D
                    (torusNormalScale_mem_torus (by norm_num) (by norm_num) hx₂)) hE)
          have hcd := SwarmV5.torusChordInv_torusChordMap
            (w := euc2ProdToEuc4 ((1 / 4 : ℝ) • tgReflX2D (b_q l) q.1.1.1, tgReflX2D (b_w l) q.1.2.1))
            (by rw [euc4ToEuc2Prod_euc2ProdToEuc4, hq14]; norm_num)
            (by rw [euc4ToEuc2Prod_euc2ProdToEuc4, tgReflX2D_norm]; linarith [mem_closedBall_zero_iff.mp q.1.2.2])
          have hnsq := SwarmV5.torusChordInv_fst_norm_sq hcd.1
          rw [hcd.2, euc4ToEuc2Prod_euc2ProdToEuc4, hq14] at hnsq
          cases isB
          · have hEq := hFdon_inj (torusBasis_mem_and_not_bdry.1 _).1 hch_mod (hzEq.symm.trans hOut)
            have hgt := (SwarmV5.torusBasisA_dist_sq_gt_half (swRSpliceReflAttach (b_w l) p)).2
            rw [hEq] at hgt; linarith
          · have hEq := hFdon_inj (torusBasis_mem_and_not_bdry.2 _).1 hch_mod (hzEq.symm.trans hOut)
            have hgt := (SwarmV5.torusBasisB_dist_sq_gt_half (swRSpliceReflAttach (b_w l) p)).2
            rw [hEq] at hgt; linarith
      · exact Set.disjoint_left.mp (hArm_pw hlj) (Or.inl (Or.inl (Or.inl ⟨z, hzA, hzEq⟩))) (Or.inr hD)
  -- Reframe & thin `CA_ext j, CB_ext j` off compact `Z_own` while preserving 2D cores verbatim!
  have hThin (j : Fin g) :
      ∃ (CA_t : SmoothCap4D (swRSpliceReflBoundary (sub25BInj_thinDonorBoundary (T j)
          (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (1 / 2 : ℝ) < 1) false) (b_w j)))
        (CB_t : SmoothCap4D (swRSpliceReflBoundary (sub25BInj_thinDonorBoundary (T j)
          (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (1 / 2 : ℝ) < 1) true) (b_w j))),
        Disjoint (Set.range CA_t.disc.framing ∪ Set.range CB_t.disc.framing) Z_own ∧
        CA_t.disc.framing '' {p : StandardHandle | (p.1 : Euc 2) ∈ OpenD2} ⊆
          (CA_ext j).disc.framing '' {p : StandardHandle | (p.1 : Euc 2) ∈ OpenD2} ∧
        CB_t.disc.framing '' {p : StandardHandle | (p.1 : Euc 2) ∈ OpenD2} ⊆
          (CB_ext j).disc.framing '' {p : StandardHandle | (p.1 : Euc 2) ∈ OpenD2} ∧
        CA_t.disc.core = (CA_ext j).disc.core ∧ CB_t.disc.core = (CB_ext j).disc.core ∧
        CA_t.disc.doublePoints.Finite ∧ CB_t.disc.doublePoints.Finite ∧
        CdxUltra25TopCapGood (sep := sep) CA_t ∧ CdxUltra25TopCapGood (sep := sep) CB_t := by
    let CA_bw := swRSpliceReflCap (CA_ext j) (b_w j)
    let CB_bw := swRSpliceReflCap (CB_ext j) (b_w j)
    have hIA := swRSpliceReflCap_invariants (CA_ext j) (b_w j)
    have hIB := swRSpliceReflCap_invariants (CB_ext j) (b_w j)
    have hCoreA : Disjoint (Set.range CA_bw.disc.core) Z_own :=
      cdxSolUltra_capCore_disj_of_openCore_and_attaching CA_bw
        (by rw [hIA.1]; exact (hTop_core_disj_baseAndTubes j).mono_left subset_union_left)
        (hRim_disj_Zown j false)
    have hCoreB : Disjoint (Set.range CB_bw.disc.core) Z_own :=
      cdxSolUltra_capCore_disj_of_openCore_and_attaching CB_bw
        (by rw [hIB.1]; exact (hTop_core_disj_baseAndTubes j).mono_left subset_union_right)
        (hRim_disj_Zown j true)
    obtain ⟨CA_t, hA_disj, hA_sub, hA_open, hA_core, hA_ext, hA_dp⟩ :=
      cdxSolUltra_topCap_thin_clear_closed CA_bw hZown_cl hCoreA (hRim_disj_Zown j false)
    obtain ⟨CB_t, hB_disj, hB_sub, hB_open, hB_core, hB_ext, hB_dp⟩ :=
      cdxSolUltra_topCap_thin_clear_closed CB_bw hZown_cl hCoreB (hRim_disj_Zown j true)
    exact ⟨CA_t, CB_t, hA_disj.union_left hB_disj, hIA.2.2.2.1 ▸ hA_open, hIB.2.2.2.1 ▸ hB_open,
      hA_core.trans hIA.1, hB_core.trans hIB.1,
      hA_dp.symm ▸ hIA.2.2.2.2.symm ▸ hCA_fin j, hB_dp.symm ▸ hIB.2.2.2.2.symm ▸ hCB_fin j,
      cdxUltra25_topCapGood_of_core_eq _ _ hA_sub hA_core hA_ext (swRSpliceReflCap_topCapGood (b_w j) (hCA_good j)),
      cdxUltra25_topCapGood_of_core_eq _ _ hB_sub hB_core hB_ext (swRSpliceReflCap_topCapGood (b_w j) (hCB_good j))⟩
  choose CA_t CB_t hT_Zown hT_openA hT_openB hT_coreA hT_coreB hT_finA hT_finB hT_goodA hT_goodB using hThin
  -- Shrink `V_in j, V_out j` off the closed finite union `TopOwn` of thinned own top caps!
  let TopOwn : Set M := ⋃ j : Fin g, Set.range (CA_t j).disc.framing ∪ Set.range (CB_t j).disc.framing
  have hTopOwn_cl : IsClosed TopOwn := isClosed_iUnion_of_finite fun j =>
    (isCompact_range (CA_t j).disc.framing.continuous).isClosed.union
      (isCompact_range (CB_t j).disc.framing.continuous).isClosed
  let V_in' (j : Fin g) : Set M := V_in j ∩ TopOwnᶜ
  let V_out' (j : Fin g) : Set M := V_out j ∩ TopOwnᶜ
  have hVin'_rim (j : Fin g) (q : attachingRegion) :
      C.disc.extMap (euc2ProdToEuc4 (u j + δ j • q.1.1.1, q.1.2.1)) ∈ V_in' j := by
    refine ⟨hVin_rim j q, ?_⟩
    rintro ⟨_, ⟨k, rfl⟩, hk⟩
    have hpt : C.disc.extMap (euc2ProdToEuc4 (u j + δ j • q.1.1.1, q.1.2.1)) ∈ (A j).F '' cdx25B_annulus :=
      ⟨handleToEuc4 q.1, by simpa [handleToEuc4] using cdx25B2_param_mem (by norm_num : (1 : ℝ) ≤ 1) (by norm_num) q,
        hRim_in j q⟩
    exact Set.disjoint_left.mp (hT_Zown k) hk (Or.inr (Set.mem_iUnion.mpr ⟨j, hpt⟩))
  have hVout'_rim (j : Fin g) (q : attachingRegion) :
      (((T j).torusMap ∘ torusNormalScale (1 / 2)) ∘ torusChordMap)
        (euc2ProdToEuc4 ((1 / 4 : ℝ) • q.1.1.1, q.1.2.1)) ∈ V_out' j := by
    refine ⟨hVout_rim j q, ?_⟩
    rintro ⟨_, ⟨k, rfl⟩, hk⟩
    let q' : attachingRegion := ⟨(⟨tgReflX2D (b_q j) q.1.1.1, mem_closedBall_zero_iff.mpr
      (by rw [tgReflX2D_norm, mem_sphere_zero_iff_norm.mp q.2])⟩,
      ⟨tgReflX2D (b_w j) q.1.2.1, mem_closedBall_zero_iff.mpr
        (by rw [tgReflX2D_norm]; exact mem_closedBall_zero_iff.mp q.1.2.2)⟩),
      mem_sphere_zero_iff_norm.mpr (by rw [tgReflX2D_norm]; exact mem_sphere_zero_iff_norm.mp q.2)⟩
    have hEq := hRim_out j q'
    simp only [q', tgReflX2D_invol] at hEq
    have hpt : (((T j).torusMap ∘ torusNormalScale (1 / 2)) ∘ torusChordMap)
        (euc2ProdToEuc4 ((1 / 4 : ℝ) • q.1.1.1, q.1.2.1)) ∈ (A j).F '' cdx25B_annulus :=
      ⟨_, cdx25B2_param_mem (by norm_num) (by norm_num) q', hEq⟩
    exact Set.disjoint_left.mp (hT_Zown k) hk (Or.inr (Set.mem_iUnion.mpr ⟨j, hpt⟩))
  -- Build `SmoothModelSurfaceStage4D` via Theorem 1 (`swRSplice04A_bw_multiPuncture_tubes_to_v3bStagePaths`)!
  obtain ⟨U_bij, hUbij_open, hUbij_sub, hUbij⟩ := C.exists_open_bij_nhds
  have hBaseEq : C.disc.extMap '' (handleToEuc4 '' {p : StandardHandle | ∀ j : Fin g, δ j ≤ ‖(p.1 : Euc 2) - u j‖}) = BasePunc := by
    ext y; constructor
    · rintro ⟨_, ⟨p, hp, rfl⟩, rfl⟩; exact ⟨p, hp, (C.disc.extMap_eq p).symm⟩
    · rintro ⟨p, hp, rfl⟩; exact ⟨handleToEuc4 p, ⟨p, hp, rfl⟩, C.disc.extMap_eq p⟩
  have hSubArm (j : Fin g) : (A j).F '' cdx25B_annulus ∪ V_in' j ∪ V_out' j ∪ D_thin j ⊆
      (A j).F '' cdx25B_annulus ∪ V_in j ∪ V_out j ∪ D_thin j :=
    union_subset_union_left _ (union_subset_union (union_subset_union_right _ inter_subset_left) inter_subset_left)
  obtain ⟨S, hG_eq, hV3B, hPaths, hBasis, hThick_sub⟩ :=
    swRSplice04A_bw_multiPuncture_tubes_to_v3bStagePaths hg hRsrc0 hRsrc1 (R_out := 1 / 2)
      (by norm_num) (by norm_num) u δ ε hδ0 hε0 hε_le hu_col_in hu_col_disj
      C.disc.extMap U_bij hUbij_open C.disc.contMDiff_extMap.contMDiffOn hUbij
      (fun _ ⟨p, _, hp⟩ => hp ▸ hUbij_sub ⟨p, trivial, rfl⟩) hC_inj
      (hBaseEq ▸ C.disc.disjoint_K.mono_left (Set.image_subset_range _ _))
      (fun p => (C.disc.extMap_eq p.1).trans (C.disc.agrees_boundary p))
      l_d sgn_d α_d w_d hα_d hw0_d hw32_d T b_q b_w A hRim_in hRim_out
      V_in' V_out' (fun j => (hVin_open j).inter hTopOwn_cl.isOpen_compl) hVin'_rim
      (fun j => (hVout_open j).inter hTopOwn_cl.isOpen_compl) hVout'_rim
      (fun j => (hDisj_A_T j).mono_left (union_subset_union_right _ inter_subset_left))
      (fun j => (by rw [hBaseEq]; exact hDisj_tube_base j : Disjoint _ _).mono_left
        (union_subset_union_left _ (union_subset_union_right _ inter_subset_left)))
      (fun j₁ j₂ hne => (hArm_pw hne).mono (hSubArm j₁) (hSubArm j₂))
      (fun j => (hArm_K j).mono_left (hSubArm j))
      (fun j => (hArm_wall j).mono_left (hSubArm j))
      hCol_wall hOuter_pre hFiber_pre hPath_pre
  rw [hBaseEq] at hThick_sub
  -- Cast `CA_t, CB_t` onto `S.toThickened.basisA / basisB` and assemble `SmoothModelGrope4D`!
  have hCastA (i : Fin S.toThickened.genus) :
      swRSpliceReflBoundary (sub25BInj_thinDonorBoundary (T (i.cast hG_eq))
        (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (1 / 2 : ℝ) < 1) false) (b_w (i.cast hG_eq)) =
      S.toThickened.basisA i := by
    apply framedDiskBoundary_ext_map; funext p
    have h2 := (hBasis (i.cast hG_eq) p).1
    have hcast : (i.cast hG_eq).cast hG_eq.symm = i := Fin.ext rfl
    rw [hcast] at h2; exact h2.symm.trans (S.basisA_eq i p).symm
  have hCastB (i : Fin S.toThickened.genus) :
      swRSpliceReflBoundary (sub25BInj_thinDonorBoundary (T (i.cast hG_eq))
        (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (1 / 2 : ℝ) < 1) true) (b_w (i.cast hG_eq)) =
      S.toThickened.basisB i := by
    apply framedDiskBoundary_ext_map; funext p
    have h2 := (hBasis (i.cast hG_eq) p).2
    have hcast : (i.cast hG_eq).cast hG_eq.symm = i := Fin.ext rfl
    rw [hcast] at h2; exact h2.symm.trans (S.basisB_eq i p).symm
  let CA' (i : Fin S.toThickened.genus) : SmoothCap4D (S.toThickened.basisA i) :=
    SwarmV5.swarmGuideCapCastBoundary (hCastA i) (CA_t (i.cast hG_eq))
  let CB' (i : Fin S.toThickened.genus) : SmoothCap4D (S.toThickened.basisB i) :=
    SwarmV5.swarmGuideCapCastBoundary (hCastB i) (CB_t (i.cast hG_eq))
  have hCap_disj_S (j : Fin g) : Disjoint
      ((CA_t j).disc.framing '' {p : StandardHandle | (p.1 : Euc 2) ∈ OpenD2} ∪
       (CB_t j).disc.framing '' {p : StandardHandle | (p.1 : Euc 2) ∈ OpenD2})
      S.toThickened.thickening := by
    refine Disjoint.mono_right hThick_sub ?_
    have hSubTop : (CA_t j).disc.framing '' {p : StandardHandle | (p.1 : Euc 2) ∈ OpenD2} ∪
        (CB_t j).disc.framing '' {p : StandardHandle | (p.1 : Euc 2) ∈ OpenD2} ⊆ TopOwn :=
      union_subset
        ((Set.image_subset_range _ _).trans (subset_union_left.trans
          (Set.subset_iUnion (fun k : Fin g => Set.range (CA_t k).disc.framing ∪ Set.range (CB_t k).disc.framing) j)))
        ((Set.image_subset_range _ _).trans (subset_union_right.trans
          (Set.subset_iUnion (fun k : Fin g => Set.range (CA_t k).disc.framing ∪ Set.range (CB_t k).disc.framing) j)))
    refine ((hT_Zown j).mono ((union_subset_union (Set.image_subset_range _ _) (Set.image_subset_range _ _)))
      subset_union_left).union_right (Set.disjoint_iUnion_right.mpr fun l => ?_)
    refine ((((hT_Zown j).mono ((union_subset_union (Set.image_subset_range _ _) (Set.image_subset_range _ _)))
      ((Set.subset_iUnion _ l).trans subset_union_right)).union_right
      (Set.disjoint_right.mpr (by exact fun _ hV hT => hV.2 (hSubTop hT)))).union_right
      (Set.disjoint_right.mpr (by exact fun _ hV hT => hV.2 (hSubTop hT)))).union_right
      ((hTop_open_disj_D j l).mono_left (union_subset_union (hT_openA j) (hT_openB j)))
  let G : SmoothModelGrope4D (extra05E_sub25_parBdry x) 1 :=
    smoothModelGropeOne_of_basis_caps S CA' CB'
      (fun i => by
        change Disjoint ((CA' i).disc.framing '' {p : StandardHandle | (p.1 : Euc 2) ∈ OpenD2}) _
        rw [SwarmV5.swarmGuideCapCastBoundary_framing]; exact (hCap_disj_S (i.cast hG_eq)).mono_left subset_union_left)
      (fun i => by
        change Disjoint ((CB' i).disc.framing '' {p : StandardHandle | (p.1 : Euc 2) ∈ OpenD2}) _
        rw [SwarmV5.swarmGuideCapCastBoundary_framing]; exact (hCap_disj_S (i.cast hG_eq)).mono_left subset_union_right)
  have hBodyEq : G.bodyCarrier = S.toThickened.thickening := SwarmV5.swarmGuide_height1_bodyCarrier_eq G
  have hBodySub : G.bodyCarrier ⊆ BasePunc ∪ ⋃ j : Fin g, ((A j).F '' cdx25B_annulus ∪ V_in j ∪ V_out j ∪ D_thin j) :=
    hBodyEq ▸ hThick_sub.trans (union_subset_union_right _ (iUnion_mono hSubArm))
  have hOpenSub : G.openCapsCarrier ⊆
      ((⋃ j : Fin g, (CA_ext j).disc.framing '' {p : StandardHandle | (p.1 : Euc 2) ∈ OpenD2}) ∪
       (⋃ j : Fin g, (CB_ext j).disc.framing '' {p : StandardHandle | (p.1 : Euc 2) ∈ OpenD2})) := by
    rintro y (hy | hy)
    · rcases Set.mem_iUnion.mp hy with ⟨i, hi⟩
      change y ∈ (CA' i).disc.framing '' {p : StandardHandle | (p.1 : Euc 2) ∈ OpenD2} at hi
      rw [SwarmV5.swarmGuideCapCastBoundary_framing] at hi
      exact Or.inl (Set.mem_iUnion.mpr ⟨i.cast hG_eq, hT_openA (i.cast hG_eq) hi⟩)
    · rcases Set.mem_iUnion.mp hy with ⟨i, hi⟩
      change y ∈ (CB' i).disc.framing '' {p : StandardHandle | (p.1 : Euc 2) ∈ OpenD2} at hi
      rw [SwarmV5.swarmGuideCapCastBoundary_framing] at hi
      exact Or.inr (Set.mem_iUnion.mpr ⟨i.cast hG_eq, hT_openB (i.cast hG_eq) hi⟩)
  have hSeam : G.bodyCarrier ∩ (S1.T x.1).stage.toThickened.thickening = Set.range (extra05E_sub25_parBdry x).map := by
    have hb_sub : Set.range (extra05E_sub25_parBdry x).map ⊆ (S1.T x.1).stage.toThickened.thickening := by
      rcases x with ⟨k, ⟨j | j, h⟩⟩
      · exact (S1.T k).stage.toThickened.basisA_subset j
      · exact (S1.T k).stage.toThickened.basisB_subset j
    refine subset_antisymm ?_ (Set.subset_inter (hBodyEq ▸ S.toThickened.bdry_subset) hb_sub)
    rintro y ⟨hyB, hyS⟩
    rcases hBodySub hyB with ⟨p, hp_punc, rfl⟩ | hyArms
    · by_cases hp1 : ‖(p.1 : Euc 2)‖ < 1
      · exact False.elim (Set.disjoint_left.mp hC_punc_lower ⟨p, ⟨mem_ball_zero_iff.mpr hp1, hp_punc⟩, rfl⟩ hyS)
      · have hp_eq : ‖(p.1 : Euc 2)‖ = 1 := le_antisymm (mem_closedBall_zero_iff.mp p.1.2) (not_lt.mp hp1)
        exact ⟨⟨p, mem_sphere_zero_iff_norm.mpr hp_eq⟩, (C.disc.agrees_boundary _).symm⟩
    · rcases Set.mem_iUnion.mp hyArms with ⟨j, hj⟩
      exact False.elim (Set.disjoint_left.mp (hArm_ownS1 j) hj hyS)
  have hGA (i : Fin S.toThickened.genus) : CdxUltra25TopCapGood (sep := sep) (G.childA i) :=
    (swRSplice04A_topCapGood_castBoundary (sep := sep) (hCastA i) (CA_t (i.cast hG_eq))).mpr (hT_goodA (i.cast hG_eq))
  have hGB (i : Fin S.toThickened.genus) : CdxUltra25TopCapGood (sep := sep) (G.childB i) :=
    (swRSplice04A_topCapGood_castBoundary (sep := sep) (hCastB i) (CB_t (i.cast hG_eq))).mpr (hT_goodB (i.cast hG_eq))
  have hFA (i : Fin S.toThickened.genus) : (G.childA i).disc.doublePoints.Finite := by
    change (SwarmV5.swarmGuideCapCastBoundary (hCastA i) (CA_t (i.cast hG_eq))).disc.doublePoints.Finite
    rw [swRSplice04A_doublePoints_castBoundary]; exact hT_finA (i.cast hG_eq)
  have hFB (i : Fin S.toThickened.genus) : (G.childB i).disc.doublePoints.Finite := by
    change (SwarmV5.swarmGuideCapCastBoundary (hCastB i) (CB_t (i.cast hG_eq))).disc.doublePoints.Finite
    rw [swRSplice04A_doublePoints_castBoundary]; exact hT_finB (i.cast hG_eq)
  have hG_body_small : HasControlDiameter r (extra05E_r1BodyRadius η_fill) G.bodyCarrier :=
    hBody_small.mono hBodySub
  have hG_full_small : HasControlDiameter r (SwarmV5.swarmGuidePieceRadius η_fill)
      (G.bodyCarrier ∪ G.openCapsCarrier) := by
    let C_top : Fin S.toThickened.genus ⊕ Fin S.toThickened.genus → Set M :=
      Sum.elim (fun i => Set.range (G.childA i).disc.framing) (fun i => Set.range (G.childB i).disc.framing)
    have hC_diam : ∀ i, HasControlDiameter r (extra05_r1CapRadius η_fill) (C_top i) := by
      rintro (i | i); exact (hGA i).1; exact (hGB i).1
    have hBC : ∀ i, (G.bodyCarrier ∩ C_top i).Nonempty := by
      rw [hBodyEq]; rintro (i | i)
      · exact ⟨(S.toThickened.basisA i).map extra05E_baseAttPt,
          S.toThickened.basisA_subset i ⟨extra05E_baseAttPt, rfl⟩,
          ⟨extra05E_baseAttPt.1, (G.childA i).disc.agrees_boundary extra05E_baseAttPt⟩⟩
      · exact ⟨(S.toThickened.basisB i).map extra05E_baseAttPt,
          S.toThickened.basisB_subset i ⟨extra05E_baseAttPt, rfl⟩,
          ⟨extra05E_baseAttPt.1, (G.childB i).disc.agrees_boundary extra05E_baseAttPt⟩⟩
    refine (extra05E_sub25_fullBranch_small η_fill hG_body_small hC_diam hBC).2.mono ?_
    refine union_subset subset_union_left (union_subset ?_ ?_)
    · exact iUnion_subset fun i => (Set.image_subset_range _ _).trans ((Set.subset_iUnion C_top (.inl i)).trans subset_union_right)
    · exact iUnion_subset fun i => (Set.image_subset_range _ _).trans ((Set.subset_iUnion C_top (.inr i)).trans subset_union_right)
  refine ⟨⟨G, hSeam, hV3B, hFA, hFB, hGA, hGB, hG_body_small, hG_full_small,
    fun l hl => (hBody_forS1 l hl).mono_left hBodySub,
    (hBody_locFill.mono_left hBodySub).union_left (hOpen_locFill.mono_left hOpenSub),
    fun l => (hOpen_S1 l).mono_left hOpenSub,
    (hBody_ownCol.mono_left hBodySub).union_left (hOpen_ownCol.mono_left hOpenSub),
    fun l hl => (hBody_forCol l hl).mono_left hBodySub |>.union_left ((hOpen_forCol l hl).mono_left hOpenSub),
    fun m' => (hBody_exact m').mono_left hBodySub,
    fun m' => (hBody_cres m').mono_left hBodySub⟩, hPaths, hBodySub, hOpenSub, fun i => ⟨i.cast hG_eq, ?_, ?_⟩⟩
  · ext u; change (SwarmV5.swarmGuideCapCastBoundary (hCastA i) (CA_t (i.cast hG_eq))).disc.framing (u, ⟨0, _⟩) = _
    rw [SwarmV5.swarmGuideCapCastBoundary_framing]; exact congrArg (fun f : C(ClosedD2, M) => f u) (hT_coreA (i.cast hG_eq))
  · ext u; change (SwarmV5.swarmGuideCapCastBoundary (hCastB i) (CB_t (i.cast hG_eq))).disc.framing (u, ⟨0, _⟩) = _
    rw [SwarmV5.swarmGuideCapCastBoundary_framing]; exact congrArg (fun f : C(ClosedD2, M) => f u) (hT_coreB (i.cast hG_eq))

end ArbitraryReflMultiPunctureStage

#print axioms swRSplice04A_bw_multiPuncture_tubes_to_v3bStagePaths
#print axioms swRSplice04A_bw_positiveBranch_halfBranch_of_baseAndTubes

end Poincare4DModern.Core
