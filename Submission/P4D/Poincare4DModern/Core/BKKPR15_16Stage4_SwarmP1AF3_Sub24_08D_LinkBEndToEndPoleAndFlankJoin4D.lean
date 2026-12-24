/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_Sub24_08C_TubeGropeAndBranchClosure4D
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_CdxSolUltra_03G_MixedDirectControlledAssembly4D
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_SwV3BSub32_02_ControlledSupplyTopDown4D

set_option maxSynthPendingDepth 3

noncomputable section


/-!
# Frontier #3 Path Alpha — `Sub24_08D`: Link-B End-to-End Flank/Exterior/Pole Regular-Tube Join → `CdxSolUltraHalfBranch` & `SwV3BSub32P1Good` / `SwV3BSub32P2Good`
(`BKKPR15_16Stage4_SwarmP1AF3_Sub24_08D_LinkBEndToEndPoleAndFlankJoin4D`)

Compact (<18 KB) zero-overlap Link-B end-to-end bridge connecting:
- **2- & 3-segment regular-annulus chains** (`A_flank` from `SwP1Wire_01/02` / `ChildALead_11`
  → `A_ext` from `Sub24Prot_04D` / `SwPosGenus_03` → `A_pole` from `SwPosGenus_04A` / `SwRSplice_02`
  / `CdxSolUltra_02B`) into a single `A_full : Cdx25B2RegularAnnulus M` matching base puncture rim at
  `‖w‖ = 1` and thinned donor `torusChordMap ((1/4) • θ, v)` at `‖w‖ = 3/2`, with automatic
  strict-inner-open `{1 < ‖w‖ ≤ 3/2}` base clearance;
- **Positive-branch `2n`-arm height-1 grope builder** (`sub24_08D_positiveBranch_halfBranch_of_tubeArms`):
  feeds Link-A punctured bases + `GPT-V3B-38` convex signed-wall fiber-image patches + `g ≥ 1` full
  Link-B tubes + reserved donor top caps (`SwPosGenus_03` / `SwM1Donor_03`) directly through compiled
  `Sub24_08C` (zero `hseam_open` germ needed!) + automatic `extra05E_sub25_fullBranch_small` into
  literal `CdxSolUltraHalfBranch (sep := sep) x` + `CdxAstraV3BStagePaths`;
- **Global mixed-selection closure into `SwV3BSub32_02.SwV3BSub32P1Good` & `SwV3BSub32P2Good`**
  (`sub24_08D_P1P2_and_controlledInvariant_of_positiveTubeBranches`): pairs positive-crossing branches
  with `CdxSolUltra_03F/03G` zero-puncture branches (avoiding closed dynamic positive envelope `Z`)
  to discharge ALL 10 fields of `SwV3BSub32P1Good`, ALL 9 fields of `SwV3BSub32P2Good`, and literal
  `CdxAstraV3BControlledInvariant η_fill Qv hLift S1 S2`!

All declarations depend strictly on `[propext, Classical.choice, Quot.sound]`.
-/

set_option autoImplicit false
set_option linter.unusedVariables true
set_option maxHeartbeats 1800000

noncomputable section

namespace Poincare4DModern.Core

open Set Metric Topology Function Filter
open Poincare4DModern.DiffTop
open scoped Manifold ContDiff Classical

/-! ## Section 1: 2- & 3-Segment Regular-Annulus Chain Joiners with Automatic Strict-Inner-Open Clearance -/

section ChainAnnulusJoin

variable {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]

/-- **2-Segment Regular-Annulus Chain Joiner (`sub24_08D_join_two_regular_annuli`)**:
Joins `A₁` and `A₂` across `A₁ ((3/2) • θ, v) = A₂ (handleToEuc4 q)` inside an open junction room
`V_mid`, preserving inner & outer rims verbatim and automatically certifying strict-inner-open
`{z ∈ cdx25B_annulus | 1 < ‖z.1‖}` containment inside
`A₁ '' {1 < ‖z.1‖} ∪ V_mid ∪ A₂ '' cdx25B_annulus` via global `InjOn` on `cdx25B_annulus`! -/
theorem sub24_08D_join_two_regular_annuli
    (A₁ A₂ : Cdx25B2RegularAnnulus M) {V_mid : Set M}
    (hV_open : IsOpen V_mid)
    (hSeam : ∀ q : attachingRegion,
      A₁.F (euc2ProdToEuc4 ((3 / 2 : ℝ) • q.1.1.1, q.1.2.1)) = A₂.F (handleToEuc4 q.1))
    (hDisj : Disjoint (A₁.F '' cdx25B_openAnnulus) (A₂.F '' cdx25B_annulus))
    (hRoom : ∀ q : attachingRegion, A₂.F (handleToEuc4 q.1) ∈ V_mid) :
    ∃ A_out : Cdx25B2RegularAnnulus M,
      (∀ q : attachingRegion, A_out.F (handleToEuc4 q.1) = A₁.F (handleToEuc4 q.1)) ∧
      (∀ q : attachingRegion,
        A_out.F (euc2ProdToEuc4 ((3 / 2 : ℝ) • q.1.1.1, q.1.2.1)) =
          A₂.F (euc2ProdToEuc4 ((3 / 2 : ℝ) • q.1.1.1, q.1.2.1))) ∧
      A_out.F '' cdx25B_annulus ⊆ A₁.F '' cdx25B_annulus ∪ V_mid ∪ A₂.F '' cdx25B_annulus ∧
      A_out.F '' cdx25B_openAnnulus ⊆ A₁.F '' cdx25B_annulus ∪ V_mid ∪ A₂.F '' cdx25B_openAnnulus ∧
      A_out.F '' {z ∈ cdx25B_annulus | 1 < ‖(euc4ToEuc2Prod z).1‖} ⊆
        A₁.F '' {z ∈ cdx25B_annulus | 1 < ‖(euc4ToEuc2Prod z).1‖} ∪ V_mid ∪ A₂.F '' cdx25B_annulus := by
  obtain ⟨A_out, hIn, hOut, hAnn, hOpen⟩ := cdx25B2_join_annuli A₁ A₂ hV_open hSeam hDisj hRoom
  refine ⟨A_out, hIn, hOut, hAnn, hOpen, ?_⟩
  rintro y ⟨z, ⟨hzA, hz1⟩, rfl⟩
  rcases hAnn ⟨z, hzA, rfl⟩ with (⟨w, hwA, hwEq⟩ | hVm) | hA2
  · by_cases hw1 : 1 < ‖(euc4ToEuc2Prod w).1‖
    · exact Or.inl (Or.inl ⟨w, ⟨hwA, hw1⟩, hwEq⟩)
    · exfalso
      have hw_eq1 : ‖(euc4ToEuc2Prod w).1‖ = 1 := le_antisymm (not_lt.mp hw1) hwA.1
      obtain ⟨q, rfl⟩ := cdx25B2_at_radius 1 zero_lt_one hw_eq1 hwA.2.2
      have hq_mem : handleToEuc4 q.1 ∈ cdx25B_annulus := by
        simpa [handleToEuc4, one_smul] using cdx25B2_param_mem le_rfl (by norm_num) q
      have hq_eq : A_out.F (handleToEuc4 q.1) = A_out.F z := by
        rw [hIn q]; simpa [handleToEuc4, one_smul] using hwEq
      have hz_eq := A_out.hinj hq_mem hzA hq_eq
      have hnorm := congrArg (fun x => ‖(euc4ToEuc2Prod x).1‖) hz_eq
      simp only [handleToEuc4, euc4ToEuc2Prod_euc2ProdToEuc4, mem_sphere_zero_iff_norm.mp q.2] at hnorm
      linarith
  · exact Or.inl (Or.inr hVm)
  · exact Or.inr hA2

/-- **3-Segment Link-B Regular-Annulus Chain Joiner (`sub24_08D_join_three_regular_annuli`)**:
Joins `A_flank` (base puncture rim → `#235`/shell entry) + `A_ext` (`Sub24Prot_04D` / `SwPosGenus_03`
exterior tube) + `A_pole` (pole-to-donor receiving collar) inside open junction rooms `V₁, V₂` into
ONE single `A_full : Cdx25B2RegularAnnulus M` ready for `Sub24_08B` / `Sub24_08C`! -/
theorem sub24_08D_join_three_regular_annuli
    (A_flank A_ext A_pole : Cdx25B2RegularAnnulus M) {V₁ V₂ : Set M}
    (hV₁ : IsOpen V₁) (hV₂ : IsOpen V₂)
    (hSeam₁₂ : ∀ q : attachingRegion,
      A_flank.F (euc2ProdToEuc4 ((3 / 2 : ℝ) • q.1.1.1, q.1.2.1)) = A_ext.F (handleToEuc4 q.1))
    (hSeam₂₃ : ∀ q : attachingRegion,
      A_ext.F (euc2ProdToEuc4 ((3 / 2 : ℝ) • q.1.1.1, q.1.2.1)) = A_pole.F (handleToEuc4 q.1))
    (hDisj₁₂ : Disjoint (A_flank.F '' cdx25B_openAnnulus) (A_ext.F '' cdx25B_annulus))
    (hDisj₁₃ : Disjoint (A_flank.F '' cdx25B_annulus ∪ V₁) (A_pole.F '' cdx25B_annulus))
    (hDisj₂₃ : Disjoint (A_ext.F '' cdx25B_openAnnulus) (A_pole.F '' cdx25B_annulus))
    (hRoom₁ : ∀ q : attachingRegion, A_ext.F (handleToEuc4 q.1) ∈ V₁)
    (hRoom₂ : ∀ q : attachingRegion, A_pole.F (handleToEuc4 q.1) ∈ V₂) :
    ∃ A_full : Cdx25B2RegularAnnulus M,
      (∀ q : attachingRegion, A_full.F (handleToEuc4 q.1) = A_flank.F (handleToEuc4 q.1)) ∧
      (∀ q : attachingRegion,
        A_full.F (euc2ProdToEuc4 ((3 / 2 : ℝ) • q.1.1.1, q.1.2.1)) =
          A_pole.F (euc2ProdToEuc4 ((3 / 2 : ℝ) • q.1.1.1, q.1.2.1))) ∧
      A_full.F '' cdx25B_annulus ⊆
        (A_flank.F '' cdx25B_annulus ∪ V₁ ∪ A_ext.F '' cdx25B_annulus) ∪ V₂ ∪ A_pole.F '' cdx25B_annulus ∧
      A_full.F '' cdx25B_openAnnulus ⊆
        (A_flank.F '' cdx25B_annulus ∪ V₁ ∪ A_ext.F '' cdx25B_annulus) ∪ V₂ ∪ A_pole.F '' cdx25B_openAnnulus ∧
      A_full.F '' {z ∈ cdx25B_annulus | 1 < ‖(euc4ToEuc2Prod z).1‖} ⊆
        (A_flank.F '' {z ∈ cdx25B_annulus | 1 < ‖(euc4ToEuc2Prod z).1‖} ∪ V₁ ∪ A_ext.F '' cdx25B_annulus) ∪
          V₂ ∪ A_pole.F '' cdx25B_annulus := by
  obtain ⟨A₁₂, hIn₁₂, hOut₁₂, hAnn₁₂, hOpen₁₂, hStrict₁₂⟩ :=
    sub24_08D_join_two_regular_annuli A_flank A_ext hV₁ hSeam₁₂ hDisj₁₂ hRoom₁
  have hDisj₁₂_3 : Disjoint (A₁₂.F '' cdx25B_openAnnulus) (A_pole.F '' cdx25B_annulus) :=
    (hDisj₁₃.union_left hDisj₂₃).mono_left hOpen₁₂
  obtain ⟨A_full, hIn, hOut, hAnn, hOpen, hStrict⟩ :=
    sub24_08D_join_two_regular_annuli A₁₂ A_pole hV₂
      (fun q => (hOut₁₂ q).trans (hSeam₂₃ q)) hDisj₁₂_3 hRoom₂
  refine ⟨A_full, fun q => (hIn q).trans (hIn₁₂ q), hOut, ?_, ?_, ?_⟩
  · exact hAnn.trans (union_subset_union_left _ (union_subset_union_left _ hAnn₁₂))
  · exact hOpen.trans (union_subset_union_left _ (union_subset_union_left _ hAnn₁₂))
  · exact hStrict.trans (union_subset_union_left _ (union_subset_union_left _ hStrict₁₂))

end ChainAnnulusJoin

/-! ## Section 2: Positive-Branch `2n`-Arm Tube Closure → `CdxSolUltraHalfBranch` & `SwV3BSub32P1Good`/`P2Good` -/

section PositiveBranchToP1P2

variable {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
  {r : M → HalfLine} {K : Set M} {ι : Type} {η_fill : ControlRadius}
  {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius (stage4TwoRoundEta_v4 η_fill)) K ι}
  {Qv : P1APreparedStage3Output_v5 (stage4TwoRoundEta_v4 η_fill) P}
  {hLift : SwarmCliffordModelLiftEq_v5 Qv}
  {outCaps : Sub24OutwardCaps Qv hLift}
  {S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift}
  {sep : Extra05Round1SeparatedCapsV2 η_fill Qv hLift outCaps S1}

/-- **1-Call Positive-Branch Link-B Closure → `CdxSolUltraHalfBranch (sep := sep) x`**:
Feeds ONE positive-crossing `.parallelTorus` branch's punctured base cap `C` (`g ≥ 1` punctures,
`GPT-V3B-38` convex signed-wall fiber-image patches) + `g` pairwise-disjoint full Link-B regular
tubes `A j` + thinned donor tori `T_map j` + both-sides donor top caps `(CA j, CB j)` straight
through compiled `Sub24_08C` (at `R_out = 1/2`, zero `hseam_open` germ needed!) + automatic
`extra05E_sub25_fullBranch_small` into literal `CdxSolUltraHalfBranch (sep := sep) x`! -/
theorem sub24_08D_positiveBranch_halfBranch_of_tubeArms
    (hCorner_pw : Pairwise fun k₁ k₂ : Qv.Q.S.κ =>
      Disjoint (Qv.Q.cornerChart k₁).chart.imgBall (Qv.Q.cornerChart k₂).chart.imgBall)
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
    -- `m` pairwise-disjoint real-chart signed-wall patches (`GPT-V3B-38` fiber-image + convex bad set)
    {m : ℕ} (w : Fin m → Euc 2) (r_bad R_bad : Fin m → ℝ)
    (hr0 : ∀ i, 0 < r_bad i) (hrR : ∀ i, r_bad i < R_bad i)
    (hw_in : ∀ i, ‖w i‖ + R_bad i < R_src)
    (hw_disj : Pairwise fun i₁ i₂ => R_bad i₁ + R_bad i₂ < ‖w i₁ - w i₂‖)
    (hw_avoid_col : ∀ (i : Fin m) (j : Fin g), R_bad i + (1 + ε j) * δ j < ‖w i - u j‖)
    (l_of : Fin m → Qv.Q.S.κ) (θ_of θ₀_of e_of : Fin m → ℝ)
    (hθ_of : ∀ i, |θ_of i| ≤ 3 / 4) (he_of : ∀ i, |e_of i| ≤ 1 / 4)
    (ru_of ww_of : Fin m → Euc 2 → ℝ)
    (hru_pos : ∀ i u', u' ∈ closedBall (w i) (r_bad i) → 0 < ru_of i u')
    (hru_le : ∀ i u', u' ∈ closedBall (w i) (r_bad i) → ru_of i u' ≤ 3 / 2)
    (hww_le : ∀ i u', u' ∈ closedBall (w i) (r_bad i) → |ww_of i u'| ≤ 2)
    (hPatch_fiberImg : ∀ i u', u' ∈ closedBall (w i) (r_bad i) → ∀ v : ClosedD2,
      ∃ n : ClosedD2, C.disc.extMap (euc2ProdToEuc4 (u', v.1)) =
        swCaseAAltRealWallChart Qv (l_of i) (θ_of i) (θ₀_of i) (e_of i)
          (WithLp.toLp 2 ![ru_of i u', ww_of i u', n.1 0, n.1 1]))
    (hBad_conv : ∀ i : Fin m, Convex ℝ
      {u' : Euc 2 | u' ∈ closedBall (w i) (r_bad i) ∧
        ru_of i u' = 1 ∧ ww_of i u' ^ 2 + Real.sin (θ_of i) ^ 2 ≤ 1})
    (hOutside_clear : ∀ (u' : Euc 2), ‖u'‖ < 1 →
      (∀ j : Fin g, δ j ≤ ‖u' - u j‖) →
      (∀ i : Fin m, u' ∉ closedBall (w i) (r_bad i)) →
      ∀ v : ClosedD2, C.disc.extMap (euc2ProdToEuc4 (u', v.1)) ∉ v6StepDKbB Qv)
    -- `g` full Link-B tubes + donor tori + smoothing rooms + top caps
    (A : Fin g → Cdx25B2RegularAnnulus M)
    (T_map : Fin g → Euc4 → M) (U_T : Fin g → Set Euc4)
    (hUT_open : ∀ j, IsOpen (U_T j))
    (hT_cd : ∀ j, ContMDiffOn (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ (T_map j) (U_T j))
    (hT_bij : ∀ j, ∀ z ∈ U_T j, Function.Bijective (fderiv ℝ (chartAt Euc4 (T_map j z) ∘ T_map j) z))
    (hT_dom : ∀ j, modelPuncturedTorus4D ⊆ U_T j)
    (hT_inj : ∀ j, Set.InjOn (T_map j) modelPuncturedTorus4D)
    (hRim_in : ∀ (j : Fin g) (q : attachingRegion),
      (A j).F (handleToEuc4 q.1) = C.disc.extMap (euc2ProdToEuc4 (u j + δ j • q.1.1.1, q.1.2.1)))
    (hRim_out : ∀ (j : Fin g) (q : attachingRegion),
      (A j).F (euc2ProdToEuc4 ((3 / 2 : ℝ) • q.1.1.1, q.1.2.1)) =
        T_map j (torusChordMap (euc2ProdToEuc4 ((1 / 4 : ℝ) • q.1.1.1, q.1.2.1))))
    (V_in V_out : Fin g → Set M)
    (hVin_open : ∀ j, IsOpen (V_in j))
    (hVin_rim : ∀ (j : Fin g) (q : attachingRegion),
      C.disc.extMap (euc2ProdToEuc4 (u j + δ j • q.1.1.1, q.1.2.1)) ∈ V_in j)
    (hVout_open : ∀ j, IsOpen (V_out j))
    (hVout_rim : ∀ (j : Fin g) (q : attachingRegion),
      T_map j (torusChordMap (euc2ProdToEuc4 ((1 / 4 : ℝ) • q.1.1.1, q.1.2.1))) ∈ V_out j)
    (hDisj_A_T : ∀ j, Disjoint ((A j).F '' cdx25B_openAnnulus ∪ V_in j) (T_map j '' modelPuncturedTorus4D))
    (hDisj_tube_base : ∀ j,
      Disjoint ((A j).F '' {z ∈ cdx25B_annulus | 1 < ‖(euc4ToEuc2Prod z).1‖} ∪ V_out j ∪
        T_map j '' modelPuncturedTorus4D)
        (C.disc.extMap '' (handleToEuc4 '' {p : StandardHandle | ∀ l : Fin g, δ l ≤ ‖(p.1 : Euc 2) - u l‖})))
    (hArm_pw : Pairwise fun j₁ j₂ : Fin g =>
      Disjoint ((A j₁).F '' cdx25B_annulus ∪ V_in j₁ ∪ V_out j₁ ∪ T_map j₁ '' modelPuncturedTorus4D)
        ((A j₂).F '' cdx25B_annulus ∪ V_in j₂ ∪ V_out j₂ ∪ T_map j₂ '' modelPuncturedTorus4D))
    (hArm_K : ∀ j, Disjoint ((A j).F '' cdx25B_annulus ∪ V_in j ∪ V_out j ∪ T_map j '' modelPuncturedTorus4D)
      (stage3WhitneyObstacle P Qv.Q.S.F'))
    (hArm_wall : ∀ j, Disjoint ((A j).F '' cdx25B_annulus ∪ V_in j ∪ V_out j ∪ T_map j '' modelPuncturedTorus4D)
      (v6StepDKbB Qv))
    (hArm_ownS1 : ∀ j, Disjoint ((A j).F '' cdx25B_annulus ∪ V_in j ∪ V_out j ∪ T_map j '' modelPuncturedTorus4D)
      (S1.T x.1).stage.toThickened.thickening)
    -- Donor top caps (`bA j, bB j` matching `T_map j (torusBasisAMap/BMap p)`)
    (bA bB : Fin g → FramedDiskBoundary M (stage3WhitneyObstacle P Qv.Q.S.F'))
    (hbA_eq : ∀ j (p : attachingRegion), (bA j).map p = T_map j (torusBasisAMap p))
    (hbB_eq : ∀ j (p : attachingRegion), (bB j).map p = T_map j (torusBasisBMap p))
    (CA : ∀ j, SmoothCap4D (bA j)) (CB : ∀ j, SmoothCap4D (bB j))
    (hCA_disj : ∀ j, Disjoint ((CA j).disc.framing '' {p : StandardHandle | (p.1 : Euc 2) ∈ OpenD2})
      (C.disc.framing '' {p : StandardHandle | ∀ l : Fin g, δ l ≤ ‖(p.1 : Euc 2) - u l‖} ∪
        ⋃ l : Fin g, ((A l).F '' cdx25B_annulus ∪ V_in l ∪ V_out l ∪ T_map l '' modelPuncturedTorus4D)))
    (hCB_disj : ∀ j, Disjoint ((CB j).disc.framing '' {p : StandardHandle | (p.1 : Euc 2) ∈ OpenD2})
      (C.disc.framing '' {p : StandardHandle | ∀ l : Fin g, δ l ≤ ‖(p.1 : Euc 2) - u l‖} ∪
        ⋃ l : Fin g, ((A l).F '' cdx25B_annulus ∪ V_in l ∪ V_out l ∪ T_map l '' modelPuncturedTorus4D)))
    (hCA_fin : ∀ j, (CA j).disc.doublePoints.Finite)
    (hCB_fin : ∀ j, (CB j).disc.doublePoints.Finite)
    (hCA_good : ∀ j, CdxUltra25TopCapGood (sep := sep) (CA j))
    (hCB_good : ∀ j, CdxUltra25TopCapGood (sep := sep) (CB j))
    -- Branch-level body diameter & Stage-1/collar/dualCore/crescent clearance on the carrier upper bound
    (hBody_small : HasControlDiameter r (extra05E_r1BodyRadius η_fill)
      (C.disc.framing '' {p : StandardHandle | ∀ j : Fin g, δ j ≤ ‖(p.1 : Euc 2) - u j‖} ∪
       ⋃ j : Fin g, ((A j).F '' cdx25B_annulus ∪ V_in j ∪ V_out j ∪ T_map j '' modelPuncturedTorus4D)))
    (hBody_forS1 : ∀ l : Qv.Q.S.κ, x.1 ≠ l →
      Disjoint (C.disc.framing '' {p : StandardHandle | ∀ j : Fin g, δ j ≤ ‖(p.1 : Euc 2) - u j‖} ∪
        ⋃ j : Fin g, ((A j).F '' cdx25B_annulus ∪ V_in j ∪ V_out j ∪ T_map j '' modelPuncturedTorus4D))
        (S1.T l).stage.toThickened.thickening)
    (hBody_locFill : Disjoint
      (C.disc.framing '' {p : StandardHandle | ∀ j : Fin g, δ j ≤ ‖(p.1 : Euc 2) - u j‖} ∪
        ⋃ j : Fin g, ((A j).F '' cdx25B_annulus ∪ V_in j ∪ V_out j ∪ T_map j '' modelPuncturedTorus4D))
      (s2bLocalFillGropeUnion S1))
    (hBody_ownCol : Disjoint
      (C.disc.framing '' {p : StandardHandle | ∀ j : Fin g, δ j ≤ ‖(p.1 : Euc 2) - u j‖} ∪
        ⋃ j : Fin g, ((A j).F '' cdx25B_annulus ∪ V_in j ∪ V_out j ∪ T_map j '' modelPuncturedTorus4D))
      ((Qv.Q.S.outerCollar x.1).collarMap '' outerCollarClosedHalf))
    (hBody_forCol : ∀ l : Qv.Q.S.κ, x.1 ≠ l →
      Disjoint (C.disc.framing '' {p : StandardHandle | ∀ j : Fin g, δ j ≤ ‖(p.1 : Euc 2) - u j‖} ∪
        ⋃ j : Fin g, ((A j).F '' cdx25B_annulus ∪ V_in j ∪ V_out j ∪ T_map j '' modelPuncturedTorus4D))
        (Set.range (Qv.Q.S.outerCollar l).collarMap))
    (hBody_exact : ∀ m' : Qv.Q.S.κ,
      Disjoint (C.disc.framing '' {p : StandardHandle | ∀ j : Fin g, δ j ≤ ‖(p.1 : Euc 2) - u j‖} ∪
        ⋃ j : Fin g, ((A j).F '' cdx25B_annulus ∪ V_in j ∪ V_out j ∪ T_map j '' modelPuncturedTorus4D))
        (SwarmV5.swarmRound2ExactDualCore Qv m' (sep.M_B1 m')))
    (hBody_cres : ∀ m' : Qv.Q.S.κ,
      Disjoint (C.disc.framing '' {p : StandardHandle | ∀ j : Fin g, δ j ≤ ‖(p.1 : Euc 2) - u j‖} ∪
        ⋃ j : Fin g, ((A j).F '' cdx25B_annulus ∪ V_in j ∪ V_out j ∪ T_map j '' modelPuncturedTorus4D))
        ((Qv.Q.cornerChart m').chart.scaledEmbed '' v0ModelArchedCrescent))
    (hOpen_S1 : ∀ l : Qv.Q.S.κ,
      Disjoint ((⋃ j : Fin g, (CA j).disc.framing '' {p : StandardHandle | (p.1 : Euc 2) ∈ OpenD2}) ∪
        (⋃ j : Fin g, (CB j).disc.framing '' {p : StandardHandle | (p.1 : Euc 2) ∈ OpenD2}))
        (S1.T l).stage.toThickened.thickening)
    (hOpen_locFill : Disjoint
      ((⋃ j : Fin g, (CA j).disc.framing '' {p : StandardHandle | (p.1 : Euc 2) ∈ OpenD2}) ∪
       (⋃ j : Fin g, (CB j).disc.framing '' {p : StandardHandle | (p.1 : Euc 2) ∈ OpenD2}))
      (s2bLocalFillGropeUnion S1))
    (hOpen_ownCol : Disjoint
      ((⋃ j : Fin g, (CA j).disc.framing '' {p : StandardHandle | (p.1 : Euc 2) ∈ OpenD2}) ∪
       (⋃ j : Fin g, (CB j).disc.framing '' {p : StandardHandle | (p.1 : Euc 2) ∈ OpenD2}))
      ((Qv.Q.S.outerCollar x.1).collarMap '' outerCollarClosedHalf))
    (hOpen_forCol : ∀ l : Qv.Q.S.κ, x.1 ≠ l →
      Disjoint ((⋃ j : Fin g, (CA j).disc.framing '' {p : StandardHandle | (p.1 : Euc 2) ∈ OpenD2}) ∪
        (⋃ j : Fin g, (CB j).disc.framing '' {p : StandardHandle | (p.1 : Euc 2) ∈ OpenD2}))
        (Set.range (Qv.Q.S.outerCollar l).collarMap)) :
    ∃ B : CdxSolUltraHalfBranch (sep := sep) x,
      CdxAstraV3BStagePaths B.1.stage (v6StepDKbB Qv) ∧
      B.1.bodyCarrier ⊆
        (C.disc.framing '' {p : StandardHandle | ∀ j : Fin g, δ j ≤ ‖(p.1 : Euc 2) - u j‖} ∪
         ⋃ j : Fin g, ((A j).F '' cdx25B_annulus ∪ V_in j ∪ V_out j ∪ T_map j '' modelPuncturedTorus4D)) ∧
      B.1.openCapsCarrier =
        ((⋃ j : Fin g, (CA j).disc.framing '' {p : StandardHandle | (p.1 : Euc 2) ∈ OpenD2}) ∪
         (⋃ j : Fin g, (CB j).disc.framing '' {p : StandardHandle | (p.1 : Euc 2) ∈ OpenD2})) := by
  have hb_sub : Set.range (extra05E_sub25_parBdry x).map ⊆ (S1.T x.1).stage.toThickened.thickening := by
    rcases x with ⟨k, ⟨j | j, h⟩⟩
    · exact (S1.T k).stage.toThickened.basisA_subset j
    · exact (S1.T k).stage.toThickened.basisB_subset j
  obtain ⟨G, hV3B, hPaths, hBodySub, hOpenEq, hSeam, hFinA, hFinB, hGoodA, hGoodB⟩ :=
    sub24_08C_tubeGrope1_of_convexFiberImages (sep := sep) hCorner_pw hb_sub C hg hRsrc0 hRsrc1
      (R_out := 1 / 2) (by norm_num) (by norm_num) u δ ε hδ0 hε0 hε_le hu_col_in hu_col_disj
      hC_inj hC_punc_lower w r_bad R_bad hr0 hrR hw_in hw_disj hw_avoid_col l_of θ_of θ₀_of e_of
      hθ_of he_of ru_of ww_of hru_pos hru_le hww_le hPatch_fiberImg hBad_conv hOutside_clear
      A T_map U_T hUT_open hT_cd hT_bij hT_dom hT_inj hRim_in hRim_out V_in V_out hVin_open
      hVin_rim hVout_open hVout_rim hDisj_A_T hDisj_tube_base hArm_pw hArm_K hArm_wall hArm_ownS1
      bA bB hbA_eq hbB_eq CA CB hCA_disj hCB_disj hCA_fin hCB_fin hCA_good hCB_good
  -- Derive full-branch `swarmGuidePieceRadius` diameter automatically from `hBody_small` + `hGoodA/hGoodB`!
  have hG_body_small : HasControlDiameter r (extra05E_r1BodyRadius η_fill) G.bodyCarrier :=
    hBody_small.mono hBodySub
  have hG_full_small : HasControlDiameter r (SwarmV5.swarmGuidePieceRadius η_fill)
      (G.bodyCarrier ∪ G.openCapsCarrier) := by
    let C_top : Fin G.stage.toThickened.genus ⊕ Fin G.stage.toThickened.genus → Set M :=
      Sum.elim (fun i => Set.range (G.childA i).disc.framing) (fun i => Set.range (G.childB i).disc.framing)
    have hC_diam : ∀ i, HasControlDiameter r (extra05_r1CapRadius η_fill) (C_top i) := by
      rintro (i | i)
      · exact (hGoodA i).1
      · exact (hGoodB i).1
    have hBC : ∀ i, (G.bodyCarrier ∩ C_top i).Nonempty := by
      rw [SwarmV5.swarmGuide_height1_bodyCarrier_eq G]
      rintro (i | i)
      · exact ⟨(G.stage.toThickened.basisA i).map extra05E_baseAttPt,
          G.stage.toThickened.basisA_subset i ⟨extra05E_baseAttPt, rfl⟩,
          ⟨extra05E_baseAttPt.1, (G.childA i).disc.agrees_boundary extra05E_baseAttPt⟩⟩
      · exact ⟨(G.stage.toThickened.basisB i).map extra05E_baseAttPt,
          G.stage.toThickened.basisB_subset i ⟨extra05E_baseAttPt, rfl⟩,
          ⟨extra05E_baseAttPt.1, (G.childB i).disc.agrees_boundary extra05E_baseAttPt⟩⟩
    refine (extra05E_sub25_fullBranch_small η_fill hG_body_small hC_diam hBC).2.mono ?_
    refine union_subset subset_union_left (union_subset ?_ ?_)
    · exact iUnion_subset fun i =>
        (Set.image_subset_range _ _).trans ((Set.subset_iUnion C_top (.inl i)).trans subset_union_right)
    · exact iUnion_subset fun i =>
        (Set.image_subset_range _ _).trans ((Set.subset_iUnion C_top (.inr i)).trans subset_union_right)
  refine ⟨⟨G, hSeam, hV3B, hFinA, hFinB, hGoodA, hGoodB, hG_body_small, hG_full_small,
    fun l hl => (hBody_forS1 l hl).mono_left hBodySub,
    (hBody_locFill.mono_left hBodySub).union_left (hOpenEq ▸ hOpen_locFill),
    fun l => hOpenEq ▸ hOpen_S1 l,
    (hBody_ownCol.mono_left hBodySub).union_left (hOpenEq ▸ hOpen_ownCol),
    fun l hl => (hBody_forCol l hl).mono_left hBodySub |>.union_left (hOpenEq ▸ hOpen_forCol l hl),
    fun m' => (hBody_exact m').mono_left hBodySub,
    fun m' => (hBody_cres m').mono_left hBodySub⟩, hPaths, hBodySub, hOpenEq⟩

/-- **Global Mixed-Selection Closure into `SwV3BSub32P1Good`, `SwV3BSub32P2Good`, and `CdxAstraV3BControlledInvariant`**:
Given positive-crossing branches `Bpos : ∀ x : {x // Sel.P x ≠ ∅}, CdxSolUltraHalfBranch (sep := sep) x.1`
(produced per branch by `sub24_08D_positiveBranch_halfBranch_of_tubeArms`!) together with a closed
dynamic envelope `Z` clearing the zero-puncture original cores & attaching rims (e.g., from compiled
`CdxSolUltra_03H`), automatically constructs ALL zero-puncture branches via `CdxSolUltra_03F/03G` and
discharges:
1. ALL 10 fields of **`SwV3BSub32_02.SwV3BSub32P1Good sep st`**,
2. ALL 9 fields of **`SwV3BSub32_02.SwV3BSub32P2Good sep st CA CB`**, and
3. literal **`∃ S2, CdxAstraV3BControlledInvariant η_fill Qv hLift S1 S2`**! -/
theorem sub24_08D_P1P2_and_controlledInvariant_of_positiveBranches
    {G : Extra05EGenericCapFamily (extra05E_sub25_parBdry (S1 := S1) (hG_eq := sep.hG_eq))
      (extra05E_sub25_initCap sep) P.orient
      (extra05E_sub25_Zopen Qv S1) (extra05E_sub25_Zcore sep)}
    (hFull : SwarmP1AStage3ExtraFull (stage4TwoRoundEta_v4 η_fill) P Qv hLift)
    (probe : Sub24ForeignBaseProbe Qv hLift)
    {ε : SwarmV5.SwarmV4CapLabel Qv → ℝ}
    (hClear : V0Stage1ClearV3_ClosedLoc ε
      ((outCaps.toF3S2.clean.carrierUnion ∪ probe.Z_probe ∪ extra05E_crescentUnion Qv) ∪
        cdxUltra25B_angularReserveUnion Qv) S1)
    (Sel : Extra05EPunctureSelection G)
    (Bpos : ∀ x : {x : SwarmV5.SwarmOblig2BParBranchIdx S1 sep.hG_eq // Sel.P x ≠ ∅},
      CdxSolUltraHalfBranch (sep := sep) x.1)
    (hPosPW : Pairwise (Disjoint on fun x => (Bpos x).1.bodyCarrier))
    (hPosOpen : ∀ x y, x ≠ y → Disjoint (Bpos x).1.openCapsCarrier (Bpos y).1.bodyCarrier)
    (Z : Set M) (hZ : IsClosed Z)
    (hPosZ : ∀ x, (Bpos x).1.bodyCarrier ∪ (Bpos x).1.openCapsCarrier ⊆ Z)
    (hZCore : ∀ x, Sel.P x = ∅ → Disjoint (Set.range (G.C x).disc.core) Z)
    (hZBdy : ∀ x, Sel.P x = ∅ → Disjoint (Set.range (extra05E_sub25_parBdry x).map) Z) :
    (∃ (st : ∀ x : SwarmV5.SwarmOblig2BParBranchIdx S1 sep.hG_eq,
        SmoothModelSurfaceStage4D (extra05E_sub25_parBdry x))
      (CA : ∀ x (j₂ : Fin (st x).toThickened.genus), SmoothCap4D ((st x).toThickened.basisA j₂))
      (CB : ∀ x (j₂ : Fin (st x).toThickened.genus), SmoothCap4D ((st x).toThickened.basisB j₂)),
      SwV3BSub32P1Good sep st ∧ SwV3BSub32P2Good sep st CA CB) ∧
    (∃ S2 : SwarmV5.SwarmTorusStage2BranchHandoff S1 (SwarmV5.swarmGuidePieceRadius η_fill),
      CdxAstraV3BControlledInvariant η_fill Qv hLift S1 S2) := by
  classical
  let I := SwarmV5.SwarmOblig2BParBranchIdx S1 sep.hG_eq
  let I0 := {x : I // Sel.P x = ∅}
  let I1 := {x : I // Sel.P x ≠ ∅}
  have hc := (v0Stage1ClearV3_closedLoc_mono_Z Set.subset_union_left hClear).1
  obtain ⟨E, hEPW, _, hEZ, _, hEOpen⟩ := cdxSolUltra_simultaneous_emptyBranch_embedded
    hFull probe hc.1 hc.2.1 Sel Z hZ hZCore hZBdy
  choose B0 hB0 using fun x : I0 => cdxSolUltra_halfBranch_of_embedded x.1 (E x) (hEOpen x)
  let B (x : I) : CdxSolUltraHalfBranch (sep := sep) x :=
    if h : Sel.P x = ∅ then B0 ⟨x, h⟩ else Bpos ⟨x, h⟩
  have hBzero (x : I) (h : Sel.P x = ∅) : B x = B0 ⟨x, h⟩ := dite_eq_left h
  have hBpos (x : I) (h : Sel.P x ≠ ∅) : B x = Bpos ⟨x, h⟩ := dite_eq_right h
  have hBodyEq (x : I) : (B x).1.stage.toThickened.thickening = (B x).1.bodyCarrier :=
    (SwarmV5.swarmGuide_height1_bodyCarrier_eq (B x).1).symm
  have cross00 (x y : I0) (hne : x ≠ y) :
      Disjoint ((B0 x).1.bodyCarrier ∪ (B0 x).1.openCapsCarrier)
        ((B0 y).1.bodyCarrier ∪ (B0 y).1.openCapsCarrier) :=
    (hEPW hne).mono (hB0 x) (hB0 y)
  have cross01 (x : I0) (y : I1) :
      Disjoint ((B0 x).1.bodyCarrier ∪ (B0 x).1.openCapsCarrier)
        ((Bpos y).1.bodyCarrier ∪ (Bpos y).1.openCapsCarrier) :=
    (hEZ x).mono (hB0 x) (hPosZ y)
  have hPw : Pairwise fun x y : I => Disjoint (B x).1.bodyCarrier (B y).1.bodyCarrier := fun x y hne => by
    dsimp only
    by_cases hx : Sel.P x = ∅ <;> by_cases hy : Sel.P y = ∅
    · rw [hBzero x hx, hBzero y hy]
      exact (cross00 ⟨x, hx⟩ ⟨y, hy⟩ fun h => hne (congrArg Subtype.val h)).mono
        subset_union_left subset_union_left
    · rw [hBzero x hx, hBpos y hy]
      exact (cross01 ⟨x, hx⟩ ⟨y, hy⟩).mono subset_union_left subset_union_left
    · rw [hBpos x hx, hBzero y hy]
      exact (cross01 ⟨y, hy⟩ ⟨x, hx⟩).symm.mono subset_union_left subset_union_left
    · rw [hBpos x hx, hBpos y hy]
      exact hPosPW fun h => hne (congrArg Subtype.val h)
  have hOp : ∀ x y : I, Disjoint (B x).1.openCapsCarrier (B y).1.bodyCarrier := fun x y => by
    by_cases hxy : x = y
    · subst hxy
      exact Disjoint.union_left
        (Set.disjoint_iUnion_left.2 fun j => (B x).1.child_openCaps_disj_body (.inl j))
        (Set.disjoint_iUnion_left.2 fun j => (B x).1.child_openCaps_disj_body (.inr j))
    · by_cases hx : Sel.P x = ∅ <;> by_cases hy : Sel.P y = ∅
      · rw [hBzero x hx, hBzero y hy]
        exact (cross00 ⟨x, hx⟩ ⟨y, hy⟩ fun h => hxy (congrArg Subtype.val h)).mono
          subset_union_right subset_union_left
      · rw [hBzero x hx, hBpos y hy]
        exact (cross01 ⟨x, hx⟩ ⟨y, hy⟩).mono subset_union_right subset_union_left
      · rw [hBpos x hx, hBzero y hy]
        exact (cross01 ⟨y, hy⟩ ⟨x, hx⟩).symm.mono subset_union_right subset_union_left
      · rw [hBpos x hx, hBpos y hy]
        exact hPosOpen ⟨x, hx⟩ ⟨y, hy⟩ fun h => hxy (congrArg Subtype.val h)
  refine ⟨⟨fun x => (B x).1.stage, fun x => (B x).1.childA, fun x => (B x).1.childB,
    { hV3B := fun x => by
        rcases (B x).2 with ⟨_, hV3B, _⟩
        exact swRootWire_stagePaths_of_sub24_07B (by norm_num : (1 / 2 : ℝ) ≤ 3 / 4) hV3B
      hSeam := fun x => by
        rcases (B x).2 with ⟨hSeam, _⟩
        rw [hBodyEq x]; exact hSeam
      hBody_pw := fun x y hne => by
        dsimp only; rw [hBodyEq x, hBodyEq y]; exact hPw hne
      hBody_disj_foreign_stage1 := fun x l hl => by
        rcases (B x).2 with ⟨_, _, _, _, _, _, _, _, hForS1, _⟩
        rw [hBodyEq x]; exact hForS1 l hl
      hBody_disj_localFill := fun x => by
        rcases (B x).2 with ⟨_, _, _, _, _, _, _, _, _, hLocFill, _⟩
        rw [hBodyEq x]; exact hLocFill.mono_left subset_union_left
      hBody_ownCollar := fun x => by
        rcases (B x).2 with ⟨_, _, _, _, _, _, _, _, _, _, _, hOwnCol, _⟩
        rw [hBodyEq x]; exact hOwnCol.mono_left subset_union_left
      hBody_foreignCollar := fun x l hl => by
        rcases (B x).2 with ⟨_, _, _, _, _, _, _, _, _, _, _, _, hForCol, _⟩
        rw [hBodyEq x]; exact (hForCol l hl).mono_left subset_union_left
      hBody_exact := fun x m => by
        rcases (B x).2 with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, hExact, _⟩
        rw [hBodyEq x]; exact hExact m
      hBody_crescent := fun x m => by
        rcases (B x).2 with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, hCres⟩
        rw [hBodyEq x]; exact hCres m
      hBody_small := fun x => by
        rcases (B x).2 with ⟨_, _, _, _, _, _, hBodySmall, _⟩
        rw [hBodyEq x]; exact hBodySmall },
    { hFinA := fun x => by rcases (B x).2 with ⟨_, _, hFinA, _⟩; exact hFinA
      hFinB := fun x => by rcases (B x).2 with ⟨_, _, _, hFinB, _⟩; exact hFinB
      hGoodA := fun x => by rcases (B x).2 with ⟨_, _, _, _, hGoodA, _⟩; exact hGoodA
      hGoodB := fun x => by rcases (B x).2 with ⟨_, _, _, _, _, hGoodB, _⟩; exact hGoodB
      hOpen_disj_allParBodies := fun x y => by rw [hBodyEq y]; exact hOp x y
      hOpen_disj_stage1 := fun x l => by
        rcases (B x).2 with ⟨_, _, _, _, _, _, _, _, _, _, hOpenS1, _⟩; exact hOpenS1 l
      hOpen_disj_localFill := fun x => by
        rcases (B x).2 with ⟨_, _, _, _, _, _, _, _, _, hLocFill, _⟩
        exact hLocFill.mono_left subset_union_right
      hOpen_ownCollar := fun x => by
        rcases (B x).2 with ⟨_, _, _, _, _, _, _, _, _, _, _, hOwnCol, _⟩
        exact hOwnCol.mono_left subset_union_right
      hOpen_foreignCollar := fun x l hl => by
        rcases (B x).2 with ⟨_, _, _, _, _, _, _, _, _, _, _, _, hForCol, _⟩
        exact (hForCol l hl).mono_left subset_union_right }⟩,
    cdxSolUltra_controlledInvariant_of_positiveBranches hFull probe hClear Sel Bpos hPosPW hPosOpen
      Z hZ hPosZ hZCore hZBdy⟩

end PositiveBranchToP1P2

#print axioms sub24_08D_join_two_regular_annuli
#print axioms sub24_08D_join_three_regular_annuli
#print axioms sub24_08D_positiveBranch_halfBranch_of_tubeArms
#print axioms sub24_08D_P1P2_and_controlledInvariant_of_positiveBranches

end Poincare4DModern.Core
