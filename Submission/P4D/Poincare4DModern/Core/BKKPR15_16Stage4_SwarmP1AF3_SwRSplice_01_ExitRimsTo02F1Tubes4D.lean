/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_SwRSplice_01C_SeamOpenAnd02F1Receiver4D
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_CdxSolUltra_02_SpliceRimsTo02F1AndTopCaps4D
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_ChildALead_08_SelfHitV3BFinger4D
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_SwRootWire_04_EnrichedV3BControlledSupplyToHP1A_4D

set_option maxSynthPendingDepth 3

noncomputable section


/-!
# Final-Mile Upstream Splice (`SwRSplice_01`): Flank Exit Rims & `02F1` Exterior Tubes → Donor Handles & Top Caps
(`BKKPR15_16Stage4_SwarmP1AF3_SwRSplice_01_ExitRimsTo02F1Tubes4D`)
Zero-overlap final-mile splice strictly on compiled `.olean`s; `[propext, Classical.choice, Quot.sound]`.
-/

set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 4096

noncomputable section

namespace Poincare4DModern.Core

open Set Metric Topology Function Filter
open Poincare4DModern.DiffTop
open scoped Manifold ContDiff Classical RealInnerProductSpace

section Enriched02F1Splice

variable {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
  {r : M → HalfLine} {K : Set M} {ι : Type} {η_fill : ControlRadius}
  {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius (stage4TwoRoundEta_v4 η_fill)) K ι}
  {Qv : P1APreparedStage3Output_v5 (stage4TwoRoundEta_v4 η_fill) P}
  {hLift : SwarmCliffordModelLiftEq_v5 Qv}
  {S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift}
  {oc : Sub24OutwardCaps Qv hLift}
  {sep : Extra05Round1SeparatedCapsV2 η_fill Qv hLift oc S1}
  {G : Extra05EGenericCapFamily (s2bParBdry (S1 := S1) (hG_eq := sep.hG_eq))
    (s2bInitCap sep) P.orient (s2bZopen Qv S1) (s2bZcore sep)}
  {Sel : Extra05EPunctureSelection G}

/-- Zero-circularity `02F1` donor-handle + both-sides top-caps splice with `v6StepDKbB`-clear
`hTor_clear`, `openCapsAvoidAllBodies`, `doublePoints.Finite`, and `extra05E_r1BodyRadius` control. -/
theorem swRSplice_02F1_donor_handle_and_topCaps
    (D : CdxAstraV3BDonorFamily Sel) (p : S2BPuncIdx Sel) (b_q : Bool)
    (CA_ext : SmoothCap4D (sub25BInj_thinDonorBoundary (D.torus p) (by norm_num : (0 : ℝ) < 1 / 2)
      (by norm_num : (1 / 2 : ℝ) < 1) false))
    (CB_ext : SmoothCap4D (sub25BInj_thinDonorBoundary (D.torus p) (by norm_num : (0 : ℝ) < 1 / 2)
      (by norm_num : (1 / 2 : ℝ) < 1) true))
    (hCA_good : CdxUltra25TopCapGood (sep := sep) CA_ext)
    (hCB_good : CdxUltra25TopCapGood (sep := sep) CB_ext)
    (hCA_fin : CA_ext.disc.doublePoints.Finite)
    (hCB_fin : CB_ext.disc.doublePoints.Finite)
    (hCA_disj_D : Disjoint (CA_ext.disc.framing '' {q : StandardHandle | (q.1 : Euc 2) ∈ OpenD2})
      (((D.torus p).torusMap ∘ torusNormalScale (1 / 2)) '' modelPuncturedTorus4D))
    (hCB_disj_D : Disjoint (CB_ext.disc.framing '' {q : StandardHandle | (q.1 : Euc 2) ∈ OpenD2})
      (((D.torus p).torusMap ∘ torusNormalScale (1 / 2)) '' modelPuncturedTorus4D))
    {Z_allBodies : Set M}
    (hCA_disj_Zb : Disjoint (CA_ext.disc.framing '' {q : StandardHandle | (q.1 : Euc 2) ∈ OpenD2}) Z_allBodies)
    (hCB_disj_Zb : Disjoint (CB_ext.disc.framing '' {q : StandardHandle | (q.1 : Euc 2) ∈ OpenD2}) Z_allBodies)
    (A_ext : Cdx25B2RegularAnnulus M)
    (hOut : ∀ q : attachingRegion,
      A_ext.F (euc2ProdToEuc4 ((3 / 2 : ℝ) • q.1.1.1, q.1.2.1)) =
        (((D.torus p).torusMap ∘ torusNormalScale (1 / 2)) ∘ torusChordMap)
          (euc2ProdToEuc4 ((1 / 4 : ℝ) • tgReflX2D b_q q.1.1.1, q.1.2.1)))
    (hDisj_donor : Disjoint (A_ext.F '' cdx25B_openAnnulus)
      (((D.torus p).torusMap ∘ torusNormalScale (1 / 2)) '' modelPuncturedTorus4D))
    (hCA_disj_A : Disjoint (CA_ext.disc.framing '' {q : StandardHandle | (q.1 : Euc 2) ∈ OpenD2})
      (A_ext.F '' cdx25B_annulus))
    (hCB_disj_A : Disjoint (CB_ext.disc.framing '' {q : StandardHandle | (q.1 : Euc 2) ∈ OpenD2})
      (A_ext.F '' cdx25B_annulus))
    {N_room Z_obs : Set M}
    (hN_open : IsOpen N_room)
    (hN_small : HasControlDiameter r (extra05E_r1BodyRadius η_fill) N_room)
    (hA_N : A_ext.F '' cdx25B_annulus ⊆ N_room)
    (hD_N : ((D.torus p).torusMap ∘ torusNormalScale (1 / 2)) '' modelPuncturedTorus4D ⊆ N_room)
    (hZ_cl : IsClosed Z_obs)
    (hA_Z : Disjoint (A_ext.F '' cdx25B_annulus) (v0AllCapBdy Qv ∪ Z_obs))
    (hD_Z : Disjoint (((D.torus p).torusMap ∘ torusNormalScale (1 / 2)) '' modelPuncturedTorus4D) Z_obs) :
    let T := D.torus p
    let D_thin := (T.torusMap ∘ torusNormalScale (1 / 2)) '' modelPuncturedTorus4D
    let bA_thin := sub25BInj_thinDonorBoundary T (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (1 / 2 : ℝ) < 1) false
    let bB_thin := sub25BInj_thinDonorBoundary T (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (1 / 2 : ℝ) < 1) true
    ∃ (torusMap : Euc4 → M) (torusOpenDom : Set Euc4),
      IsOpen torusOpenDom ∧
      modelPuncturedTorus4D ⊆ torusOpenDom ∧
      ContMDiffOn (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ torusMap torusOpenDom ∧
      (∀ z ∈ torusOpenDom, Function.Bijective (fderiv ℝ (chartAt Euc4 (torusMap z) ∘ torusMap) z)) ∧
      Set.InjOn torusMap modelPuncturedTorus4D ∧
      (∀ q : attachingRegion,
        A_ext.F (handleToEuc4 q.1) =
          torusMap (torusThickMap
            (SwarmV5.swarmNeckSeamParam b_q ⟨q.1.1.1, q.2⟩).1.1.1
            (SwarmV5.swarmNeckSeamParam b_q ⟨q.1.1.1, q.2⟩).1.2.1
            q.1.2.1)) ∧
      (∃ ε_in : ℝ, 0 < ε_in ∧ ε_in ≤ 1 / 64 ∧
        ∀ q v : Euc 2, 1 / 4 - ε_in < ‖q‖ → ‖q‖ < 1 / 4 + ε_in → ‖v‖ < 1 →
          euc2ProdToEuc4 (((2 * ‖q‖ + 1 / 2) * ‖q‖⁻¹) • tgReflX2D b_q q, v) ∈ A_ext.U →
          torusChordMap (euc2ProdToEuc4 (q, v)) ∈ torusOpenDom ∧
          torusMap (torusChordMap (euc2ProdToEuc4 (q, v))) =
            A_ext.F (euc2ProdToEuc4 (((2 * ‖q‖ + 1 / 2) * ‖q‖⁻¹) • tgReflX2D b_q q, v))) ∧
      (∀ q : attachingRegion, bA_thin.map q = torusMap (torusBasisAMap q)) ∧
      (∀ q : attachingRegion, bB_thin.map q = torusMap (torusBasisBMap q)) ∧
      Disjoint (torusMap '' modelPuncturedTorus4D) (v6StepDKbB Qv) ∧
      Disjoint (torusMap '' modelPuncturedTorus4D) Z_obs ∧
      HasControlDiameter r (extra05E_r1BodyRadius η_fill) (torusMap '' modelPuncturedTorus4D) ∧
      torusMap '' modelPuncturedTorus4D ⊆ N_room ∧
      torusMap '' (modelPuncturedTorus4D \
        (fun q : BoundaryS1 × BoundaryS1 × ClosedD2 =>
          torusThickMap q.1.1 q.2.1.1 q.2.2.1) '' {q | (q.1, q.2.1) ∈ torusPuncturedBdry}) ⊆
        A_ext.F '' {z ∈ cdx25B_annulus | 1 < ‖(euc4ToEuc2Prod z).1‖} ∪
          (N_room ∩ (v0AllCapBdy Qv ∪ Z_obs)ᶜ) ∪ D_thin ∧
      CdxUltra25TopCapGood (sep := sep) CA_ext ∧
      CdxUltra25TopCapGood (sep := sep) CB_ext ∧
      CA_ext.disc.doublePoints.Finite ∧
      CB_ext.disc.doublePoints.Finite ∧
      Disjoint (CA_ext.disc.framing '' {q : StandardHandle | (q.1 : Euc 2) ∈ OpenD2})
        (torusMap '' modelPuncturedTorus4D ∪ Z_allBodies) ∧
      Disjoint (CB_ext.disc.framing '' {q : StandardHandle | (q.1 : Euc 2) ∈ OpenD2})
        (torusMap '' modelPuncturedTorus4D ∪ Z_allBodies) := by
  intro T D_thin bA_thin bB_thin
  let F_don := T.torusMap ∘ torusNormalScale (1 / 2)
  let _ : CompactSpace ClosedD2 := isCompact_iff_compactSpace.mp (isCompact_closedBall (0 : Euc2) 1)
  let _ : CompactSpace StandardHandle := instCompactSpaceProd
  have hCA_cl : IsClosed (Set.range CA_ext.disc.framing) :=
    (isCompact_range CA_ext.disc.framing.continuous).isClosed
  have hCB_cl : IsClosed (Set.range CB_ext.disc.framing) :=
    (isCompact_range CB_ext.disc.framing.continuous).isClosed
  let V_seam : Set M :=
    N_room ∩ (v0AllCapBdy Qv ∪ Z_obs)ᶜ ∩ (Set.range CA_ext.disc.framing ∪ Set.range CB_ext.disc.framing)ᶜ
  have hV_open : IsOpen V_seam :=
    (hN_open.inter ((v0AllCapBdy_isClosed Qv).union hZ_cl).isOpen_compl).inter
      (hCA_cl.union hCB_cl).isOpen_compl
  have hFdon_inj : Set.InjOn F_don modelPuncturedTorus4D := fun x hx y hy hEq =>
    torusNormalScale_injOn (by norm_num) (by norm_num) (modelPuncturedTorus4D_subset_openDom hx)
      (modelPuncturedTorus4D_subset_openDom hy)
      (T.htor_inj_full
        (modelPuncturedTorus4D_subset_swarmFullThickTorus4D (torusNormalScale_mem_torus (by norm_num) (by norm_num) hx))
        (modelPuncturedTorus4D_subset_swarmFullThickTorus4D (torusNormalScale_mem_torus (by norm_num) (by norm_num) hy)) hEq)
  have hRim_in_V : ∀ q : attachingRegion,
      (F_don ∘ torusChordMap) (euc2ProdToEuc4 ((1 / 4 : ℝ) • q.1.1.1, q.1.2.1)) ∈ V_seam := fun q => by
    have hq14 : ‖((1 / 4 : ℝ) • q.1.1.1)‖ = 1 / 4 := by
      rw [norm_smul, Real.norm_of_nonneg (by norm_num), mem_sphere_zero_iff_norm.mp q.2, mul_one]
    have hch_mod : torusChordMap (euc2ProdToEuc4 ((1 / 4 : ℝ) • q.1.1.1, q.1.2.1)) ∈ modelPuncturedTorus4D :=
      swRSplice_chord_mem_model (by rw [euc4ToEuc2Prod_euc2ProdToEuc4, hq14])
        (by rw [euc4ToEuc2Prod_euc2ProdToEuc4, hq14]; norm_num)
        (by rw [euc4ToEuc2Prod_euc2ProdToEuc4]; exact mem_closedBall_zero_iff.mp q.1.2.2)
    have hD_mem : F_don (torusChordMap (euc2ProdToEuc4 ((1 / 4 : ℝ) • q.1.1.1, q.1.2.1))) ∈ D_thin :=
      ⟨_, hch_mod, rfl⟩
    have hcd := SwarmV5.torusChordInv_torusChordMap (w := euc2ProdToEuc4 ((1 / 4 : ℝ) • q.1.1.1, q.1.2.1))
      (by rw [euc4ToEuc2Prod_euc2ProdToEuc4, hq14]; norm_num)
      (by rw [euc4ToEuc2Prod_euc2ProdToEuc4]; linarith [mem_closedBall_zero_iff.mp q.1.2.2])
    have hnsq := SwarmV5.torusChordInv_fst_norm_sq hcd.1
    rw [hcd.2, euc4ToEuc2Prod_euc2ProdToEuc4, hq14] at hnsq
    refine ⟨⟨hD_N hD_mem, ?_⟩, ?_⟩
    · rintro (hw | hz)
      · exact Set.disjoint_left.mp (D.properties.2.2.2.2.1 p) hD_mem hw
      · exact Set.disjoint_left.mp hD_Z hD_mem hz
    · rintro (⟨p', hp'⟩ | ⟨p', hp'⟩)
      · by_cases ho : (p'.1 : Euc 2) ∈ OpenD2
        · exact Set.disjoint_left.mp hCA_disj_D ⟨p', ho, hp'⟩ hD_mem
        · have hpn : ‖(p'.1 : Euc 2)‖ = 1 := le_antisymm (mem_closedBall_zero_iff.mp p'.1.2)
            (le_of_not_gt fun h => ho (mem_ball_zero_iff.mpr h))
          let qa : attachingRegion := ⟨p', mem_sphere_zero_iff_norm.mpr hpn⟩
          have hb := (CA_ext.disc.agrees_boundary qa).symm.trans hp'
          have hEq := hFdon_inj (torusBasis_mem_and_not_bdry.1 qa).1 hch_mod hb
          have hgt := (SwarmV5.torusBasisA_dist_sq_gt_half qa).2
          rw [hEq] at hgt; linarith
      · by_cases ho : (p'.1 : Euc 2) ∈ OpenD2
        · exact Set.disjoint_left.mp hCB_disj_D ⟨p', ho, hp'⟩ hD_mem
        · have hpn : ‖(p'.1 : Euc 2)‖ = 1 := le_antisymm (mem_closedBall_zero_iff.mp p'.1.2)
            (le_of_not_gt fun h => ho (mem_ball_zero_iff.mpr h))
          let qb : attachingRegion := ⟨p', mem_sphere_zero_iff_norm.mpr hpn⟩
          have hb := (CB_ext.disc.agrees_boundary qb).symm.trans hp'
          have hEq := hFdon_inj (torusBasis_mem_and_not_bdry.2 qb).1 hch_mod hb
          have hgt := (SwarmV5.torusBasisB_dist_sq_gt_half qb).2
          rw [hEq] at hgt; linarith
  obtain ⟨torusMap, torusOpenDom, hTor_open, hMod_sub, hTor_cd, hTor_bij, hTor_inj,
      hSeam, hInward, hBasA, hBasB, hImg_sub, hNonBdry⟩ :=
    swRSplice_glue_annulus_onto_thinDonor_torusMap T (by norm_num) (by norm_num) b_q A_ext hOut
      hDisj_donor hV_open hRim_in_V
  have hTor_sub_N : torusMap '' modelPuncturedTorus4D ⊆ N_room :=
    hImg_sub.trans (union_subset (union_subset hA_N (fun _ h => h.1.1)) hD_N)
  have hTor_clear_wall : Disjoint (torusMap '' modelPuncturedTorus4D) (v0AllCapBdy Qv) :=
    (((hA_Z.mono_right subset_union_left).union_left
      (Set.disjoint_left.mpr (by exact fun _ hV hw => hV.1.2 (Or.inl hw)))).union_left
      (D.properties.2.2.2.2.1 p)).mono_left hImg_sub
  have hTor_clear_Z : Disjoint (torusMap '' modelPuncturedTorus4D) Z_obs :=
    (((hA_Z.mono_right subset_union_right).union_left
      (Set.disjoint_left.mpr (by exact fun _ hV hz => hV.1.2 (Or.inr hz)))).union_left hD_Z).mono_left hImg_sub
  have hCA_disj_V : Disjoint (CA_ext.disc.framing '' {q : StandardHandle | (q.1 : Euc 2) ∈ OpenD2}) V_seam :=
    Set.disjoint_left.mpr fun _ ⟨q, _, hq⟩ hV => hV.2 (Or.inl ⟨q, hq⟩)
  have hCB_disj_V : Disjoint (CB_ext.disc.framing '' {q : StandardHandle | (q.1 : Euc 2) ∈ OpenD2}) V_seam :=
    Set.disjoint_left.mpr fun _ ⟨q, _, hq⟩ hV => hV.2 (Or.inr ⟨q, hq⟩)
  refine ⟨torusMap, torusOpenDom, hTor_open, hMod_sub, hTor_cd, hTor_bij, hTor_inj, hSeam, hInward,
    fun q => (hBasA q).symm, fun q => (hBasB q).symm,
    hTor_clear_wall.mono_right swCaseAAlt_v6StepDKbB_subset_v0AllCapBdy, hTor_clear_Z,
    hN_small.mono hTor_sub_N, hTor_sub_N,
    hNonBdry.trans (union_subset_union_left _ (union_subset_union_right _ inter_subset_left)),
    hCA_good, hCB_good, hCA_fin, hCB_fin,
    (((hCA_disj_A.union_right hCA_disj_V).union_right hCA_disj_D).mono_right hImg_sub).union_right hCA_disj_Zb,
    (((hCB_disj_A.union_right hCB_disj_V).union_right hCB_disj_D).mono_right hImg_sub).union_right hCB_disj_Zb⟩

/-- **Paired 2-Flank (`∂D_-` → `D p`, `∂D_+` → `E p`) Exit-Rim & `02F1` Two-Donor Package**:
Given compiled `CdxAstraV3B_02F1` / `CdxSolUltra_02`'s two disjoint donor banks `(D, E)` and any
crossing `p : S2BPuncIdx Sel`, certifies that the two spliced handles `(torMap_D, torMap_E)` are
**pairwise disjoint**, full-width `v6StepDKbB Qv`-clear, `extra05E_r1BodyRadius`-controlled, and
preserve exact start-rim seam gluing, inward collars, and both basis boundaries! -/
theorem swRSplice_twoFlank_exitRim_pair_disjoint_handles
    (D E : CdxAstraV3BDonorFamily Sel) (p : S2BPuncIdx Sel)
    (hDE : Disjoint ((D.torus p).torusMap '' swarmFullThickTorus4D)
      ((E.torus p).torusMap '' swarmFullThickTorus4D))
    {N_D N_E : Set M}
    (hND_open : IsOpen N_D) (hNE_open : IsOpen N_E)
    (hND_small : HasControlDiameter r (extra05E_r1BodyRadius η_fill) N_D)
    (hNE_small : HasControlDiameter r (extra05E_r1BodyRadius η_fill) N_E)
    (b_D b_E : Bool) (A_D A_E : Cdx25B2RegularAnnulus M)
    (hOut_D : ∀ q : attachingRegion,
      A_D.F (euc2ProdToEuc4 ((3 / 2 : ℝ) • q.1.1.1, q.1.2.1)) =
        (((D.torus p).torusMap ∘ torusNormalScale (1 / 2)) ∘ torusChordMap)
          (euc2ProdToEuc4 ((1 / 4 : ℝ) • tgReflX2D b_D q.1.1.1, q.1.2.1)))
    (hOut_E : ∀ q : attachingRegion,
      A_E.F (euc2ProdToEuc4 ((3 / 2 : ℝ) • q.1.1.1, q.1.2.1)) =
        (((E.torus p).torusMap ∘ torusNormalScale (1 / 2)) ∘ torusChordMap)
          (euc2ProdToEuc4 ((1 / 4 : ℝ) • tgReflX2D b_E q.1.1.1, q.1.2.1)))
    (hDisj_AD_D : Disjoint (A_D.F '' cdx25B_openAnnulus)
      (((D.torus p).torusMap ∘ torusNormalScale (1 / 2)) '' modelPuncturedTorus4D))
    (hDisj_AE_E : Disjoint (A_E.F '' cdx25B_openAnnulus)
      (((E.torus p).torusMap ∘ torusNormalScale (1 / 2)) '' modelPuncturedTorus4D))
    (hDisj_tubes : Disjoint (A_D.F '' cdx25B_annulus) (A_E.F '' cdx25B_annulus))
    (hDisj_AD_E : Disjoint (A_D.F '' cdx25B_annulus)
      (((E.torus p).torusMap ∘ torusNormalScale (1 / 2)) '' modelPuncturedTorus4D))
    (hDisj_AE_D : Disjoint (A_E.F '' cdx25B_annulus)
      (((D.torus p).torusMap ∘ torusNormalScale (1 / 2)) '' modelPuncturedTorus4D))
    (hAD_N : A_D.F '' cdx25B_annulus ⊆ N_D)
    (hAE_N : A_E.F '' cdx25B_annulus ⊆ N_E)
    (hD_N : ((D.torus p).torusMap ∘ torusNormalScale (1 / 2)) '' modelPuncturedTorus4D ⊆ N_D)
    (hE_N : ((E.torus p).torusMap ∘ torusNormalScale (1 / 2)) '' modelPuncturedTorus4D ⊆ N_E)
    {Z_obs : Set M} (hZ_cl : IsClosed Z_obs)
    (hAD_Z : Disjoint (A_D.F '' cdx25B_annulus) (v0AllCapBdy Qv ∪ Z_obs))
    (hAE_Z : Disjoint (A_E.F '' cdx25B_annulus) (v0AllCapBdy Qv ∪ Z_obs))
    (hD_Z : Disjoint (((D.torus p).torusMap ∘ torusNormalScale (1 / 2)) '' modelPuncturedTorus4D) Z_obs)
    (hE_Z : Disjoint (((E.torus p).torusMap ∘ torusNormalScale (1 / 2)) '' modelPuncturedTorus4D) Z_obs) :
    ∃ (torMap_D torMap_E : Euc4 → M) (dom_D dom_E : Set Euc4),
      IsOpen dom_D ∧ IsOpen dom_E ∧
      modelPuncturedTorus4D ⊆ dom_D ∧ modelPuncturedTorus4D ⊆ dom_E ∧
      ContMDiffOn (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ torMap_D dom_D ∧
      ContMDiffOn (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ torMap_E dom_E ∧
      (∀ z ∈ dom_D, Function.Bijective (fderiv ℝ (chartAt Euc4 (torMap_D z) ∘ torMap_D) z)) ∧
      (∀ z ∈ dom_E, Function.Bijective (fderiv ℝ (chartAt Euc4 (torMap_E z) ∘ torMap_E) z)) ∧
      Set.InjOn torMap_D modelPuncturedTorus4D ∧ Set.InjOn torMap_E modelPuncturedTorus4D ∧
      (∀ q : attachingRegion,
        A_D.F (handleToEuc4 q.1) =
          torMap_D (torusThickMap
            (SwarmV5.swarmNeckSeamParam b_D ⟨q.1.1.1, q.2⟩).1.1.1
            (SwarmV5.swarmNeckSeamParam b_D ⟨q.1.1.1, q.2⟩).1.2.1 q.1.2.1) ∧
        A_E.F (handleToEuc4 q.1) =
          torMap_E (torusThickMap
            (SwarmV5.swarmNeckSeamParam b_E ⟨q.1.1.1, q.2⟩).1.1.1
            (SwarmV5.swarmNeckSeamParam b_E ⟨q.1.1.1, q.2⟩).1.2.1 q.1.2.1)) ∧
      Disjoint (torMap_D '' modelPuncturedTorus4D) (torMap_E '' modelPuncturedTorus4D) ∧
      Disjoint (torMap_D '' modelPuncturedTorus4D) (v6StepDKbB Qv ∪ Z_obs) ∧
      Disjoint (torMap_E '' modelPuncturedTorus4D) (v6StepDKbB Qv ∪ Z_obs) ∧
      HasControlDiameter r (extra05E_r1BodyRadius η_fill) (torMap_D '' modelPuncturedTorus4D) ∧
      HasControlDiameter r (extra05E_r1BodyRadius η_fill) (torMap_E '' modelPuncturedTorus4D) ∧
      (∀ q : attachingRegion,
        torMap_D (torusBasisAMap q) = ((D.torus p).torusMap ∘ torusNormalScale (1 / 2)) (torusBasisAMap q) ∧
        torMap_D (torusBasisBMap q) = ((D.torus p).torusMap ∘ torusNormalScale (1 / 2)) (torusBasisBMap q) ∧
        torMap_E (torusBasisAMap q) = ((E.torus p).torusMap ∘ torusNormalScale (1 / 2)) (torusBasisAMap q) ∧
        torMap_E (torusBasisBMap q) = ((E.torus p).torusMap ∘ torusNormalScale (1 / 2)) (torusBasisBMap q)) := by
  let D_thin := ((D.torus p).torusMap ∘ torusNormalScale (1 / 2)) '' modelPuncturedTorus4D
  let E_thin := ((E.torus p).torusMap ∘ torusNormalScale (1 / 2)) '' modelPuncturedTorus4D
  have hDE_thin : Disjoint D_thin E_thin := hDE.mono
    (by rintro _ ⟨z, hz, rfl⟩; exact ⟨_, modelPuncturedTorus4D_subset_swarmFullThickTorus4D
      (torusNormalScale_mem_torus (by norm_num) (by norm_num) hz), rfl⟩)
    (by rintro _ ⟨z, hz, rfl⟩; exact ⟨_, modelPuncturedTorus4D_subset_swarmFullThickTorus4D
      (torusNormalScale_mem_torus (by norm_num) (by norm_num) hz), rfl⟩)
  have hAnn_cpt : IsCompact cdx25B_annulus := Metric.isCompact_of_isClosed_isBounded
    ((isClosed_le continuous_const euc4FstCLM.continuous.norm).inter
      ((isClosed_le euc4FstCLM.continuous.norm continuous_const).inter
        (isClosed_le euc4SndCLM.continuous.norm continuous_const)))
    ((Metric.isBounded_closedBall (x := (0 : Euc4)) (r := 2)).subset fun z hz => by
      rw [mem_closedBall_zero_iff]; have hs := v0_euc4_norm_sq_split z
      have h1 : ‖euc4FstCLM z‖ ≤ 3 / 2 := hz.2.1; have h2 : ‖euc4SndCLM z‖ ≤ 1 := hz.2.2
      nlinarith [norm_nonneg z, norm_nonneg (euc4FstCLM z), norm_nonneg (euc4SndCLM z)])
  have hE_cl : IsClosed (A_E.F '' cdx25B_annulus ∪ E_thin) :=
    ((hAnn_cpt.image_of_continuousOn (A_E.hcd.continuousOn.mono A_E.hSub)).isClosed).union
      ((s2b_isCompact_modelPuncturedTorus4D.image_of_continuousOn
        ((E.torus p).htor_cd.continuousOn.comp
          ((contDiffOn_torusNormalScale (1 / 2)).continuousOn.mono modelPuncturedTorus4D_subset_openDom)
          (fun _ hz => (E.torus p).htor_dom_full
            (modelPuncturedTorus4D_subset_swarmFullThickTorus4D
              (torusNormalScale_mem_torus (by norm_num) (by norm_num) hz))))).isClosed)
  let V_D : Set M := N_D ∩ (v0AllCapBdy Qv ∪ Z_obs)ᶜ ∩ (A_E.F '' cdx25B_annulus ∪ E_thin)ᶜ
  have hVD_open : IsOpen V_D :=
    (hND_open.inter ((v0AllCapBdy_isClosed Qv).union hZ_cl).isOpen_compl).inter hE_cl.isOpen_compl
  have hRim_D : ∀ q : attachingRegion,
      (((D.torus p).torusMap ∘ torusNormalScale (1 / 2)) ∘ torusChordMap)
        (euc2ProdToEuc4 ((1 / 4 : ℝ) • q.1.1.1, q.1.2.1)) ∈ V_D := fun q => by
    have hq14 : ‖((1 / 4 : ℝ) • q.1.1.1)‖ = 1 / 4 := by
      rw [norm_smul, Real.norm_of_nonneg (by norm_num), mem_sphere_zero_iff_norm.mp q.2, mul_one]
    have hD_mem : (((D.torus p).torusMap ∘ torusNormalScale (1 / 2)) ∘ torusChordMap)
        (euc2ProdToEuc4 ((1 / 4 : ℝ) • q.1.1.1, q.1.2.1)) ∈ D_thin :=
      ⟨_, swRSplice_chord_mem_model (by rw [euc4ToEuc2Prod_euc2ProdToEuc4, hq14])
        (by rw [euc4ToEuc2Prod_euc2ProdToEuc4, hq14]; norm_num)
        (by rw [euc4ToEuc2Prod_euc2ProdToEuc4]; exact mem_closedBall_zero_iff.mp q.1.2.2), rfl⟩
    exact ⟨⟨hD_N hD_mem, fun h => h.elim (Set.disjoint_left.mp (D.properties.2.2.2.2.1 p) hD_mem)
      (Set.disjoint_left.mp hD_Z hD_mem)⟩,
      fun h => h.elim (fun hA => Set.disjoint_right.mp hDisj_AE_D hD_mem hA)
        (Set.disjoint_left.mp hDE_thin hD_mem)⟩
  obtain ⟨torMap_D, dom_D, hDomD_o, hModD, hCD_D, hBij_D, hInj_D, hSeamD, _, hBasDA, hBasDB, hImgD, _⟩ :=
    swRSplice_glue_annulus_onto_thinDonor_torusMap (D.torus p) (by norm_num) (by norm_num)
      b_D A_D hOut_D hDisj_AD_D hVD_open hRim_D
  have hTorD_cl : IsClosed (torMap_D '' modelPuncturedTorus4D) :=
    (s2b_isCompact_modelPuncturedTorus4D.image_of_continuousOn (hCD_D.continuousOn.mono hModD)).isClosed
  let V_E : Set M := N_E ∩ (v0AllCapBdy Qv ∪ Z_obs)ᶜ ∩ (torMap_D '' modelPuncturedTorus4D)ᶜ
  have hVE_open : IsOpen V_E :=
    (hNE_open.inter ((v0AllCapBdy_isClosed Qv).union hZ_cl).isOpen_compl).inter hTorD_cl.isOpen_compl
  have hTorD_disj_AE_E : Disjoint (torMap_D '' modelPuncturedTorus4D) (A_E.F '' cdx25B_annulus ∪ E_thin) :=
    (((hDisj_tubes.union_right hDisj_AD_E).union_left
      (Set.disjoint_left.mpr (by exact fun _ hV hE => hV.2 hE))).union_left
      (hDisj_AE_D.symm.union_right hDE_thin)).mono_left hImgD
  have hRim_E : ∀ q : attachingRegion,
      (((E.torus p).torusMap ∘ torusNormalScale (1 / 2)) ∘ torusChordMap)
        (euc2ProdToEuc4 ((1 / 4 : ℝ) • q.1.1.1, q.1.2.1)) ∈ V_E := fun q => by
    have hq14 : ‖((1 / 4 : ℝ) • q.1.1.1)‖ = 1 / 4 := by
      rw [norm_smul, Real.norm_of_nonneg (by norm_num), mem_sphere_zero_iff_norm.mp q.2, mul_one]
    have hE_mem : (((E.torus p).torusMap ∘ torusNormalScale (1 / 2)) ∘ torusChordMap)
        (euc2ProdToEuc4 ((1 / 4 : ℝ) • q.1.1.1, q.1.2.1)) ∈ E_thin :=
      ⟨_, swRSplice_chord_mem_model (by rw [euc4ToEuc2Prod_euc2ProdToEuc4, hq14])
        (by rw [euc4ToEuc2Prod_euc2ProdToEuc4, hq14]; norm_num)
        (by rw [euc4ToEuc2Prod_euc2ProdToEuc4]; exact mem_closedBall_zero_iff.mp q.1.2.2), rfl⟩
    exact ⟨⟨hE_N hE_mem, fun h => h.elim (Set.disjoint_left.mp (E.properties.2.2.2.2.1 p) hE_mem)
      (Set.disjoint_left.mp hE_Z hE_mem)⟩,
      fun hD => Set.disjoint_left.mp hTorD_disj_AE_E hD (Or.inr hE_mem)⟩
  obtain ⟨torMap_E, dom_E, hDomE_o, hModE, hCD_E, hBij_E, hInj_E, hSeamE, _, hBasEA, hBasEB, hImgE, _⟩ :=
    swRSplice_glue_annulus_onto_thinDonor_torusMap (E.torus p) (by norm_num) (by norm_num)
      b_E A_E hOut_E hDisj_AE_E hVE_open hRim_E
  refine ⟨torMap_D, torMap_E, dom_D, dom_E, hDomD_o, hDomE_o, hModD, hModE, hCD_D, hCD_E,
    hBij_D, hBij_E, hInj_D, hInj_E, fun q => ⟨hSeamD q, hSeamE q⟩, ?_, ?_, ?_,
    hND_small.mono (hImgD.trans (union_subset (union_subset hAD_N (fun _ h => h.1.1)) hD_N)),
    hNE_small.mono (hImgE.trans (union_subset (union_subset hAE_N (fun _ h => h.1.1)) hE_N)),
    fun q => ⟨hBasDA q, hBasDB q, hBasEA q, hBasEB q⟩⟩
  · exact ((hTorD_disj_AE_E.mono_right subset_union_left).union_right
      (Set.disjoint_right.mpr (by exact fun _ hV hD => hV.2 hD))).union_right
      (hTorD_disj_AE_E.mono_right subset_union_right) |>.mono_right hImgE
  · exact (((hAD_Z.union_left (Set.disjoint_left.mpr (by exact fun _ hV hz => hV.1.2 hz))).union_left
      ((D.properties.2.2.2.2.1 p).union_right hD_Z)).mono_left hImgD).mono_right
      (union_subset_union_left _ swCaseAAlt_v6StepDKbB_subset_v0AllCapBdy)
  · exact (((hAE_Z.union_left (Set.disjoint_left.mpr (by exact fun _ hV hz => hV.1.2 hz))).union_left
      ((E.properties.2.2.2.2.1 p).union_right hE_Z)).mono_left hImgE).mono_right
      (union_subset_union_left _ swCaseAAlt_v6StepDKbB_subset_v0AllCapBdy)

/-- **Two-Bank Multi-Puncture Shared Body Room (`swRSplice_twoBank_multiPuncture_bodyRoom`)**:
Direct specialization of `CdxSolUltra_02.cdxSolUltra_actualDonors_multiPartner_bodyRoom` to ALL
`2n` flank donors `(D.torus ⟨x, u i⟩, E.torus ⟨x, u i⟩)` on source branch `x` (including self-hits),
producing a single `extra05E_r1BodyRadius η_fill`-controlled open room `N_room` containing the
source framing, all partner cores & Stage-1 thickenings, and BOTH thinned donor banks! -/
theorem swRSplice_twoBank_multiPuncture_bodyRoom
    (D E : CdxAstraV3BDonorFamily Sel)
    (x : SwarmV5.SwarmOblig2BParBranchIdx S1 sep.hG_eq)
    {n : ℕ} (u : Fin n → Sel.P x) :
    ∃ N : Set M, IsOpen N ∧
      Set.range (G.C x).disc.framing ⊆ N ∧
      (∀ i : Fin n,
        Set.range (G.C (Sel.partner x (u i)).1).disc.core ⊆ N ∧
        (S1.T (Sel.partner x (u i)).1.1).stage.toThickened.thickening ⊆ N ∧
        ((D.torus ⟨x, u i⟩).torusMap ∘ torusNormalScale (1 / 2)) '' modelPuncturedTorus4D ⊆ N ∧
        ((E.torus ⟨x, u i⟩).torusMap ∘ torusNormalScale (1 / 2)) '' modelPuncturedTorus4D ⊆ N) ∧
      HasControlDiameter r (extra05E_r1BodyRadius η_fill) N := by
  let arm : Fin (n + n) → Fin n := fun j =>
    if h : j.1 < n then ⟨j.1, h⟩ else ⟨j.1 - n, by omega⟩
  let bank : Fin (n + n) → CdxAstraV3BDonorFamily Sel := fun j =>
    if j.1 < n then D else E
  obtain ⟨N, hN_open, hN_sub, hN_small⟩ :=
    cdxSolUltra_actualDonors_multiPartner_bodyRoom x u arm bank
  refine ⟨N, hN_open, subset_union_left.trans (subset_union_left.trans hN_sub), fun i => ?_, hN_small⟩
  have hSubThin : ∀ (F : CdxAstraV3BDonorFamily Sel) (p : S2BPuncIdx Sel),
      ((F.torus p).torusMap ∘ torusNormalScale (1 / 2)) '' modelPuncturedTorus4D ⊆
        (F.torus p).torusMap '' swarmFullThickTorus4D := by
    rintro F p _ ⟨z, hz, rfl⟩
    exact ⟨_, modelPuncturedTorus4D_subset_swarmFullThickTorus4D
      (torusNormalScale_mem_torus (by norm_num) (by norm_num) hz), rfl⟩
  have hD_j : ((D.torus ⟨x, u i⟩).torusMap '' swarmFullThickTorus4D) ⊆ N := by
    let j : Fin (n + n) := ⟨i.1, by omega⟩
    have hj1 : arm j = i := by simp [arm, j, i.2]
    have hj2 : bank j = D := by simp [bank, j, i.2]
    have hsub := subset_iUnion (fun k : Fin (n + n) =>
      ((bank k).torus ⟨x, u (arm k)⟩).torusMap '' swarmFullThickTorus4D) j
    rw [hj1, hj2] at hsub
    exact hsub.trans (subset_union_right.trans hN_sub)
  have hE_j : ((E.torus ⟨x, u i⟩).torusMap '' swarmFullThickTorus4D) ⊆ N := by
    let j : Fin (n + n) := ⟨n + i.1, by omega⟩
    have hnot : ¬ (j.1 < n) := by simp [j]
    have hj1 : arm j = i := by simp [arm, j, hnot]
    have hj2 : bank j = E := by simp [bank, j, hnot]
    have hsub := subset_iUnion (fun k : Fin (n + n) =>
      ((bank k).torus ⟨x, u (arm k)⟩).torusMap '' swarmFullThickTorus4D) j
    rw [hj1, hj2] at hsub
    exact hsub.trans (subset_union_right.trans hN_sub)
  have hI : Set.range (G.C (Sel.partner x (u i)).1).disc.core ∪
      (S1.T (Sel.partner x (u i)).1.1).stage.toThickened.thickening ⊆ N :=
    (subset_iUnion (fun k : Fin n =>
      Set.range (G.C (Sel.partner x (u k)).1).disc.core ∪
        (S1.T (Sel.partner x (u k)).1.1).stage.toThickened.thickening) i).trans
      (subset_union_right.trans (subset_union_left.trans hN_sub))
  exact ⟨subset_union_left.trans hI, subset_union_right.trans hI,
    (hSubThin D ⟨x, u i⟩).trans hD_j, (hSubThin E ⟨x, u i⟩).trans hE_j⟩

end Enriched02F1Splice

#print axioms swRSplice_02F1_donor_handle_and_topCaps
#print axioms swRSplice_twoFlank_exitRim_pair_disjoint_handles
#print axioms swRSplice_twoBank_multiPuncture_bodyRoom

end Poincare4DModern.Core
