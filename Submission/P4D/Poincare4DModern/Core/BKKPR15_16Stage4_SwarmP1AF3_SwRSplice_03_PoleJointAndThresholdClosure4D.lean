/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_SwRSplice_03A_ExtReserveCollarAndAnyThinSplice4D
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_SwRSplice_02_ArbitraryReflAndPoleToHandleClosure4D
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_Sub24_08D_LinkBEndToEndPoleAndFlankJoin4D
import Batteries.Tactic.OpenPrivate

set_option maxSynthPendingDepth 3

noncomputable section


/-!
# Link-B Pole-Joint & Two-Bank Handle Closure (`SwRSplice_03`)
Compact (`≤22 KB`) globally disjoint, re-entry-free Link-B master closure built strictly on
compiled `SwRSplice_03A` + `SwRSplice_02` + `Sub24_08D`:
joins arbitrary-reflection `(b_q, b_w)` pole-arrival tubes `A_in i` onto donor receiving collars
`A_col i` via `Sub24_08D.sub24_08D_join_two_regular_annuli` inside locally finite pairwise-disjoint
open rooms (`cornerChart.imgOpenBall`), then closes ALL `Bool × S2BPuncIdx Sel` slots simultaneously
via `SwRSplice_02` (no `[Finite]`, reframed top caps, global `openCapsAvoidAllBodies`, full-width
`v6StepDKbB Qv` & `Z_obs` clearance, `extra05E_r1BodyRadius`).
-/

set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 4096

noncomputable section

namespace Poincare4DModern.Core

open Set Metric Topology Function Filter
open Poincare4DModern.DiffTop
open scoped Manifold ContDiff Classical

open private partnerBase_finite from
  Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_CdxAstra25_TransferGeometry4D

variable {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
  {r : M → HalfLine} {K : Set M} {ι : Type} {η_fill : ControlRadius}
  {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius (stage4TwoRoundEta_v4 η_fill)) K ι}
  {Qv : P1APreparedStage3Output_v5 (stage4TwoRoundEta_v4 η_fill) P}
  {hLift : SwarmCliffordModelLiftEq_v5 Qv}

/-- **Master Two-Bank Pole-Joint Closure (`swRSplice03_poleIncoming_to_twoBank_disjoint_handles_and_topCaps`)**:
Joins globally disjoint pole-arrival tubes `A_in i` onto donor receiving collars `A_col i`
via `Sub24_08D.sub24_08D_join_two_regular_annuli` inside locally finite pairwise-disjoint open rooms,
then closes ALL `Bool × S2BPuncIdx Sel` slots simultaneously via `SwRSplice_02` (no `[Finite]`)! -/
theorem swRSplice03_poleIncoming_to_twoBank_disjoint_handles_and_topCaps
    (hFull : SwarmP1AStage3ExtraFull (stage4TwoRoundEta_v4 η_fill) P Qv hLift)
    {S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift}
    {oc : Sub24OutwardCaps Qv hLift}
    {sep : Extra05Round1SeparatedCapsV2 η_fill Qv hLift oc S1}
    {G : Extra05EGenericCapFamily (s2bParBdry (S1 := S1) (hG_eq := sep.hG_eq))
      (s2bInitCap sep) P.orient (s2bZopen Qv S1) (s2bZcore sep)}
    {Sel : Extra05EPunctureSelection G}
    (R : Bool → CdxAstraV3BDonorFamily Sel)
    (hR_pw : Pairwise (Disjoint on fun i : Bool × S2BPuncIdx Sel =>
      ((R i.1).torus i.2).torusMap '' swarmFullThickTorus4D))
    (hR_lf : LocallyFinite (fun i : Bool × S2BPuncIdx Sel =>
      ((R i.1).torus i.2).torusMap '' swarmFullThickTorus4D))
    (CA_ext : ∀ i : Bool × S2BPuncIdx Sel,
      SmoothCap4D (sub25BInj_thinDonorBoundary ((R i.1).torus i.2)
        (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (1 / 2 : ℝ) < 1) false))
    (CB_ext : ∀ i : Bool × S2BPuncIdx Sel,
      SmoothCap4D (sub25BInj_thinDonorBoundary ((R i.1).torus i.2)
        (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (1 / 2 : ℝ) < 1) true))
    (hTop_lf : LocallyFinite (fun i : Bool × S2BPuncIdx Sel =>
      Set.range (CA_ext i).disc.framing ∪ Set.range (CB_ext i).disc.framing))
    (hCA_good : ∀ i, CdxUltra25TopCapGood (sep := sep) (CA_ext i))
    (hCB_good : ∀ i, CdxUltra25TopCapGood (sep := sep) (CB_ext i))
    (hCA_fin : ∀ i, (CA_ext i).disc.doublePoints.Finite)
    (hCB_fin : ∀ i, (CB_ext i).disc.doublePoints.Finite)
    (hCA_disj_allD : ∀ (i j : Bool × S2BPuncIdx Sel), Disjoint
      ((CA_ext i).disc.framing '' {q : StandardHandle | (q.1 : Euc 2) ∈ OpenD2})
      ((((R j.1).torus j.2).torusMap ∘ torusNormalScale (1 / 2)) '' modelPuncturedTorus4D))
    (hCB_disj_allD : ∀ (i j : Bool × S2BPuncIdx Sel), Disjoint
      ((CB_ext i).disc.framing '' {q : StandardHandle | (q.1 : Euc 2) ∈ OpenD2})
      ((((R j.1).torus j.2).torusMap ∘ torusNormalScale (1 / 2)) '' modelPuncturedTorus4D))
    (b_q b_w : Bool × S2BPuncIdx Sel → Bool)
    (A_in A_col : Bool × S2BPuncIdx Sel → Cdx25B2RegularAnnulus M)
    (hSeam_in_col : ∀ i (q : attachingRegion),
      (A_in i).F (euc2ProdToEuc4 ((3 / 2 : ℝ) • q.1.1.1, q.1.2.1)) = (A_col i).F (handleToEuc4 q.1))
    (hCol_out : ∀ i (q : attachingRegion),
      (A_col i).F (euc2ProdToEuc4 ((3 / 2 : ℝ) • q.1.1.1, q.1.2.1)) =
        ((((R i.1).torus i.2).torusMap ∘ torusNormalScale (1 / 2)) ∘ torusChordMap)
          (euc2ProdToEuc4 ((1 / 4 : ℝ) • tgReflX2D (b_q i) q.1.1.1, tgReflX2D (b_w i) q.1.2.1)))
    (hCol_subFull : ∀ i, (A_col i).F '' cdx25B_annulus ⊆ ((R i.1).torus i.2).torusMap '' swarmFullThickTorus4D)
    (hCol_disj_ownD : ∀ i, Disjoint ((A_col i).F '' cdx25B_openAnnulus)
      ((((R i.1).torus i.2).torusMap ∘ torusNormalScale (1 / 2)) '' modelPuncturedTorus4D))
    (hAin_pw : Pairwise (Disjoint on fun i => (A_in i).F '' cdx25B_annulus))
    (hAin_lf : LocallyFinite (fun i => (A_in i).F '' cdx25B_annulus))
    (hAin_disj_ownCol : ∀ i, Disjoint ((A_in i).F '' cdx25B_openAnnulus) ((A_col i).F '' cdx25B_annulus))
    (hAin_disj_ownD : ∀ i, Disjoint ((A_in i).F '' cdx25B_annulus)
      ((((R i.1).torus i.2).torusMap ∘ torusNormalScale (1 / 2)) '' modelPuncturedTorus4D))
    (hAin_disj_otherFull : ∀ i j, j ≠ i → Disjoint ((A_in i).F '' cdx25B_annulus)
      (((R j.1).torus j.2).torusMap '' swarmFullThickTorus4D))
    (hTop_disj_inCol : ∀ i j, Disjoint
      ((CA_ext i).disc.framing '' {q : StandardHandle | (q.1 : Euc 2) ∈ OpenD2} ∪
       (CB_ext i).disc.framing '' {q : StandardHandle | (q.1 : Euc 2) ∈ OpenD2})
      ((A_in j).F '' cdx25B_annulus ∪ (A_col j).F '' cdx25B_annulus))
    (N_room : Bool × S2BPuncIdx Sel → Set M)
    (hN_open : ∀ i, IsOpen (N_room i))
    (hN_small : ∀ i, HasControlDiameter r (extra05E_r1BodyRadius η_fill) (N_room i))
    (hAin_N : ∀ i, (A_in i).F '' cdx25B_annulus ⊆ N_room i)
    (hCol_N : ∀ i, (A_col i).F '' cdx25B_annulus ⊆ N_room i)
    (hD_N : ∀ i, (((R i.1).torus i.2).torusMap ∘ torusNormalScale (1 / 2)) '' modelPuncturedTorus4D ⊆ N_room i)
    {Z_obs : Set M} (hZ_cl : IsClosed Z_obs)
    (hInCol_Z : ∀ i, Disjoint ((A_in i).F '' cdx25B_annulus ∪ (A_col i).F '' cdx25B_annulus) (v0AllCapBdy Qv ∪ Z_obs))
    (hD_Z : ∀ i : Bool × S2BPuncIdx Sel, Disjoint ((((R i.1).torus i.2).torusMap ∘ torusNormalScale (1 / 2)) '' modelPuncturedTorus4D) Z_obs) :
    let J := Bool × S2BPuncIdx Sel
    ∃ (torMap : J → Euc4 → M) (torDom : J → Set Euc4),
      Pairwise (Disjoint on fun i : J => torMap i '' modelPuncturedTorus4D) ∧
      ∀ i : J,
        let T := (R i.1).torus i.2
        let CA_bw := swRSpliceReflCap (CA_ext i) (b_w i)
        let CB_bw := swRSpliceReflCap (CB_ext i) (b_w i)
        IsOpen (torDom i) ∧ modelPuncturedTorus4D ⊆ torDom i ∧
        ContMDiffOn (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ (torMap i) (torDom i) ∧
        (∀ z ∈ torDom i, Function.Bijective (fderiv ℝ (chartAt Euc4 (torMap i z) ∘ torMap i) z)) ∧
        Set.InjOn (torMap i) modelPuncturedTorus4D ∧
        (∀ q : attachingRegion,
          (A_in i).F (handleToEuc4 q.1) =
            torMap i (torusThickMap
              (SwarmV5.swarmNeckSeamParam (b_q i) ⟨q.1.1.1, q.2⟩).1.1.1
              (SwarmV5.swarmNeckSeamParam (b_q i) ⟨q.1.1.1, q.2⟩).1.2.1 q.1.2.1)) ∧
        (∀ q : attachingRegion,
          (swRSpliceReflBoundary (sub25BInj_thinDonorBoundary T (by norm_num : (0 : ℝ) < 1 / 2)
            (by norm_num : (1 / 2 : ℝ) < 1) false) (b_w i)).map q = torMap i (torusBasisAMap q)) ∧
        (∀ q : attachingRegion,
          (swRSpliceReflBoundary (sub25BInj_thinDonorBoundary T (by norm_num : (0 : ℝ) < 1 / 2)
            (by norm_num : (1 / 2 : ℝ) < 1) true) (b_w i)).map q = torMap i (torusBasisBMap q)) ∧
        Disjoint (torMap i '' modelPuncturedTorus4D) (v6StepDKbB Qv) ∧
        Disjoint (torMap i '' modelPuncturedTorus4D) Z_obs ∧
        HasControlDiameter r (extra05E_r1BodyRadius η_fill) (torMap i '' modelPuncturedTorus4D) ∧
        CdxUltra25TopCapGood (sep := sep) CA_bw ∧ CdxUltra25TopCapGood (sep := sep) CB_bw ∧
        CA_bw.disc.doublePoints.Finite ∧ CB_bw.disc.doublePoints.Finite ∧
        (∀ j : J,
          Disjoint (CA_bw.disc.framing '' {q : StandardHandle | (q.1 : Euc 2) ∈ OpenD2})
            (torMap j '' modelPuncturedTorus4D) ∧
          Disjoint (CB_bw.disc.framing '' {q : StandardHandle | (q.1 : Euc 2) ∈ OpenD2})
            (torMap j '' modelPuncturedTorus4D)) := by
  classical
  let J := Bool × S2BPuncIdx Sel
  let D_thin (i : J) : Set M := (((R i.1).torus i.2).torusMap ∘ torusNormalScale (1 / 2)) '' modelPuncturedTorus4D
  let Full (i : J) : Set M := ((R i.1).torus i.2).torusMap '' swarmFullThickTorus4D
  have hD_sub_full (i : J) : D_thin i ⊆ Full i := by
    rintro _ ⟨z, hz, rfl⟩
    exact ⟨_, modelPuncturedTorus4D_subset_swarmFullThickTorus4D
      (torusNormalScale_mem_torus (by norm_num) (by norm_num) hz), rfl⟩
  have hAnn_cpt : IsCompact cdx25B_annulus := Metric.isCompact_of_isClosed_isBounded
    ((isClosed_le continuous_const euc4FstCLM.continuous.norm).inter
      ((isClosed_le euc4FstCLM.continuous.norm continuous_const).inter
        (isClosed_le euc4SndCLM.continuous.norm continuous_const)))
    ((Metric.isBounded_closedBall (x := (0 : Euc4)) (r := 2)).subset fun z hz => by
      rw [mem_closedBall_zero_iff]; have hs := v0_euc4_norm_sq_split z
      have h1 : ‖euc4FstCLM z‖ ≤ 3 / 2 := hz.2.1; have h2 : ‖euc4SndCLM z‖ ≤ 1 := hz.2.2
      nlinarith [norm_nonneg z, norm_nonneg (euc4FstCLM z), norm_nonneg (euc4SndCLM z)])
  have hFull_cl (i : J) : IsClosed (Full i) :=
    (SwarmGeom2BTransversePunctureRoute.isCompact_swarmFullThickTorus4D.image_of_continuousOn
      (((R i.1).torus i.2).htor_cd.continuousOn.mono ((R i.1).torus i.2).htor_dom_full)).isClosed
  have hD_cl (i : J) : IsClosed (D_thin i) :=
    (s2b_isCompact_modelPuncturedTorus4D.image_of_continuousOn
      (((R i.1).torus i.2).htor_cd.continuousOn.comp
        ((contDiffOn_torusNormalScale (1 / 2)).continuousOn.mono modelPuncturedTorus4D_subset_openDom)
        (fun _ hz => ((R i.1).torus i.2).htor_dom_full
          (modelPuncturedTorus4D_subset_swarmFullThickTorus4D
            (torusNormalScale_mem_torus (by norm_num) (by norm_num) hz))))).isClosed
  let K_tot (i : J) : Set M := (A_in i).F '' cdx25B_annulus ∪ Full i
  have hK_cl (i : J) : IsClosed (K_tot i) :=
    ((hAnn_cpt.image_of_continuousOn ((A_in i).hcd.continuousOn.mono (A_in i).hSub)).isClosed).union (hFull_cl i)
  have hK_pw : Pairwise (Disjoint on K_tot) := fun i j hij =>
    ((hAin_pw hij).union_right (hAin_disj_otherFull i j hij.symm)).union_left
      ((hAin_disj_otherFull j i hij).symm.union_right (hR_pw hij))
  have hK_lf : LocallyFinite K_tot := fun x => by
    obtain ⟨t₁, ht₁, hf₁⟩ := hAin_lf x; obtain ⟨t₂, ht₂, hf₂⟩ := hR_lf x
    refine ⟨t₁ ∩ t₂, Filter.inter_mem ht₁ ht₂, (hf₁.union hf₂).subset fun i hi => ?_⟩
    rcases hi with ⟨y, (hA | hF), hy₁, hy₂⟩; exacts [Or.inl ⟨y, hA, hy₁⟩, Or.inr ⟨y, hF, hy₂⟩]
  obtain ⟨U_sep, hUsep_open, hK_sub_Usep, hUsep_pw⟩ :=
    swRSplice_pairwise_disjoint_open_nhds hK_cl hK_pw hK_lf
  let _ : CompactSpace ClosedD2 := isCompact_iff_compactSpace.mp (isCompact_closedBall (0 : Euc2) 1)
  let _ : CompactSpace StandardHandle := instCompactSpaceProd
  let TopAll : Set M := ⋃ j : J, Set.range (CA_ext j).disc.framing ∪ Set.range (CB_ext j).disc.framing
  have hTopAll_cl : IsClosed TopAll := hTop_lf.isClosed_iUnion fun j =>
    (isCompact_range (CA_ext j).disc.framing.continuous).isClosed.union
      (isCompact_range (CB_ext j).disc.framing.continuous).isClosed
  have hFull_sub_ball (i : J) : Full i ⊆ (Qv.Q.cornerChart (cdxAstra25_partnerBase Sel i.2)).chart.imgOpenBall := by
    rintro _ ⟨z, hz, rfl⟩
    rw [((R i.1).torus i.2).torusMap_eq]
    exact (Qv.Q.cornerChart _).chart.scaledEmbed_subset_imgOpenBall (Qv.Q.cornerChart _).scale_four
      ⟨_, Metric.ball_subset_closedBall (swarmParTorusMap_mem_ball4 false
        ((R i.1).num.offset_bd i.2) ((R i.1).num.width_pos i.2) ((R i.1).num.width_bd i.2) hz), rfl⟩
  let V_junc (i : J) : Set M :=
    U_sep i ∩ N_room i ∩ (Qv.Q.cornerChart (cdxAstra25_partnerBase Sel i.2)).chart.imgOpenBall ∩
      (v0AllCapBdy Qv ∪ Z_obs)ᶜ ∩ TopAllᶜ ∩ (D_thin i)ᶜ
  have hVj_open (i : J) : IsOpen (V_junc i) :=
    (((((hUsep_open i).inter (hN_open i)).inter (Qv.Q.cornerChart _).chart.isOpen_imgOpenBall).inter
      ((v0AllCapBdy_isClosed Qv).union hZ_cl).isOpen_compl).inter hTopAll_cl.isOpen_compl).inter (hD_cl i).isOpen_compl
  have hVj_lf : LocallyFinite V_junc := fun x => by
    obtain ⟨U, hU, hfin⟩ := hFull.cornerChart_lf x
    refine ⟨U, hU, (hfin.biUnion fun l _ =>
      (Set.finite_univ : (Set.univ : Set Bool).Finite).prod (partnerBase_finite Sel l)).subset ?_⟩
    rintro ⟨b, p⟩ ⟨y, hyV, hyU⟩
    exact mem_biUnion (x := cdxAstra25_partnerBase Sel p)
      ⟨y, (Qv.Q.cornerChart _).chart.imgOpenBall_subset_imgBall hyV.1.1.1.2, hyU⟩ ⟨trivial, rfl⟩
  have hJoin : ∀ i : J, ∃ A_full : Cdx25B2RegularAnnulus M,
      (∀ q : attachingRegion, A_full.F (handleToEuc4 q.1) = (A_in i).F (handleToEuc4 q.1)) ∧
      (∀ q : attachingRegion, A_full.F (euc2ProdToEuc4 ((3 / 2 : ℝ) • q.1.1.1, q.1.2.1)) =
        ((((R i.1).torus i.2).torusMap ∘ torusNormalScale (1 / 2)) ∘ torusChordMap)
          (euc2ProdToEuc4 ((1 / 4 : ℝ) • tgReflX2D (b_q i) q.1.1.1, tgReflX2D (b_w i) q.1.2.1))) ∧
      A_full.F '' cdx25B_annulus ⊆ (A_in i).F '' cdx25B_annulus ∪ V_junc i ∪ (A_col i).F '' cdx25B_annulus ∧
      A_full.F '' cdx25B_openAnnulus ⊆ (A_in i).F '' cdx25B_annulus ∪ V_junc i ∪ (A_col i).F '' cdx25B_openAnnulus := by
    intro i
    have hRoom : ∀ q : attachingRegion, (A_col i).F (handleToEuc4 q.1) ∈ V_junc i := fun q => by
      have hq_open : handleToEuc4 q.1 ∈ cdx25B_openAnnulus :=
        ⟨by simpa [handleToEuc4] using (mem_sphere_zero_iff_norm.mp q.2).ge,
         by simpa [handleToEuc4] using (mem_sphere_zero_iff_norm.mp q.2).trans_lt (by norm_num),
         by simpa [handleToEuc4] using mem_closedBall_zero_iff.mp q.1.2.2⟩
      have hq_ann : handleToEuc4 q.1 ∈ cdx25B_annulus :=
        ⟨hq_open.1, hq_open.2.1.le, hq_open.2.2⟩
      have hmem_col : (A_col i).F (handleToEuc4 q.1) ∈ (A_col i).F '' cdx25B_annulus := ⟨_, hq_ann, rfl⟩
      have hmem_open : (A_col i).F (handleToEuc4 q.1) ∈ (A_col i).F '' cdx25B_openAnnulus := ⟨_, hq_open, rfl⟩
      have hnotD : (A_col i).F (handleToEuc4 q.1) ∉ D_thin i :=
        Set.disjoint_left.mp (hCol_disj_ownD i) hmem_open
      refine ⟨⟨⟨⟨⟨hK_sub_Usep i (Or.inr (hCol_subFull i hmem_col)), hCol_N i hmem_col⟩,
        hFull_sub_ball i (hCol_subFull i hmem_col)⟩,
        Set.disjoint_left.mp (hInCol_Z i) (Or.inr hmem_col)⟩, ?_⟩, hnotD⟩
      rintro ⟨_, ⟨j, rfl⟩, hj⟩
      rcases hj with ⟨p', hp'⟩ | ⟨p', hp'⟩
      · by_cases ho : (p'.1 : Euc 2) ∈ OpenD2
        · exact Set.disjoint_left.mp (hTop_disj_inCol j i) (Or.inl ⟨p', ho, hp'⟩) (Or.inr hmem_col)
        · have hpn : ‖(p'.1 : Euc 2)‖ = 1 := le_antisymm (mem_closedBall_zero_iff.mp p'.1.2)
            (le_of_not_gt fun h => ho (mem_ball_zero_iff.mpr h))
          let qa : attachingRegion := ⟨p', mem_sphere_zero_iff_norm.mpr hpn⟩
          have hDj : (A_col i).F (handleToEuc4 q.1) ∈ D_thin j :=
            ⟨torusBasisAMap qa, (torusBasis_mem_and_not_bdry.1 qa).1,
              ((CA_ext j).disc.agrees_boundary qa).symm.trans hp'⟩
          by_cases hji : j = i
          · subst hji; exact hnotD hDj
          · exact Set.disjoint_left.mp (hR_pw hji) (hD_sub_full j hDj) (hCol_subFull i hmem_col)
      · by_cases ho : (p'.1 : Euc 2) ∈ OpenD2
        · exact Set.disjoint_left.mp (hTop_disj_inCol j i) (Or.inr ⟨p', ho, hp'⟩) (Or.inr hmem_col)
        · have hpn : ‖(p'.1 : Euc 2)‖ = 1 := le_antisymm (mem_closedBall_zero_iff.mp p'.1.2)
            (le_of_not_gt fun h => ho (mem_ball_zero_iff.mpr h))
          let qb : attachingRegion := ⟨p', mem_sphere_zero_iff_norm.mpr hpn⟩
          have hDj : (A_col i).F (handleToEuc4 q.1) ∈ D_thin j :=
            ⟨torusBasisBMap qb, (torusBasis_mem_and_not_bdry.2 qb).1,
              ((CB_ext j).disc.agrees_boundary qb).symm.trans hp'⟩
          by_cases hji : j = i
          · subst hji; exact hnotD hDj
          · exact Set.disjoint_left.mp (hR_pw hji) (hD_sub_full j hDj) (hCol_subFull i hmem_col)
    obtain ⟨A_full, hIn, hOut, hAnn, hOpen, _⟩ := sub24_08D_join_two_regular_annuli (A_in i) (A_col i)
      (hVj_open i) (hSeam_in_col i) (hAin_disj_ownCol i) hRoom
    exact ⟨A_full, hIn, fun q => (hOut q).trans (hCol_out i q), hAnn, hOpen⟩
  choose A_full hAfull_in hAfull_out hAfull_ann hAfull_open using hJoin
  have hAfull_sub_Usep (i : J) : (A_full i).F '' cdx25B_annulus ⊆ U_sep i :=
    (hAfull_ann i).trans (union_subset (union_subset (fun _ h => hK_sub_Usep i (Or.inl h)) (fun _ h => h.1.1.1.1.1))
      (fun _ h => hK_sub_Usep i (Or.inr (hCol_subFull i h))))
  have hAfull_lf : LocallyFinite (fun i : J => (A_full i).F '' cdx25B_annulus) := fun x => by
    obtain ⟨t₁, ht₁, hf₁⟩ := hAin_lf x; obtain ⟨t₂, ht₂, hf₂⟩ := hVj_lf x; obtain ⟨t₃, ht₃, hf₃⟩ := hR_lf x
    refine ⟨t₁ ∩ (t₂ ∩ t₃), Filter.inter_mem ht₁ (Filter.inter_mem ht₂ ht₃),
      ((hf₁.union hf₂).union hf₃).subset fun i hi => ?_⟩
    rcases hi with ⟨y, hyA, hy₁, hy₂, hy₃⟩
    rcases hAfull_ann i hyA with (hIn | hV) | hCol
    · exact Or.inl (Or.inl ⟨y, hIn, hy₁⟩)
    · exact Or.inl (Or.inr ⟨y, hV, hy₂⟩)
    · exact Or.inr ⟨y, hCol_subFull i hCol, hy₃⟩
  obtain ⟨torMap, torDom, hPW, hSpec⟩ :=
    swRSplice02_twoBank_torusSide_to_disjoint_handles_and_topCaps (sep := sep) R hR_pw hR_lf
      CA_ext CB_ext hTop_lf hCA_good hCB_good hCA_fin hCB_fin hCA_disj_allD hCB_disj_allD
      b_q b_w A_full
      (fun i j hij => (hUsep_pw hij).mono (hAfull_sub_Usep i) (hAfull_sub_Usep j))
      hAfull_lf hAfull_out
      (fun i => (((hAin_disj_ownD i).union_left (Set.disjoint_left.mpr (by exact fun _ hV hD => hV.2 hD))).union_left
        (hCol_disj_ownD i)).mono_left (hAfull_open i))
      (fun i j hij => (hUsep_pw hij.symm).mono (hAfull_sub_Usep i) (fun _ h => hK_sub_Usep j (Or.inr (hD_sub_full j h))))
      (fun i j => ((((hTop_disj_inCol i j).mono_right subset_union_left).union_right
        (Set.disjoint_left.mpr (by exact fun _ hT hV => hV.1.2 (Set.mem_iUnion.mpr ⟨i, hT.imp
          (fun ⟨q, _, hq⟩ => ⟨q, hq⟩) (fun ⟨q, _, hq⟩ => ⟨q, hq⟩)⟩)))).union_right
        ((hTop_disj_inCol i j).mono_right subset_union_right)).mono_right (hAfull_ann j))
      N_room hN_open hN_small
      (fun i => (hAfull_ann i).trans (union_subset (union_subset (hAin_N i) (fun _ h => h.1.1.1.1.2)) (hCol_N i)))
      hD_N hZ_cl
      (fun i => ((((hInCol_Z i).mono_left subset_union_left).union_left
        (Set.disjoint_left.mpr (by exact fun _ hV hZ => hV.1.1.2 hZ))).union_left
        ((hInCol_Z i).mono_left subset_union_right)).mono_left (hAfull_ann i))
      hD_Z
  refine ⟨torMap, torDom, hPW, fun i => ?_⟩
  obtain ⟨h1, h2, h3, h4, h5, hSm, _, hBA, hBB, hKbB, hZ, hDiam, hGA, hGB, hFA, hFB, hOp⟩ := hSpec i
  exact ⟨h1, h2, h3, h4, h5, fun q => (hAfull_in i q).symm.trans (hSm q), hBA, hBB, hKbB, hZ, hDiam,
    hGA, hGB, hFA, hFB, hOp⟩

#print axioms swRSplice03_poleIncoming_to_twoBank_disjoint_handles_and_topCaps

end Poincare4DModern.Core
