import Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_CdxAstra25_DonorInterior4D
import Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_CdxAstra25_CappedReceiverSplice4D

/-! Move the receiving face after the exterior tubes have been chosen.
The entire smoothed capped body fits in any prescribed open neighborhood
of the original punctured donor, uniformly in the new normal width. -/
set_option autoImplicit false
set_option maxHeartbeats 1600000
noncomputable section
namespace Poincare4DModern.Core
open Set Metric Topology Function
open Poincare4DModern.DiffTop
open scoped Manifold ContDiff Classical
open private halfScale_mem_full_04B0 from
  Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_Sub24Prot_04B0_DonorNormalExpandAndPoleMatch4D
open private chordBox closed_rim_reserve own_rim_clear from
  Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_CdxAstra25_CappedReceivingCollar4D

variable {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ,Euc4)) ∞ M]
  {r : M → HalfLine} {K : Set M} {ι : Type} {η : ControlRadius}
  {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius (stage4TwoRoundEta_v4 η)) K ι}
  {Q : P1APreparedStage3Output_v5 (stage4TwoRoundEta_v4 η) P}
  {hL : SwarmCliffordModelLiftEq_v5 Q}
  {S1 : SwarmV5.SwarmTorusStage1NeckHandoff Q hL} {oc : Sub24OutwardCaps Q hL}
  {sep : Extra05Round1SeparatedCapsV2 η Q hL oc S1}
  {G : Extra05EGenericCapFamily (s2bParBdry (S1 := S1) (hG_eq := sep.hG_eq))
    (s2bInitCap sep) P.orient (s2bZopen Q S1) (s2bZcore sep)}
  {Sel : Extra05EPunctureSelection G}

/-- Every sufficiently large receiving radius below the old rim works, including
after a neighborhood of the thin body has been prescribed. -/
theorem cdxAstra25_capped_receiver_in_neighborhood
    (R : Bool → CdxAstraV3BDonorFamily Sel)
    (C : ∀ b p s, SmoothCap4D (cdxAstra25_donorBasis (R b) p s))
    (caps : ∀ b, CdxAstra25DonorCaps (R b) (C b))
    (foreign : CdxAstra25ForeignDonorClear R C)
    (marks : ∀ b p, Disjoint (((R b).torus p).torusMap '' swarmFullThickTorus4D)
      (cdxAstra25_crossingValues Sel))
    (topClosed : IsClosed (⋃ (j : Bool × S2BPuncIdx Sel) (s : Bool), range (C j.1 j.2 s).disc.framing))
    (i : Bool × S2BPuncIdx Sel) (O : Set M) (hO : IsOpen O)
    (hInside : (((R i.1).torus i.2).torusMap ∘ torusNormalScale (1/2)) '' modelPuncturedTorus4D ⊆ O) :
    ∃ t : ℝ, 0 < t ∧ t < 1/4 ∧ ∀ c : ℝ, t ≤ c → c < 1/4 → ∀ d : ℝ, 0 < d → d ≤ 1 →
      ∀ bq : Bool, ∃ L : Euc4 → M, CdxAstra25SplicedDonor R C i c d bq L ∧
        L '' modelPuncturedTorus4D ⊆ O ∩ interior (((R i.1).torus i.2).torusMap '' swarmFullThickTorus4D) := by
  let T := (R i.1).torus i.2
  let F := T.torusMap ∘ torusNormalScale (1/2)
  let H := F ∘ torusChordMap
  let B := F '' modelPuncturedTorus4D
  let full := T.torusMap '' swarmFullThickTorus4D
  let V := O ∩ interior full
  have hV : IsOpen V := hO.inter isOpen_interior
  have hBi : B ⊆ interior full := (image_mono modelPuncturedTorus4D_subset_swarmFullThickTorus4D).trans
    (cdxAstra25_contracted_full_donor_interior T (by norm_num) (by norm_num))
  have hBV : B ⊆ V := subset_inter hInside hBi
  let tops := ⋃ (j : Bool × S2BPuncIdx Sel) (s : Bool), range (C j.1 j.2 s).disc.framing
  let wall := cdxAstra25_stageUnion S1 ∪ v0AllCapBdy Q
  have hWall : IsClosed wall := ((s2b_stage1_thickening_lf S1).isClosed_iUnion
    fun k => (S1.T k).stage.toThickened.isCompact_thickening.isClosed).union (v0AllCapBdy_isClosed Q)
  have hsub : B ⊆ T.torusMap '' modelPuncturedTorus4D := by
    rintro _ ⟨z,hz,rfl⟩
    exact ⟨_,torusNormalScale_mem_torus (by norm_num : (0:ℝ) < 1/2) (by norm_num) hz,rfl⟩
  have hbWall : Disjoint B wall := (disjoint_iUnion_right.mpr
    fun k => ((R i.1).properties.2.2.1 i.2 k).mono_left hsub).union_right ((R i.1).properties.2.2.2.2.1 i.2)
  have hF : ContinuousOn F swarmFullThickTorus4D := T.htor_cd.continuousOn.comp
    ((contDiffOn_torusNormalScale (1/2)).continuousOn.mono fun _ hz =>
      (swarmFullThickTorus4D_subset_openDom hz).1) (fun _ hz => T.htor_dom_full (halfScale_mem_full_04B0 hz))
  have hH : ContinuousOn H chordBox := hF.comp
    (SwarmV5.contDiffOn_torusChordMap.continuousOn.mono fun z hz =>
      by change ‖(euc4ToEuc2Prod z).1‖ < 2; linarith [hz.1]) (fun z hz => by
        rw [← euc2ProdToEuc4_euc4ToEuc2Prod z]
        exact SwarmV5.torusChordMap_mem_swarmFullThickTorus4D (hz.1.trans (by norm_num)) hz.2)
  have hRim (z : Euc4) (hz : z ∈ cdxUltra25_literalDonorRimDom) : H z ∈ B := by
    refine ⟨_,?_,rfl⟩
    apply (cdxUltra25_chordMap_mem_donorLevel (1/16) z (hz.1.le.trans (by norm_num)) hz.2).mpr
    rw [hz.1]
    norm_num
  let bad := Vᶜ ∪ wall ∪ tops
  have hbad : IsClosed bad := (hV.isClosed_compl.union hWall).union topClosed
  obtain ⟨t,ht,ht',safe⟩ := closed_rim_reserve H hH hbad fun z hz => by
    have hm := hRim z hz
    rintro ((hout | hw) | hc)
    · exact hout (hBV hm)
    · exact disjoint_left.mp hbWall hm hw
    · obtain ⟨j,s,hs⟩ := mem_iUnion₂.mp hc
      by_cases he : j = i
      · subst j
        exact own_rim_clear (R i.1) (C i.1) (caps i.1) i.2 z hz s hs
      · exact disjoint_left.mp (foreign j i s (Ne.symm he)) hs (interior_subset (hBi hm))
  refine ⟨t,ht,ht',?_⟩
  intro c htc hc d hd hd' bq
  obtain ⟨A,hi,ho,hcarrier,hfull,hOpen⟩ :=
    sub24Prot_04B0_donor_collar_expand T (ht.trans_le htc) hc hd hd' bq true
  have hid (v : Euc2) : tgReflX2D true v = v := by ext k; fin_cases k <;> simp [tgReflX2D]
  simp only [hid] at hi ho
  have hSafe : Disjoint (A.F '' cdx25B_annulus) bad := by
    apply disjoint_left.mpr
    intro z hz
    obtain ⟨w,hw,rfl⟩ := hcarrier hz
    exact safe w hw.2 (htc.trans hw.1)
  have hAV : A.F '' cdx25B_annulus ⊆ V := by
    intro z hz
    by_contra hn
    exact disjoint_left.mp hSafe hz (Or.inl (Or.inl hn))
  have hAW : Disjoint (B ∪ A.F '' cdx25B_annulus) wall :=
    hbWall.union_left (hSafe.mono_right (fun _ h => Or.inl (Or.inr h)))
  have hAll : B ∪ A.F '' cdx25B_annulus ⊆ full := union_subset (hBi.trans interior_subset) hfull
  have hVrim (q : attachingRegion) :
      H (euc2ProdToEuc4 ((1/4:ℝ) • q.1.1.1,q.1.2.1)) ∈ V := by
    apply hBV
    apply hRim
    constructor
    · simp only [euc4ToEuc2Prod_euc2ProdToEuc4,norm_smul,
        Real.norm_of_nonneg (by norm_num : (0:ℝ) ≤ 1/4),mem_sphere_zero_iff_norm.mp q.2,mul_one]
    · simpa only [euc4ToEuc2Prod_euc2ProdToEuc4] using mem_closedBall_zero_iff.mp q.1.2.2
  obtain ⟨L,hL,hImage⟩ := cdxAstra25_splice_given_receiver R C caps foreign i c d bq A hi ho
    (fun j s => hSafe.mono_right fun _ h => Or.inr (mem_iUnion₂.mpr ⟨j,s,h⟩)) hOpen
    (fun k => hAW.mono_right fun _ h => Or.inl (mem_iUnion.mpr ⟨k,h⟩))
    ((hAW.mono_right subset_union_right).union_right ((marks i.1 i.2).mono_left hAll))
    hAll topClosed V hV hVrim
  exact ⟨L,hL,hImage.trans (union_subset (union_subset hBV hAV) Subset.rfl)⟩

#print axioms cdxAstra25_capped_receiver_in_neighborhood
end Poincare4DModern.Core
