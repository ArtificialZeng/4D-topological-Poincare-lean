import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_CdxAstra25_CappedCrossingDonors4D
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_Sub24Prot_04B0_DonorNormalExpandAndPoleMatch4D

set_option maxSynthPendingDepth 3

noncomputable section


/-! An expanding receiving annulus on an occupied donor clears all chosen top-cap framings. -/
set_option autoImplicit false
set_option maxHeartbeats 1200000
noncomputable section
namespace Poincare4DModern.Core
open Set Metric Topology Function Filter
open Poincare4DModern.DiffTop
open scoped Manifold ContDiff Classical
open private halfScale_mem_full_04B0 from
  Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_Sub24Prot_04B0_DonorNormalExpandAndPoleMatch4D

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

private abbrev chordBox : Set Euc4 :=
  {z | ‖(euc4ToEuc2Prod z).1‖ ≤ 1/4 ∧ ‖(euc4ToEuc2Prod z).2‖ ≤ 1}

private theorem compact_chordBox : IsCompact chordBox := by
  let B := closedBall (0:Euc2) (1/4) ×ˢ closedBall (0:Euc2) 1
  have he : chordBox = euc2ProdToEuc4 '' B := by
    ext z
    constructor
    · intro hz
      exact ⟨euc4ToEuc2Prod z,⟨mem_closedBall_zero_iff.mpr hz.1,
        mem_closedBall_zero_iff.mpr hz.2⟩,euc2ProdToEuc4_euc4ToEuc2Prod z⟩
    · rintro ⟨w,hw,rfl⟩
      change ‖(euc4ToEuc2Prod (euc2ProdToEuc4 w)).1‖ ≤ 1/4 ∧ _
      rw [euc4ToEuc2Prod_euc2ProdToEuc4]
      exact ⟨mem_closedBall_zero_iff.mp hw.1,mem_closedBall_zero_iff.mp hw.2⟩
  rw [he]
  exact ((isCompact_closedBall _ _).prod (isCompact_closedBall _ _)).image contDiff_euc2ProdToEuc4.continuous

omit [SecondCountableTopology M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ,Euc4)) ∞ M] in
private theorem closed_rim_reserve (H : Euc4 → M) (hH : ContinuousOn H chordBox)
    {Z : Set M} (hZ : IsClosed Z)
    (rim : ∀ z ∈ cdxUltra25_literalDonorRimDom, H z ∉ Z) :
    ∃ t : ℝ, 0 < t ∧ t < 1/4 ∧ ∀ z ∈ chordBox, t ≤ ‖(euc4ToEuc2Prod z).1‖ → H z ∉ Z := by
  let _ : CompactSpace chordBox := isCompact_iff_compactSpace.mp compact_chordBox
  let bad : Set chordBox := (fun z : chordBox => H z.val) ⁻¹' Z
  have hb : IsCompact bad := (hZ.preimage (continuousOn_iff_continuous_domRestrict.mp hH)).isCompact
  let f (z : chordBox) := ‖(euc4ToEuc2Prod z.val).1‖
  have hf : Continuous f := euc4FstCLM.continuous.norm.comp continuous_subtype_val
  by_cases hn : bad.Nonempty
  · obtain ⟨v,hv,hm⟩ := hb.exists_isMaxOn hn hf.continuousOn
    have hvlt : f v < 1/4 := lt_of_le_of_ne v.property.1 (fun he => rim v.val ⟨he,v.property.2⟩ hv)
    have hv0 : 0 ≤ f v := norm_nonneg _
    refine ⟨(f v + 1/4)/2,by linarith,by linarith,?_⟩
    intro z hz ht hbad
    have hh := hm (show (⟨z,hz⟩ : chordBox) ∈ bad from hbad)
    change ‖(euc4ToEuc2Prod z).1‖ ≤ f v at hh
    linarith
  · exact ⟨1/8,by norm_num,by norm_num,fun z hz _ hbad => hn ⟨⟨z,hz⟩,hbad⟩⟩

private theorem own_rim_clear (D : CdxAstraV3BDonorFamily Sel)
    (C : ∀ p s, SmoothCap4D (cdxAstra25_donorBasis D p s))
    (caps : CdxAstra25DonorCaps D C) (p : S2BPuncIdx Sel) :
    let T := D.torus p
    let F := T.torusMap ∘ torusNormalScale (1/2)
    ∀ z ∈ cdxUltra25_literalDonorRimDom, ∀ s, F (torusChordMap z) ∉ range (C p s).disc.framing := by
  intro T F z hz s
  have hbase : torusChordMap z ∈ modelPuncturedTorus4D :=
    (cdxUltra25_chordMap_mem_donorLevel (1/16) z (hz.1.le.trans (by norm_num)) hz.2).mpr
      (by rw [hz.1]; norm_num)
  have hInj : InjOn F modelPuncturedTorus4D := fun x hx y hy he =>
    torusNormalScale_injOn (by norm_num) (by norm_num)
      (modelPuncturedTorus4D_subset_openDom hx) (modelPuncturedTorus4D_subset_openDom hy)
      (T.htor_inj_full (modelPuncturedTorus4D_subset_swarmFullThickTorus4D
        (torusNormalScale_mem_torus (by norm_num) (by norm_num) hx))
        (modelPuncturedTorus4D_subset_swarmFullThickTorus4D
        (torusNormalScale_mem_torus (by norm_num) (by norm_num) hy)) he)
  rintro ⟨u,hu⟩
  by_cases hopen : u.1.1 ∈ OpenD2
  · exact disjoint_left.mp (caps p s).2.2.1 ⟨u,hopen,hu⟩ ⟨_,hbase,rfl⟩
  · let a : attachingRegion := ⟨u,mem_sphere_zero_iff_norm.mpr
      ((mem_closedBall_zero_iff.mp u.1.2).antisymm (le_of_not_gt fun h => hopen (mem_ball_zero_iff.mpr h)))⟩
    have h := SwarmV5.torusChordInv_torusChordMap (w:=z) (by linarith [hz.1]) (by linarith [hz.2])
    have hsq := SwarmV5.torusChordInv_fst_norm_sq h.1
    rw [h.2,hz.1] at hsq
    cases s
    · have he := hInj (torusBasis_mem_and_not_bdry.1 a).1 hbase
        (((C p false).disc.agrees_boundary a).symm.trans hu)
      have hg := (SwarmV5.torusBasisA_dist_sq_gt_half a).2
      rw [he] at hg
      linarith
    · have he := hInj (torusBasis_mem_and_not_bdry.2 a).1 hbase
        (((C p true).disc.agrees_boundary a).symm.trans hu)
      have hg := (SwarmV5.torusBasisB_dist_sq_gt_half a).2
      rw [he] at hg
      linarith

/-- The full framed receiving annulus and its simultaneous clearances at an occupied donor. -/
def CdxAstra25CappedReceiverAt
    (R : Bool → CdxAstraV3BDonorFamily Sel)
    (C : ∀ b p s, SmoothCap4D (cdxAstra25_donorBasis (R b) p s))
    (i : Bool × S2BPuncIdx Sel) : Prop :=
    let T := (R i.1).torus i.2
    let F := T.torusMap ∘ torusNormalScale (1/2)
    let B := F '' modelPuncturedTorus4D
    let H := F ∘ torusChordMap
    ∃ c : ℝ, 0 < c ∧ c < 1/4 ∧ ∀ d : ℝ, 0 < d → d ≤ 1 → ∀ bq bw : Bool,
      ∃ A : Cdx25B2RegularAnnulus M,
        (∀ q : attachingRegion, A.F (handleToEuc4 q.1) =
          H (euc2ProdToEuc4 (c • tgReflX2D bq q.1.1.1,d • tgReflX2D bw q.1.2.1))) ∧
        (∀ q : attachingRegion, A.F (euc2ProdToEuc4 ((3/2:ℝ) • q.1.1.1,q.1.2.1)) =
          H (euc2ProdToEuc4 ((1/4:ℝ) • tgReflX2D bq q.1.1.1,tgReflX2D bw q.1.2.1))) ∧
        (∀ (j : Bool × S2BPuncIdx Sel) s,
          Disjoint (A.F '' cdx25B_annulus) (range (C j.1 j.2 s).disc.framing)) ∧
        Disjoint (A.F '' cdx25B_openAnnulus) B ∧
        (∀ k, Disjoint (B ∪ A.F '' cdx25B_annulus) (S1.T k).stage.toThickened.thickening) ∧
        Disjoint (B ∪ A.F '' cdx25B_annulus) (v0AllCapBdy Q ∪ cdxAstra25_crossingValues Sel) ∧
        HasControlDiameter r (stage4PieceRadius_A3 (stage4TwoRoundEta_v4 η)) (B ∪ A.F '' cdx25B_annulus) ∧
        B ∪ A.F '' cdx25B_annulus ⊆ T.torusMap '' swarmFullThickTorus4D

/-- On the chosen capped bank, one receiving radius clears every full top cap
for all input normal widths and reflection bits. Both end maps retain their full
attaching-region parameters. -/
theorem cdxAstra25_capped_receiving_collar
    (R : Bool → CdxAstraV3BDonorFamily Sel)
    (C : ∀ b p s, SmoothCap4D (cdxAstra25_donorBasis (R b) p s))
    (caps : ∀ b, CdxAstra25DonorCaps (R b) (C b))
    (foreign : CdxAstra25ForeignDonorClear R C)
    (marks : ∀ b p, Disjoint (((R b).torus p).torusMap '' swarmFullThickTorus4D)
      (cdxAstra25_crossingValues Sel)) (i : Bool × S2BPuncIdx Sel) :
    CdxAstra25CappedReceiverAt R C i := by
  unfold CdxAstra25CappedReceiverAt
  intro T F B H
  let D := R i.1
  let p := i.2
  let _ : CompactSpace ClosedD2 := isCompact_iff_compactSpace.mp (isCompact_closedBall (0:Euc2) 1)
  let _ : CompactSpace StandardHandle := instCompactSpaceProd
  let own := ⋃ s : Bool, range (C i.1 p s).disc.framing
  have hCl : IsClosed own := isClosed_iUnion_of_finite fun s =>
    (isCompact_range (C i.1 p s).disc.framing.continuous).isClosed
  have hF : ContinuousOn F swarmFullThickTorus4D := T.htor_cd.continuousOn.comp
    ((contDiffOn_torusNormalScale (1/2)).continuousOn.mono fun _ hz =>
      (swarmFullThickTorus4D_subset_openDom hz).1) (fun _ hz => T.htor_dom_full (halfScale_mem_full_04B0 hz))
  have hH : ContinuousOn H chordBox := hF.comp
    (SwarmV5.contDiffOn_torusChordMap.continuousOn.mono fun z hz =>
      by change ‖(euc4ToEuc2Prod z).1‖ < 2; linarith [hz.1]) (fun z hz => by
        rw [← euc2ProdToEuc4_euc4ToEuc2Prod z]
        exact SwarmV5.torusChordMap_mem_swarmFullThickTorus4D (hz.1.trans (by norm_num)) hz.2)
  obtain ⟨t,ht,ht',hTop⟩ := closed_rim_reserve H hH hCl fun z hz h => by
    obtain ⟨s,hs⟩ := mem_iUnion.mp h
    exact own_rim_clear D (C i.1) (caps i.1) p z hz s hs
  have hs : B ⊆ T.torusMap '' modelPuncturedTorus4D := by
    rintro _ ⟨z,hz,rfl⟩
    exact ⟨_,torusNormalScale_mem_torus (by norm_num : (0:ℝ) < 1/2) (by norm_num) hz,rfl⟩
  obtain ⟨a,ha,ha',_,_,hSt,hWall,hSmall⟩ := cdxUltra25_transfer_reserved_actual_rim T
    (fun k => (D.properties.2.2.1 p k).mono_left hs) (D.properties.2.2.2.2.1 p)
  let c := max t (3/16 + a)
  have htc : t ≤ c := le_max_left ..
  have hac : 3/16 + a ≤ c := le_max_right ..
  have hc : 0 < c := ht.trans_le htc
  have hc' : c < 1/4 := max_lt ht' (by linarith)
  have hca : a ≤ c^2 := by
    have he := mul_nonneg (show 0 ≤ 1/16-a by linarith) (show 0 ≤ 9/16-a by linarith)
    have hsqr := sq_le_sq' (show -c ≤ 3/16+a by linarith) hac
    nlinarith
  refine ⟨c,hc,hc',fun d hd hd' bq bw => ?_⟩
  obtain ⟨A,hIn,hOut,hSub,hFull,hOpen⟩ := sub24Prot_04B0_donor_collar_expand T hc hc' hd hd' bq bw
  have hCollar : A.F '' cdx25B_annulus ⊆ H '' cdxUltra25_literalDonorCollarDom a := by
    rintro x hx
    obtain ⟨z,hz,rfl⟩ := hSub hx
    refine ⟨z,⟨hca.trans (by nlinarith [hz.1,norm_nonneg (euc4ToEuc2Prod z).1]),hz.2⟩,rfl⟩
  have hRes := union_subset_union_right B hCollar
  have hAll := union_subset (hs.trans (image_mono modelPuncturedTorus4D_subset_swarmFullThickTorus4D)) hFull
  refine ⟨A,hIn,hOut,?_,hOpen,fun k => (hSt k).mono_left hRes,
    (hWall.mono_left hRes).union_right ((marks i.1 p).mono_left hAll),hSmall.mono hRes,hAll⟩
  intro j s
  by_cases hij : i = j
  · subst j
    apply disjoint_left.mpr
    intro x hx hhit
    obtain ⟨z,hz,rfl⟩ := hSub hx
    exact hTop z hz.2 (htc.trans hz.1) (mem_iUnion.mpr ⟨s,hhit⟩)
  · exact (foreign j i s hij).symm.mono_left hFull

#print axioms cdxAstra25_capped_receiving_collar
end Poincare4DModern.Core
