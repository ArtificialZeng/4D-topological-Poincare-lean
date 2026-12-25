import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_CdxSolUltra_02F_GloballyCappedCrossingDonors4D
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_CdxAstra25_CappedReceivingCollar4D
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_SwRSplice_01B_TubedDonorHandleSplice4D

set_option maxSynthPendingDepth 3

noncomputable section


/-!
The receiving collar can be absorbed without leaving the assigned full donor.
In particular the smoothing near its outer seam can be confined to the
interior of that donor, away from every top cap and the original hits.
This gives simultaneous pairwise-disjoint receiving bodies on the actual
two-bank selection. The source-to-receiver annulus is not constructed here.
-/

set_option autoImplicit false
set_option maxHeartbeats 1100000
set_option maxRecDepth 4096
noncomputable section

namespace Poincare4DModern.Core
open Set Metric Topology Function Filter
open Poincare4DModern.DiffTop
open scoped Manifold ContDiff Classical

open private selectedHit_lf from
  Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_CdxAstraV3B_02E_DisjointSelectedCrossingRooms4D

section Interior
variable {M : Type} [MetricSpace M] [ChartedSpace Euc4 M]
  [IsManifold (𝓘(ℝ,Euc4)) ∞ M]

/-- Strict normal width gives a literal open interior of the full model,
including the seam of the half-normal donor. -/
private theorem halfModel_mem_fullInterior (z : Euc4)
    (hz : z ∈ modelPuncturedTorus4D) :
    torusNormalScale (1/2) z ∈ interior swarmFullThickTorus4D := by
  let U : Set Euc4 := torusThickOpenDom ∩ {w | ‖torusThickInvV w‖ < 1}
  have hU : IsOpen U := ((contDiff_snd.comp_contDiffOn
      (contDiff_snd.comp_contDiffOn contDiffOn_torusThickInv)).continuousOn.norm).isOpen_inter_preimage
      isOpen_torusThickOpenDom isOpen_Iio
  have hSub : U ⊆ swarmFullThickTorus4D := by
    rintro w ⟨hw,hv⟩
    have h1 : 0 < ‖(euc4ToEuc2Prod w).1‖ := by linarith only [hw.1]
    have h2 : 0 < ‖(euc4ToEuc2Prod w).2‖ := by linarith only [hw.2.2.1]
    have hθ : ‖torusThickInvTheta w‖ = 1 := by
      unfold torusThickInvTheta
      rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos h1, inv_mul_cancel₀ h1.ne']
    have hφ : ‖torusThickInvPhi w‖ = 1 := by
      unfold torusThickInvPhi
      rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos h2, inv_mul_cancel₀ h2.ne']
    exact ⟨_,_,_,hθ,hφ,hv.le,(torusThickMap_torusThickInv hw).symm⟩
  apply interior_maximal hSub hU
  rcases hz with ⟨⟨⟨θ,φ⟩,v⟩,_,rfl⟩
  have hθ := mem_sphere_zero_iff_norm.mp θ.2
  have hφ := mem_sphere_zero_iff_norm.mp φ.2
  have hv := mem_closedBall_zero_iff.mp v.2
  have hhalf : ‖(1/2 : ℝ) • v.1‖ ≤ 1/2 := by
    rw [norm_smul,Real.norm_of_nonneg (by norm_num : (0:ℝ) ≤ 1/2)]
    exact mul_le_of_le_one_right (by norm_num) hv
  rw [torusNormalScale_torusThickMap hθ hφ hv]
  refine ⟨torusThickMap_mem_openDom hθ hφ (hhalf.trans (by norm_num)),?_⟩
  change ‖torusThickInvV (torusThickMap _ _ _)‖ < 1
  rw [(torusThickInv_leftInverse hθ hφ (hhalf.trans (by norm_num))).2.2]
  exact hhalf.trans_lt (by norm_num)

/-- The half-normal donor image is in the open interior of the full donor,
not just a subset of the full donor. -/
theorem cdxSolUltra_halfModel_image_mem_fullInterior
    (F : Euc4 → M) {U : Set Euc4}
    (hU : IsOpen U) (hDom : swarmFullThickTorus4D ⊆ U)
    (hF : ContMDiffOn (𝓘(ℝ,Euc4)) (𝓘(ℝ,Euc4)) ∞ F U)
    (hBij : ∀ z ∈ U, Bijective (fderiv ℝ (chartAt Euc4 (F z) ∘ F) z))
    {z : Euc4} (hz : z ∈ modelPuncturedTorus4D) :
    (F ∘ torusNormalScale (1/2)) z ∈ interior (F '' swarmFullThickTorus4D) := by
  have hOp : IsOpen (F '' interior swarmFullThickTorus4D) :=
    isOpen_image_of_contMDiffOn_bijective_fderiv hU hF hBij isOpen_interior
      (interior_subset.trans hDom)
  exact interior_maximal (image_mono interior_subset) hOp
    ⟨_,halfModel_mem_fullInterior z hz,rfl⟩

end Interior

section Assigned
variable {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ,Euc4)) ∞ M]
  {r : M → HalfLine} {K : Set M} {ι : Type} {η : ControlRadius}
  {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius (stage4TwoRoundEta_v4 η)) K ι}
  {Q : P1APreparedStage3Output_v5 (stage4TwoRoundEta_v4 η) P}
  {hL : SwarmCliffordModelLiftEq_v5 Q}
  {S1 : SwarmV5.SwarmTorusStage1NeckHandoff Q hL}
  {oc : Sub24OutwardCaps Q hL} {sep : Extra05Round1SeparatedCapsV2 η Q hL oc S1}
  {G : Extra05EGenericCapFamily (s2bParBdry (S1 := S1) (hG_eq := sep.hG_eq))
    (s2bInitCap sep) P.orient (s2bZopen Q S1) (s2bZcore sep)}
  {Sel : Extra05EPunctureSelection G}

private theorem crossingValues_closed (Sel : Extra05EPunctureSelection G) :
    IsClosed (cdxAstra25_crossingValues Sel) := by
  let mark (p : S2BPuncIdx Sel) := (G.C p.1).disc.core p.2.1
  have he : cdxAstra25_crossingValues Sel = ⋃ p, ({mark p} : Set M) := by
    ext m; constructor
    · rintro ⟨p,rfl⟩
      exact mem_iUnion.mpr ⟨p,rfl⟩
    · intro hm
      obtain ⟨p,hp⟩ := mem_iUnion.mp hm
      exact ⟨p,(mem_singleton_iff.mp hp).symm⟩
  rw [he]
  exact (selectedHit_lf Sel).isClosed_iUnion (fun _ => isClosed_singleton)

/-- Both outer seam smoothing and the absorbed receiver remain inside one
full donor, while all of the chosen top caps stay clear of it on their
open cap domains. The seam now starts at an arbitrary thin inner radius
on the actual donor rather than requiring smoothing room hypotheses. -/
def CdxSolUltraAbsorbedCappedReceiver
    (R : Bool → CdxAstraV3BDonorFamily Sel)
    (C : ∀ b p s, SmoothCap4D (cdxAstra25_donorBasis (R b) p s))
    (i : Bool × S2BPuncIdx Sel) : Prop :=
  let T := (R i.1).torus i.2
  let F := T.torusMap ∘ torusNormalScale (1/2)
  let H := F ∘ torusChordMap
  ∃ c : ℝ, 0 < c ∧ c < 1/4 ∧
    ∀ d : ℝ, 0 < d → d ≤ 1 → ∀ bq : Bool,
    ∃ (L : Euc4 → M) (U : Set Euc4),
      IsOpen U ∧ modelPuncturedTorus4D ⊆ U ∧
      ContMDiffOn (𝓘(ℝ,Euc4)) (𝓘(ℝ,Euc4)) ∞ L U ∧
      (∀ z ∈ U, Bijective (fderiv ℝ (chartAt Euc4 (L z) ∘ L) z)) ∧
      InjOn L modelPuncturedTorus4D ∧
      (∀ q : attachingRegion, L (torusThickMap
        (SwarmV5.swarmNeckSeamParam bq ⟨q.1.1.1,q.2⟩).1.1.1
        (SwarmV5.swarmNeckSeamParam bq ⟨q.1.1.1,q.2⟩).1.2.1 q.1.2.1) =
        H (euc2ProdToEuc4 (c • tgReflX2D bq q.1.1.1,d • q.1.2.1))) ∧
      (∀ q : attachingRegion, L (torusBasisAMap q) = F (torusBasisAMap q)) ∧
      (∀ q : attachingRegion, L (torusBasisBMap q) = F (torusBasisBMap q)) ∧
      L '' modelPuncturedTorus4D ⊆ T.torusMap '' swarmFullThickTorus4D ∧
      (∀ k, Disjoint (L '' modelPuncturedTorus4D) (S1.T k).stage.toThickened.thickening) ∧
      Disjoint (L '' modelPuncturedTorus4D) (v0AllCapBdy Q ∪ cdxAstra25_crossingValues Sel) ∧
      Disjoint (L '' modelPuncturedTorus4D) (v6StepDKbB Q) ∧
      HasControlDiameter r (stage4PieceRadius_A3 (stage4TwoRoundEta_v4 η))
        (L '' modelPuncturedTorus4D) ∧
      ∀ (j : Bool × S2BPuncIdx Sel) s, Disjoint
        ((C j.1 j.2 s).disc.framing '' {q : StandardHandle | q.1.1 ∈ OpenD2})
        (L '' modelPuncturedTorus4D)

theorem cdxSolUltra_absorbed_capped_receiver
    (R : Bool → CdxAstraV3BDonorFamily Sel)
    (C : ∀ b p s, SmoothCap4D (cdxAstra25_donorBasis (R b) p s))
    (hCaps : ∀ b, CdxAstra25DonorCaps (R b) (C b))
    (hForeign : CdxAstra25ForeignDonorClear R C)
    (hMarks : ∀ b p, Disjoint (((R b).torus p).torusMap '' swarmFullThickTorus4D)
      (cdxAstra25_crossingValues Sel))
    (hLF : LocallyFinite (fun i : Bool × S2BPuncIdx Sel =>
      range (C i.1 i.2 false).disc.framing ∪ range (C i.1 i.2 true).disc.framing))
    (i : Bool × S2BPuncIdx Sel) :
    CdxSolUltraAbsorbedCappedReceiver R C i := by
  classical
  unfold CdxSolUltraAbsorbedCappedReceiver
  intro T F H
  obtain ⟨c,hc,hc',build⟩ := cdxAstra25_capped_receiving_collar R C hCaps hForeign hMarks i
  refine ⟨c,hc,hc',?_⟩
  intro d hd hd' bq
  obtain ⟨A,hIn,hOut,hCapClear,hAopen,hStage,hWall,_,hFull⟩ := build d hd hd' bq true
  have hid (v : Euc2) : tgReflX2D true v = v := by ext k; fin_cases k <;> simp [tgReflX2D]
  simp only [hid] at hIn hOut
  let full := T.torusMap '' swarmFullThickTorus4D
  let B := F '' modelPuncturedTorus4D
  let O := (cdxAstra25_stageUnion S1 ∪ v0AllCapBdy Q) ∪ cdxAstra25_crossingValues Sel
  let Top := ⋃ j : Bool × S2BPuncIdx Sel,
    range (C j.1 j.2 false).disc.framing ∪ range (C j.1 j.2 true).disc.framing
  let _ : CompactSpace ClosedD2 := isCompact_iff_compactSpace.mp (isCompact_closedBall (0:Euc2) 1)
  let _ : CompactSpace StandardHandle := instCompactSpaceProd
  have hTopC : IsClosed Top := hLF.isClosed_iUnion fun j =>
    (isCompact_range (C j.1 j.2 false).disc.framing.continuous).isClosed.union
      (isCompact_range (C j.1 j.2 true).disc.framing.continuous).isClosed
  have hOC : IsClosed O := (((s2b_stage1_thickening_lf S1).isClosed_iUnion fun k =>
      (S1.T k).stage.toThickened.isCompact_thickening.isClosed).union
      (v0AllCapBdy_isClosed Q)).union (crossingValues_closed Sel)
  have hSafe : Disjoint (B ∪ A.F '' cdx25B_annulus) O :=
    ((disjoint_iUnion_right.mpr hStage).union_right (hWall.mono_right subset_union_left)).union_right
      (hWall.mono_right subset_union_right)
  have hATop : Disjoint (A.F '' cdx25B_annulus) Top := by
    apply disjoint_iUnion_right.mpr
    intro j
    exact (hCapClear j false).union_right (hCapClear j true)
  let V := interior full ∩ Oᶜ ∩ Topᶜ
  have hV : IsOpen V := (isOpen_interior.inter hOC.isOpen_compl).inter hTopC.isOpen_compl
  have rim (q : attachingRegion) :
      H (euc2ProdToEuc4 ((1/4 : ℝ) • q.1.1.1,q.1.2.1)) ∈ V := by
    have hn : ‖((1/4 : ℝ) • q.1.1.1)‖ = 1/4 := by
      rw [norm_smul,Real.norm_of_nonneg (by norm_num),mem_sphere_zero_iff_norm.mp q.2,mul_one]
    have hm : torusChordMap (euc2ProdToEuc4 ((1/4 : ℝ) • q.1.1.1,q.1.2.1)) ∈ modelPuncturedTorus4D :=
      torusChordMap_mem_modelPuncturedTorus4D
        (by rw [euc4ToEuc2Prod_euc2ProdToEuc4,hn])
        (by rw [euc4ToEuc2Prod_euc2ProdToEuc4,hn]; norm_num)
        (by rw [euc4ToEuc2Prod_euc2ProdToEuc4]; exact mem_closedBall_zero_iff.mp q.1.2.2)
    let q' : attachingRegion :=
      ⟨(⟨tgReflX2D bq q.1.1.1,mem_closedBall_zero_iff.mpr
        (by rw [tgReflX2D_norm]; exact (mem_sphere_zero_iff_norm.mp q.2).le)⟩,q.1.2),
        mem_sphere_zero_iff_norm.mpr (by rw [tgReflX2D_norm]; exact mem_sphere_zero_iff_norm.mp q.2)⟩
    have hAR : H (euc2ProdToEuc4 ((1/4 : ℝ) • q.1.1.1,q.1.2.1)) ∈ A.F '' cdx25B_annulus := by
      refine ⟨euc2ProdToEuc4 ((3/2 : ℝ) • q'.1.1.1,q'.1.2.1),
        cdx25B2_param_mem (by norm_num) (by norm_num) q',?_⟩
      rw [hOut q']
      change H (euc2ProdToEuc4 ((1/4 : ℝ) • tgReflX2D bq (tgReflX2D bq q.1.1.1),q.1.2.1)) = _
      rw [tgReflX2D_invol]
    exact ⟨⟨cdxSolUltra_halfModel_image_mem_fullInterior T.torusMap T.htor_open T.htor_dom_full
      T.htor_cd T.htor_bij hm, disjoint_left.mp hSafe (Or.inr hAR)⟩,
      disjoint_left.mp hATop hAR⟩
  obtain ⟨L,U,hU,hSub,hCD,hBij,hInj,hSeam,_,hA,hB,hImg,_⟩ :=
    swRSplice_glue_annulus_onto_thinDonor_torusMap T (by norm_num : (0:ℝ) < 1/2)
      (by norm_num) bq A hOut hAopen hV rim
  have hInto : L '' modelPuncturedTorus4D ⊆ full := by
    intro z hz
    rcases hImg hz with (ha | hv) | hb
    · exact hFull (Or.inr ha)
    · exact interior_subset hv.1.1
    · exact hFull (Or.inl hb)
  have hAvoid : Disjoint (L '' modelPuncturedTorus4D) O := by
    apply disjoint_left.mpr
    intro z hz ho
    rcases hImg hz with (ha | hv) | hb
    · exact disjoint_left.mp hSafe (Or.inr ha) ho
    · exact hv.1.2 ho
    · exact disjoint_left.mp hSafe (Or.inl hb) ho
  refine ⟨L,U,hU,hSub,hCD,hBij,hInj,(fun q => (hSeam q).symm.trans (hIn q)),hA,hB,hInto,
    (fun k => hAvoid.mono_right ((subset_iUnion (fun l => (S1.T l).stage.toThickened.thickening) k).trans
      (show cdxAstra25_stageUnion S1 ⊆ O from subset_union_left.trans subset_union_left))),
    hAvoid.mono_right (union_subset (subset_union_right.trans subset_union_left) subset_union_right),
    hAvoid.mono_right (swCaseAAlt_v6StepDKbB_subset_v0AllCapBdy.trans
      (subset_union_right.trans subset_union_left)), T.small.mono hInto,?_⟩
  intro j s
  apply disjoint_left.mpr
  intro z hz hL
  rcases hImg hL with (ha | hv) | hb
  · exact disjoint_left.mp (hCapClear j s) ha (Set.image_subset_range _ _ hz)
  · have ht : z ∈ Top := by
      apply mem_iUnion.mpr
      refine ⟨j,?_⟩
      cases s
      · exact Or.inl (Set.image_subset_range _ _ hz)
      · exact Or.inr (Set.image_subset_range _ _ hz)
    exact hv.2 ht
  · by_cases he : j = i
    · subst j
      exact disjoint_left.mp (hCaps i.1 i.2 s).2.2.1 hz hb
    · exact disjoint_left.mp (hForeign j i s (Ne.symm he))
        (Set.image_subset_range _ _ hz) (hFull (Or.inl hb))

/-- Both banks can now be equipped with capped receiving bodies,
without imposing any open smoothing rooms as input. Their containment
in the full pairwise-disjoint donor envelopes implies simultaneous
pairwise disjointness for arbitrary individual widths/reflections. -/
theorem cdxSolUltra_twoBanks_absorbed_capped_receivers
    (Sel : Extra05EPunctureSelection G)
    (hFull : SwarmP1AStage3ExtraFull (stage4TwoRoundEta_v4 η) P Q hL)
    (hExtra : SwM1DonorSepExtra sep)
    {ε : SwarmV5.SwarmV4CapLabel Q → ℝ} {Z : Set M}
    (clear : V0Stage1ClearV3_ClosedLoc ε (Z ∪ cdxUltra25B_angularReserveUnion Q) S1) :
    ∃ (R : Bool → CdxAstraV3BDonorFamily Sel)
      (C : ∀ b p s, SmoothCap4D (cdxAstra25_donorBasis (R b) p s)),
      Pairwise (Disjoint on fun i : Bool × S2BPuncIdx Sel =>
        ((R i.1).torus i.2).torusMap '' swarmFullThickTorus4D) ∧
      LocallyFinite (fun i : Bool × S2BPuncIdx Sel =>
        ((R i.1).torus i.2).torusMap '' swarmFullThickTorus4D) ∧
      LocallyFinite (fun i : Bool × S2BPuncIdx Sel =>
        range (C i.1 i.2 false).disc.framing ∪ range (C i.1 i.2 true).disc.framing) ∧
      (∀ b, CdxAstra25DonorCaps (R b) (C b)) ∧
      (∀ i, CdxSolUltraAbsorbedCappedReceiver R C i) := by
  obtain ⟨R,C,hDE,hMarks,hCaps,hForeign,hLF,hTopLF⟩ :=
    cdxSolUltra_cap_selected_donors_off_all_crossings Sel hFull hExtra clear
  refine ⟨R,C,?_,hLF,hTopLF,hCaps,
    cdxSolUltra_absorbed_capped_receiver R C hCaps hForeign hMarks hTopLF⟩
  rintro ⟨b,p⟩ ⟨c,q⟩ hn
  cases b <;> cases c
  · exact (R false).properties.1 (fun he => hn (congrArg (Prod.mk false) he))
  · exact hDE p q
  · exact (hDE q p).symm
  · exact (R true).properties.1 (fun he => hn (congrArg (Prod.mk true) he))

end Assigned

#print axioms cdxSolUltra_halfModel_image_mem_fullInterior
#print axioms cdxSolUltra_absorbed_capped_receiver
#print axioms cdxSolUltra_twoBanks_absorbed_capped_receivers
end Poincare4DModern.Core
