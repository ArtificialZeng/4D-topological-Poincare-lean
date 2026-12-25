import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_CdxAstra25_EuclideanCappedRooms4D
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_CdxUltra25_TransferReceivingPole4D

set_option maxSynthPendingDepth 3

noncomputable section


/-! The last contact with the retained base along each angular ray from an
assigned transverse pole to the protected receiving face. -/
set_option autoImplicit false
set_option maxHeartbeats 1200000
noncomputable section
namespace Poincare4DModern.Core
open Set Metric Topology Function Filter
open Poincare4DModern.DiffTop
open scoped Manifold ContDiff Classical
open private halfScale_mem_full_04B0 from
  Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_Sub24Prot_04B0_DonorNormalExpandAndPoleMatch4D

private theorem last_contact {M : Type} [MetricSpace M] {Z : Set M} (hZ : IsClosed Z)
    {b c : ℝ} (hb : 0 ≤ b) (hbc : b ≤ c) {f : ℝ → M}
    (hf : ContinuousOn f (Icc 0 c)) (hin : f b ∈ Z) (hout : f c ∉ Z) :
    ∃ t ∈ Ico b c, f t ∈ frontier Z ∧ ∀ s ∈ Ioc t c, f s ∉ Z := by
  let I := Icc (0:ℝ) c
  let _ : CompactSpace I := isCompact_iff_compactSpace.mp isCompact_Icc
  let B : Set I := (fun s : I => f s.val) ⁻¹' Z
  have hcB : IsCompact B := (hZ.preimage (continuousOn_iff_continuous_domRestrict.mp hf)).isCompact
  let i : I := ⟨b,hb,hbc⟩
  obtain ⟨u,hu,hmax⟩ := hcB.exists_isMaxOn (show B.Nonempty from ⟨i,hin⟩)
    (show ContinuousOn (fun s : I => s.val) B from continuous_subtype_val.continuousOn)
  have hbu : b ≤ u.val := hmax (show i ∈ B from hin)
  have huc : u.val < c := lt_of_le_of_ne u.property.2 (fun he => hout (he ▸ (show f u.val ∈ Z from hu)))
  have hafter (s : ℝ) (hs : s ∈ Ioc u.val c) : f s ∉ Z :=
    fun h => hs.1.not_ge (hmax (show (⟨s,u.property.1.trans hs.1.le,hs.2⟩ : I) ∈ B from h))
  refine ⟨u.val,⟨hbu,huc⟩,⟨hZ.closure_eq.symm ▸ hu,?_⟩,hafter⟩
  intro h
  obtain ⟨e,he,hball⟩ := Metric.isOpen_iff.mp isOpen_interior _ h
  obtain ⟨d,hd,hclose⟩ := Metric.continuousWithinAt_iff.mp (hf u.val u.property) e he
  let s := u.val + min (c-u.val) d / 2
  have hg : 0 < min (c-u.val) d := lt_min (sub_pos.mpr huc) hd
  have h1 : u.val < s := by dsimp [s]; linarith
  have h2 : s ≤ c := by dsimp [s]; linarith [min_le_left (c-u.val) d]
  have h3 : dist s u.val < d := by
    rw [Real.dist_eq,abs_of_pos (sub_pos.mpr h1)]
    dsimp [s]; linarith [min_le_right (c-u.val) d]
  exact hafter s ⟨h1,h2⟩ (interior_subset (hball (mem_ball.mpr (hclose ⟨u.property.1.trans h1.le,h2⟩ h3))))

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

/-- Every angular direction of the assigned donor reaches the frontier at a
last radius before the very same clear receiving face. The positive lower
bound works for every direction. No regularity of the exit radius is needed. -/
theorem cdxAstra25_assigned_donor_last_retained_contact
    (R : Bool → CdxAstraV3BDonorFamily Sel)
    (C : ∀ b p s, SmoothCap4D (cdxAstra25_donorBasis (R b) p s))
    (i : Bool × S2BPuncIdx Sel) (hReceiver : CdxAstra25CappedReceiverAt R C i) :
    let T := (R i.1).torus i.2
    let H := T.torusMap ∘ torusNormalScale (1/2) ∘ torusChordMap
    let Z := S1.B.swarmRetainedBase S1.ρ (cdxAstra25_partnerBase Sel i.2)
    ∃ (c a : ℝ) (A : Cdx25B2RegularAnnulus M), 0 < a ∧ a < c ∧ c < 1/4 ∧
      (∀ q : attachingRegion, A.F (handleToEuc4 q.1) = H (euc2ProdToEuc4 (c • q.1.1.1,q.1.2.1))) ∧
      (∀ (j : Bool × S2BPuncIdx Sel) s, Disjoint (A.F '' cdx25B_annulus) (range (C j.1 j.2 s).disc.framing)) ∧
      (∀ θ : BoundaryS1, ∃ t ∈ Ico a c,
        H (euc2ProdToEuc4 (t • θ.val,0)) ∈ frontier Z ∧
        ∀ s ∈ Ioc t c, H (euc2ProdToEuc4 (s • θ.val,0)) ∉ Z) := by
  intro T H Z
  obtain ⟨c,hc,hc',collar⟩ := hReceiver
  obtain ⟨A,hI,_,hCaps,_,hStage,_,_,_⟩ := collar 1 zero_lt_one le_rfl true true
  have hid (v : Euc 2) : tgReflX2D true v = v := by ext k; fin_cases k <;> simp [tgReflX2D]
  simp only [hid,one_smul] at hI
  let k := cdxAstra25_partnerBase Sel i.2
  have hRet : Z ⊆ (S1.T k).stage.toThickened.thickening := by rw [S1.stage1_thickening_eq]; exact subset_union_left
  have hZ : IsClosed Z := (s2b_isCompact_swarmRetainedBase S1 k).isClosed
  let f (v : Euc 2) := H (euc2ProdToEuc4 (v,0))
  have hf : ContinuousOn f (closedBall 0 (1/4 : ℝ)) := by
    let L (v : Euc 2) := euc2ProdToEuc4 (v,0)
    have hLcont : Continuous L := contDiff_euc2ProdToEuc4.continuous.comp
      (continuous_id.prodMk continuous_const)
    have hq (v : Euc 2) (hv : v ∈ closedBall 0 (1/4 : ℝ)) :
        torusChordMap (L v) ∈ swarmFullThickTorus4D :=
      SwarmV5.torusChordMap_mem_swarmFullThickTorus4D ((mem_closedBall_zero_iff.mp hv).trans (by norm_num)) (by simp)
    have htor := T.htor_cd.continuousOn.comp
      ((contDiffOn_torusNormalScale (1/2)).continuousOn.mono fun _ hx =>
        (swarmFullThickTorus4D_subset_openDom hx).1) fun _ hx => T.htor_dom_full (halfScale_mem_full_04B0 hx)
    apply htor.comp _ hq
    exact SwarmV5.contDiffOn_torusChordMap.continuousOn.comp hLcont.continuousOn (by
      intro v hv
      change ‖(euc4ToEuc2Prod (euc2ProdToEuc4 (v,0))).1‖ < 2
      rw [euc4ToEuc2Prod_euc2ProdToEuc4]
      linarith [mem_closedBall_zero_iff.mp hv])
  obtain ⟨z,hz,hh,hs,_,_⟩ := (R i.1).properties.2.2.2.2.2 i.2
  have h0 : f 0 ∈ interior Z := by
    have hi := cdx24_strictRetained_mem_interior S1 k
      (z,⟨0,mem_closedBall_self zero_le_one⟩) (hz.trans ((Q.Q.bandStart_lt_half _).trans (by norm_num)))
      (mem_ball_self zero_lt_one) hs
    rw [(S1.B.swarmF_core_eq S1.ρ k z).trans hh] at hi
    have hzero : euc2ProdToEuc4 (0,0) = 0 := euc2ProdToEuc4CLM.map_zero
    have he : torusNormalScale (1/2) (torusChordMap 0) = torusChordMap 0 := by
      rw [← hzero,torusChordMap, euc4ToEuc2Prod_euc2ProdToEuc4]
      rw [torusNormalScale_torusThickMap (norm_chordS1 (by norm_num)) (norm_chordS1 (by norm_num)) (by simp),smul_zero]
    change T.torusMap (torusNormalScale (1/2) (torusChordMap (euc2ProdToEuc4 (0,0)))) ∈ _
    rwa [hzero,he]
  have hf0 := hf.continuousAt (closedBall_mem_nhds (0:Euc 2) (by norm_num : (0:ℝ)<1/4))
  obtain ⟨δ,hδ,hsmall⟩ := Metric.mem_nhds_iff.mp (hf0 (isOpen_interior.mem_nhds h0))
  let a := min c δ / 2
  have ha : 0 < a := half_pos (lt_min hc hδ)
  have hac : a < c := by dsimp [a]; linarith [min_le_left c δ]
  have haδ : a < δ := by dsimp [a]; linarith [min_le_right c δ]
  refine ⟨c,a,A,ha,hac,hc',hI,hCaps,?_⟩
  intro θ
  have hnorm (s : ℝ) (hs : 0 ≤ s) : ‖s • θ.val‖ = s := by
    rw [norm_smul,Real.norm_of_nonneg hs,mem_sphere_zero_iff_norm.mp θ.property,mul_one]
  apply last_contact hZ ha.le hac.le (f := fun t => f (t • θ.val))
    (hf.comp ((continuous_id.smul continuous_const).continuousOn) (fun s h => mem_closedBall_zero_iff.mpr
      ((hnorm s h.1).symm ▸ h.2.trans hc'.le)))
    (interior_subset (hsmall (mem_ball_zero_iff.mpr ((hnorm a ha.le).symm ▸ haδ))))
  let q : attachingRegion := ⟨(boundaryS1ToD2 θ,⟨0,mem_closedBall_self zero_le_one⟩),θ.property⟩
  have hq : handleToEuc4 q.1 ∈ cdx25B_annulus := by
    simpa [handleToEuc4] using cdx25B2_param_mem (by norm_num : (1:ℝ) ≤ 1) (by norm_num) q
  intro href
  exact disjoint_left.mp (hStage k) (Or.inr ⟨_,hq,rfl⟩) (hRet ((hI q).symm ▸ href))

/-- The angular last-contact locus is realized on a capped donor assigned to
an actual selected B self-crossing of the enriched Euclidean handoff. -/
theorem cdxAstra25_euclidean_B_pole_last_contact (η : ControlRadius) :
    let P := a4WitnessDETInput (p1aPieceInputRadius (stage4TwoRoundEta_v4 η))
    ∃ (Q : P1APreparedStage3Output_v5 (stage4TwoRoundEta_v4 η) P) (hL : SwarmCliffordModelLiftEq_v5 Q)
      (oc : Sub24OutwardCaps Q hL) (probe : Sub24ForeignBaseProbe Q hL)
      (ε : SwarmV5.SwarmV4CapLabel Q → ℝ) (S1 : SwarmV5.SwarmTorusStage1NeckHandoff Q hL)
      (sep : Extra05Round1SeparatedCapsV2 η Q hL oc S1)
      (G : Extra05EGenericCapFamily (s2bParBdry (S1 := S1) (hG_eq := sep.hG_eq))
        (s2bInitCap sep) P.orient (s2bZopen Q S1) (s2bZcore sep))
      (Sel : Extra05EPunctureSelection G) (p : S2BPuncIdx Sel)
      (R : Bool → CdxAstraV3BDonorFamily Sel) (C : ∀ b p s, SmoothCap4D (cdxAstra25_donorBasis (R b) p s)),
      Sub24ProtStage3Extra (stage4TwoRoundEta_v4 η) P Q hL ∧
      V0Stage1ClearV3_ClosedLoc ε
        ((oc.toF3S2.clean.carrierUnion ∪ probe.Z_probe ∪ extra05E_crescentUnion Q) ∪
          cdxUltra25B_angularReserveUnion Q) S1 ∧
      p.1.2.1.isRight = true ∧ p.1 = (Sel.partner p.1 p.2).1 ∧ (s2bZcore sep p.1).Nonempty ∧
      (∀ b, CdxAstra25DonorCaps (R b) (C b)) ∧
      ∀ b : Bool,
        let T := (R b).torus p
        let H := T.torusMap ∘ torusNormalScale (1/2) ∘ torusChordMap
        let Z := S1.B.swarmRetainedBase S1.ρ (cdxAstra25_partnerBase Sel p)
        ∃ (c a : ℝ) (A : Cdx25B2RegularAnnulus Euc4), 0 < a ∧ a < c ∧ c < 1/4 ∧
          (∀ q : attachingRegion, A.F (handleToEuc4 q.1) = H (euc2ProdToEuc4 (c • q.1.1.1,q.1.2.1))) ∧
          (∀ (j : Bool × S2BPuncIdx Sel) s, Disjoint (A.F '' cdx25B_annulus) (range (C j.1 j.2 s).disc.framing)) ∧
          ∀ θ : BoundaryS1, ∃ t ∈ Ico a c,
            H (euc2ProdToEuc4 (t • θ.val,0)) ∈ frontier Z ∧
            ∀ s ∈ Ioc t c, H (euc2ProdToEuc4 (s • θ.val,0)) ∉ Z := by
  intro P
  obtain ⟨Q,hL,oc,probe,ε,S1,sep,G,Sel,R,C,hEx,clear,_,_,marked,_,caps,_,_,receiver,_,_,_⟩ :=
    cdxAstra25_euclidean_occupied_capped_transfers η
  obtain ⟨_,_,_,p,_,_,_,_,_,_,_,right,_,selfHit,_,inh⟩ := marked
  exact ⟨Q,hL,oc,probe,ε,S1,sep,G,Sel,p,R,C,hEx,clear,right,selfHit,inh,caps,fun b =>
    cdxAstra25_assigned_donor_last_retained_contact R C (b,p) (receiver (b,p))⟩

#print axioms cdxAstra25_euclidean_B_pole_last_contact
#print axioms cdxAstra25_assigned_donor_last_retained_contact
end Poincare4DModern.Core
