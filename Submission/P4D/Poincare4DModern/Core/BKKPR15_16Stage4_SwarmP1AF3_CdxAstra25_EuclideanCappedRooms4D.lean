import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_CdxAstra25_EuclideanCappedTransfers4D
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_CdxAstra25_CappedExteriorAnnuli4D
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_CdxAstra25_CappedTransferRim4D
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_CdxAstraV3B_02E_DisjointSelectedCrossingRooms4D
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_CdxAstra25_CappedFramedExterior4D
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_CaseASep_07A_WidePlanCaseACollapse4D
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_CdxAstra25_CappedReceivingCollar4D

set_option maxSynthPendingDepth 3

noncomputable section


/-! On the explicit Euclidean handoff, the source rims of both actual
self-crossings can be chosen after the exterior tubes and full donor caps.
The transfers are individual operations on the same original family. -/
set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 1800000
noncomputable section
namespace Poincare4DModern.Core
open Set Metric Topology Function
open Poincare4DModern.DiffTop
open scoped Manifold ContDiff Classical

variable {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ,Euc4)) ∞ M]
  {r : M → HalfLine} {K : Set M} {ι : Type} {η : ControlRadius}
  {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius (stage4TwoRoundEta_v4 η)) K ι}
  {Q : P1APreparedStage3Output_v5 (stage4TwoRoundEta_v4 η) P} {hL : SwarmCliffordModelLiftEq_v5 Q}
  {S1 : SwarmV5.SwarmTorusStage1NeckHandoff Q hL} {oc : Sub24OutwardCaps Q hL}
  {sep : Extra05Round1SeparatedCapsV2 η Q hL oc S1}
  {G : Extra05EGenericCapFamily (s2bParBdry (S1 := S1) (hG_eq := sep.hG_eq))
    (s2bInitCap sep) P.orient (s2bZopen Q S1) (s2bZcore sep)} {Sel : Extra05EPunctureSelection G}

def cdxAstra25_transferProtection (R : Bool → CdxAstraV3BDonorFamily Sel)
    (C : ∀ b p s, SmoothCap4D (cdxAstra25_donorBasis (R b) p s))
    (A : Bool × S2BPuncIdx Sel → Cdx25B2RegularAnnulus M) : Set M :=
  ((⋃ b, ⋃ p, ((R b).torus p).torusMap '' swarmFullThickTorus4D) ∪
    ⋃ b, ⋃ p, ⋃ s, range (C b p s).disc.framing) ∪ ⋃ i, (A i).F '' cdx25B_annulus

/-- The closure of each source room misses all donor and tube data. The
physical rims of transfers at distinct marks therefore miss one another. -/
structure CdxAstra25SourceRooms (R : Bool → CdxAstraV3BDonorFamily Sel)
    (C : ∀ b p s, SmoothCap4D (cdxAstra25_donorBasis (R b) p s))
    (A : Bool × S2BPuncIdx Sel → Cdx25B2RegularAnnulus M)
    (U : S2BPuncIdx Sel → Set M) : Prop where
  isOpen : ∀ p, IsOpen (U p)
  contains : ∀ p, (G.C p.1).disc.core p.2.1 ∈ U p
  disjoint : Pairwise (Disjoint on U)
  protects : ∀ p, Disjoint (closure (U p)) (cdxAstra25_transferProtection R C A)
  transfers : ∀ b p, p.1 = (Sel.partner p.1 p.2).1 →
    CdxAstra25CappedSelfTransfer (R b) p (U p)ᶜ

theorem cdxAstra25_rooms_for_capped_transfers [Finite (S2BPuncIdx Sel)]
    (R : Bool → CdxAstraV3BDonorFamily Sel)
    (C : ∀ b p s, SmoothCap4D (cdxAstra25_donorBasis (R b) p s))
    (hFull : SwarmP1AStage3ExtraFull (stage4TwoRoundEta_v4 η) P Q hL)
    (marks : ∀ b p, Disjoint (((R b).torus p).torusMap '' swarmFullThickTorus4D)
      (cdxAstra25_crossingValues Sel))
    (caps : ∀ b, CdxAstra25DonorCaps (R b) (C b))
    {A : Bool × S2BPuncIdx Sel → Cdx25B2RegularAnnulus M}
    (hA : Disjoint (⋃ i, (A i).F '' cdx25B_annulus) (cdxAstra25_crossingValues Sel)) :
    ∃ U, CdxAstra25SourceRooms R C A U := by
  classical
  let O := cdxAstra25_transferProtection R C A
  have hcl : IsClosed O :=
    (((isCompact_iUnion fun b => isCompact_iUnion fun p =>
      SwarmGeom2BTransversePunctureRoute.isCompact_swarmFullThickTorus4D.image_of_continuousOn
        (((R b).torus p).htor_cd.continuousOn.mono ((R b).torus p).htor_dom_full)).union
      (isCompact_iUnion fun b => isCompact_iUnion fun p => isCompact_iUnion fun s =>
        isCompact_range (C b p s).disc.framing.continuous)).union
      (isCompact_iUnion fun i => cdx25B_regular_annulus_compact (A i))).isClosed
  have hmissing (p : S2BPuncIdx Sel) : (G.C p.1).disc.core p.2.1 ∉ O := by
    rintro ((h | h) | h)
    · obtain ⟨b,q,hq⟩ := mem_iUnion₂.mp h
      exact disjoint_left.mp (marks b q) hq ⟨p,rfl⟩
    · obtain ⟨b,h⟩ := mem_iUnion.mp h
      obtain ⟨q,h⟩ := mem_iUnion.mp h
      obtain ⟨s,hs⟩ := mem_iUnion.mp h
      exact disjoint_left.mp (caps b q s).2.2.2 hs (Or.inr ⟨p,rfl⟩)
    · exact disjoint_left.mp hA h ⟨p,rfl⟩
  have shrink (p : S2BPuncIdx Sel) : ∃ V : Set M, IsOpen V ∧
      (G.C p.1).disc.core p.2.1 ∈ V ∧ closure V ⊆ Oᶜ := by
    obtain ⟨F,hF,hFcl,hFO⟩ := exists_mem_nhds_isClosed_subset
      (hcl.isOpen_compl.mem_nhds (hmissing p))
    exact ⟨interior F,isOpen_interior,mem_interior_iff_mem_nhds.mpr hF,
      (closure_minimal interior_subset hFcl).trans hFO⟩
  choose V hV hmV hVc using shrink
  obtain ⟨U,op,mem,sub,pw,_⟩ := cdxAstraV3B_disjoint_selected_crossing_rooms Sel
    (fun _ => 1) (fun _ => 1) (fun _ => zero_lt_one) (fun _ => zero_lt_one) V hV hmV
  refine ⟨U,op,mem,pw,fun p => subset_compl_iff_disjoint_right.mp ((closure_mono (sub p)).trans (hVc p)),?_⟩
  exact fun b p hs => cdxAstra25_capped_self_transfer hFull (R b) p hs _ (op p).isClosed_compl
    (fun h => h (mem p))

#print axioms cdxAstra25_rooms_for_capped_transfers

theorem cdxAstra25_marked_handle_excludes_selected_body (h : CdxAstra25MarkedHandle Sel) :
    IsEmpty (CdxUltra25SelectedWideBodyData Sel) := by
  obtain ⟨_,_,_,b,_,_,_,_,_,_,_,right,_,selfHit,_,_⟩ := h
  refine ⟨fun D => ?_⟩
  have hB := (congrArg (fun z : SwarmV5.SwarmOblig2BParBranchIdx S1 sep.hG_eq =>
    z.2.1.isRight) selfHit.symm).trans right
  exact Bool.noConfusion (hB.symm.trans (caseASep_wideGlobalPlan_forces_all_caseA D.W b))

#print axioms cdxAstra25_marked_handle_excludes_selected_body

/-- Two actually occupied sides on a single separator, with donor caps,
exterior annuli and individually controlled transfers on the same data. -/
theorem cdxAstra25_euclidean_occupied_capped_transfers (η : ControlRadius) :
    let P := a4WitnessDETInput (p1aPieceInputRadius (stage4TwoRoundEta_v4 η))
    ∃ (Q : P1APreparedStage3Output_v5 (stage4TwoRoundEta_v4 η) P) (hL : SwarmCliffordModelLiftEq_v5 Q)
      (oc : Sub24OutwardCaps Q hL) (probe : Sub24ForeignBaseProbe Q hL)
      (ε : SwarmV5.SwarmV4CapLabel Q → ℝ) (S1 : SwarmV5.SwarmTorusStage1NeckHandoff Q hL)
      (sep : Extra05Round1SeparatedCapsV2 η Q hL oc S1)
      (G : Extra05EGenericCapFamily (s2bParBdry (S1 := S1) (hG_eq := sep.hG_eq))
        (s2bInitCap sep) P.orient (s2bZopen Q S1) (s2bZcore sep))
      (Sel : Extra05EPunctureSelection G)
      (R : Bool → CdxAstraV3BDonorFamily Sel)
      (C : ∀ b p s, SmoothCap4D (cdxAstra25_donorBasis (R b) p s)),
      Sub24ProtStage3Extra (stage4TwoRoundEta_v4 η) P Q hL ∧
      V0Stage1ClearV3_ClosedLoc ε
        ((oc.toF3S2.clean.carrierUnion ∪ probe.Z_probe ∪ extra05E_crescentUnion Q) ∪
          cdxUltra25B_angularReserveUnion Q) S1 ∧ SwM1DonorSepExtra sep ∧
      Finite (S2BPuncIdx Sel) ∧ CdxAstra25MarkedHandle Sel ∧
      (∀ p q, Disjoint (((R false).torus p).torusMap '' swarmFullThickTorus4D)
        (((R true).torus q).torusMap '' swarmFullThickTorus4D)) ∧
      (∀ b, CdxAstra25DonorCaps (R b) (C b)) ∧ CdxAstra25ForeignDonorClear R C ∧
      (∀ b p, Disjoint (((R b).torus p).torusMap '' swarmFullThickTorus4D) (cdxAstra25_crossingValues Sel)) ∧
      (∀ i, CdxAstra25CappedReceiverAt R C i) ∧ IsEmpty (CdxUltra25SelectedWideBodyData Sel) ∧
      (∀ θ, ∃ A U, CdxAstra25ExteriorData R C θ A ∧ CdxAstra25SourceRooms R C A U) ∧
      ∀ flip ρ, (∀ i, 0 < ρ i) → ∃ A U,
        CdxAstra25FramedExteriorData R C flip ρ A ∧ CdxAstra25SourceRooms R C A U := by
  classical
  intro P
  obtain ⟨Q,hL,oc,probe,ε,S1,sep,G,Sel,hEx,_,_,clear,H,extra,fin,marked⟩ :=
    cdxAstra25_euclidean_finite_enriched_crossings η
  let : Finite (S2BPuncIdx Sel) := fin
  have hw (k) : Disjoint (S1.B.swarmRetainedBase S1.ρ k) (v0AllCapBdy Q) :=
    (clear.1.1.2.2.2.2.1 k).mono_right ((cdx24P2_allCapBdy_sub_outCaps oc).trans
      (subset_union_left.trans (subset_union_left.trans subset_union_left)))
  obtain ⟨R,C,de,marks,caps,foreign,tubes⟩ :=
    cdxAstra25_capped_donors_with_exterior_annuli Sel hEx.toFull extra clear H hw
  refine ⟨Q,hL,oc,probe,ε,S1,sep,G,Sel,R,C,hEx,clear,extra,fin,marked,de,caps,foreign,marks,
    cdxAstra25_capped_receiving_collar R C caps foreign marks,cdxAstra25_marked_handle_excludes_selected_body marked,?_,?_⟩
  · intro θ
    obtain ⟨A,hA⟩ := tubes θ
    obtain ⟨_,_,hδ⟩ := hA.clearance
    have disj : Disjoint (⋃ i, (A i).F '' cdx25B_annulus) (cdxAstra25_crossingValues Sel) := by
      apply disjoint_left.mpr
      rintro _ h ⟨p,rfl⟩
      apply disjoint_left.mp hδ (Metric.self_subset_cthickening _ h)
      exact Or.inl (Or.inl (Or.inr (Or.inl (mem_iUnion.mpr ⟨p.1,p.2.1,rfl⟩))))
    obtain ⟨U,hU⟩ := cdxAstra25_rooms_for_capped_transfers R C hEx.toFull marks caps disj
    exact ⟨A,U,hA,hU⟩
  · intro flip ρ hρ
    obtain ⟨A,hA⟩ := cdxAstra25_framed_annuli_of_capped_donors R C caps
      (subset_union_left.trans (subset_union_left.trans subset_union_left)) clear H flip ρ hρ
    obtain ⟨U,hU⟩ := cdxAstra25_rooms_for_capped_transfers R C hEx.toFull marks caps hA.missesMarks
    exact ⟨A,U,hA,hU⟩

#print axioms cdxAstra25_euclidean_occupied_capped_transfers
end Poincare4DModern.Core
