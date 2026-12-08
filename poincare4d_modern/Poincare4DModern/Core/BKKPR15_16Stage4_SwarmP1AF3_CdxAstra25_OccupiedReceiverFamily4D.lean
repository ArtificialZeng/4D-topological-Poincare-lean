import Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_CdxAstra25_CappedReceiverFamily4D
import Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_CdxAstra25_EuclideanCappedRooms4D

/-! The same actual separated input supplies the crossings, the protected
exterior tubes, and the embedded capped receiving bodies on both banks. -/
set_option autoImplicit false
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
  {Q : P1APreparedStage3Output_v5 (stage4TwoRoundEta_v4 η) P}
  {hL : SwarmCliffordModelLiftEq_v5 Q}
  {S1 : SwarmV5.SwarmTorusStage1NeckHandoff Q hL} {oc : Sub24OutwardCaps Q hL}
  {sep : Extra05Round1SeparatedCapsV2 η Q hL oc S1}
  {G : Extra05EGenericCapFamily (s2bParBdry (S1 := S1) (hG_eq := sep.hG_eq))
    (s2bInitCap sep) P.orient (s2bZopen Q S1) (s2bZcore sep)}
  {Sel : Extra05EPunctureSelection G}

/-- Fix the donors and caps first. For any requested full-framing widths and signs,
one choice of exterior tubes works for all later choices of receiving widths and
source room cutoffs. -/
def CdxAstra25ProtectedReceivers (R : Bool → CdxAstraV3BDonorFamily Sel)
    (C : ∀ b p s, SmoothCap4D (cdxAstra25_donorBasis (R b) p s)) : Prop :=
  let I := Bool × S2BPuncIdx Sel
  ∀ (flip : I → Bool) (width : I → ℝ), (∀ i, 0 < width i) →
    ∃ A, CdxAstra25LocallyFiniteFramedExterior R C flip width A ∧ CdxAstra25CappedReceiverFamily R C A ∧
    ∀ a b : S2BPuncIdx Sel → ℝ, (∀ p, 0 < a p) → (∀ p, 0 < b p) →
      ∃ U, CdxAstra25SourceRooms R C A U ∧ LocallyFinite (fun p => closure (U p)) ∧
        Pairwise (fun p q => Disjoint (closure (U p)) (closure (U q))) ∧
        ∀ p i (v : ClosedD2), (G.C i).disc.core v ∈ closure (U p) →
          (i = p.1 ∧ v.1 ∈ ball p.2.1.1 (a p)) ∨
          (i = (Sel.partner p.1 p.2).1 ∧ v.1 ∈ ball (Sel.partner p.1 p.2).2.1 (b p))

theorem cdxAstra25_protected_receivers_on_enriched_separator
    (Sel : Extra05EPunctureSelection G)
    (hFull : SwarmP1AStage3ExtraFull (stage4TwoRoundEta_v4 η) P Q hL)
    (extra : SwM1DonorSepExtra sep)
    {ε : SwarmV5.SwarmV4CapLabel Q → ℝ} {Z : Set M}
    (hCar : oc.toF3S2.clean.carrierUnion ⊆ Z)
    (clear : V0Stage1ClearV3_ClosedLoc ε (Z ∪ cdxUltra25B_angularReserveUnion Q) S1)
    (halfway : Sub24ProtStage1HalfwayNeck Q hL S1) :
    ∃ (R : Bool → CdxAstraV3BDonorFamily Sel)
      (C : ∀ b p s, SmoothCap4D (cdxAstra25_donorBasis (R b) p s)),
      (∀ b, CdxAstra25DonorCaps (R b) (C b)) ∧ CdxAstra25ProtectedReceivers R C := by
  obtain ⟨R,C,banks,marks,caps,foreign,torLF,topLF⟩ :=
    cdxSolUltra_cap_selected_donors_off_all_crossings Sel hFull extra clear
  have pw : Pairwise (Disjoint on fun i : Bool × S2BPuncIdx Sel =>
      ((R i.1).torus i.2).torusMap '' swarmFullThickTorus4D) := by
    rintro ⟨b,p⟩ ⟨c,q⟩ h
    cases b <;> cases c
    · exact (R false).properties.1 (fun he => h (congrArg (Prod.mk false) he))
    · exact banks p q
    · exact (banks q p).symm
    · exact (R true).properties.1 (fun he => h (congrArg (Prod.mk true) he))
  refine ⟨R,C,caps,?_⟩
  intro flip width hw
  obtain ⟨A,ext⟩ := cdxAstra25_locally_finite_framed_annuli R C caps topLF
    (hCar.trans subset_union_left) clear halfway flip width hw
  exact ⟨A,ext,cdxAstra25_capped_receiver_family_after_exterior R C caps foreign marks pw torLF topLF ext,
    cdxAstra25_locally_finite_capped_rooms R C hFull marks caps topLF ext.lf ext.missesMarks⟩

/-- The marked handle contains both a genuine A and a genuine B self-hit. Each
has the two protected capped receivers and exterior annuli on this separator. -/
theorem cdxAstra25_euclidean_occupied_receiver_family (η : ControlRadius) :
    let P := a4WitnessDETInput (p1aPieceInputRadius (stage4TwoRoundEta_v4 η))
    ∃ (Q : P1APreparedStage3Output_v5 (stage4TwoRoundEta_v4 η) P) (hL : SwarmCliffordModelLiftEq_v5 Q)
      (oc : Sub24OutwardCaps Q hL) (probe : Sub24ForeignBaseProbe Q hL)
      (ε : SwarmV5.SwarmV4CapLabel Q → ℝ) (S1 : SwarmV5.SwarmTorusStage1NeckHandoff Q hL)
      (sep : Extra05Round1SeparatedCapsV2 η Q hL oc S1)
      (G : Extra05EGenericCapFamily (s2bParBdry (S1 := S1) (hG_eq := sep.hG_eq))
        (s2bInitCap sep) P.orient (s2bZopen Q S1) (s2bZcore sep))
      (Sel : Extra05EPunctureSelection G) (R : Bool → CdxAstraV3BDonorFamily Sel)
      (C : ∀ b p s, SmoothCap4D (cdxAstra25_donorBasis (R b) p s)),
      Sub24ProtStage3Extra (stage4TwoRoundEta_v4 η) P Q hL ∧
      (∀ i, 0 < ε i ∧ ε i ≤ 1/4) ∧ (∀ l, ε ⟨l,extra05_capAIdx Q l⟩ ≤ oc.toF3S2.deltaInjA l/2) ∧
      V0Stage1ClearV3_ClosedLoc ε ((oc.toF3S2.clean.carrierUnion ∪ probe.Z_probe ∪ extra05E_crescentUnion Q)
        ∪ cdxUltra25B_angularReserveUnion Q) S1 ∧
      SwM1DonorSepExtra sep ∧ Finite (S2BPuncIdx Sel) ∧ CdxAstra25MarkedHandle Sel ∧
      IsEmpty (CdxUltra25SelectedWideBodyData Sel) ∧
      (∀ b, CdxAstra25DonorCaps (R b) (C b)) ∧ CdxAstra25ProtectedReceivers R C := by
  intro P
  obtain ⟨Q,hL,oc,probe,ε,S1,sep,G,Sel,hEx,hε,hεA,clear,halfway,extra,fin,marked⟩ :=
    cdxAstra25_euclidean_finite_enriched_crossings η
  obtain ⟨R,C,caps,good⟩ := cdxAstra25_protected_receivers_on_enriched_separator Sel hEx.toFull extra
    (subset_union_left.trans subset_union_left) clear halfway
  exact ⟨Q,hL,oc,probe,ε,S1,sep,G,Sel,R,C,hEx,hε,hεA,clear,extra,fin,marked,
    cdxAstra25_marked_handle_excludes_selected_body marked,caps,good⟩

#print axioms cdxAstra25_protected_receivers_on_enriched_separator
#print axioms cdxAstra25_euclidean_occupied_receiver_family
end Poincare4DModern.Core
