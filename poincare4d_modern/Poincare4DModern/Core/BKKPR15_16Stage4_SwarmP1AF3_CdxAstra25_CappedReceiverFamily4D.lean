import Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_CdxAstra25_ReceiverInNeighborhood4D
import Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_CdxAstra25_LocallyFiniteCappedDonors4D

/-! Simultaneously choose the smoothed receiving bodies after fixing the exterior
annuli. Positive closed neighborhoods of the bodies are disjoint from all the tubes
and from each other. The full top frames are jointly injective above their union. -/
set_option autoImplicit false
set_option maxHeartbeats 1800000
noncomputable section
namespace Poincare4DModern.Core
open Set Metric Topology Function
open Poincare4DModern.DiffTop
open scoped Manifold ContDiff Classical
open private closed_top_union from
  Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_CdxAstra25_LocallyFiniteCappedDonors4D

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

abbrev cdxAstra25_topFrameEval
    {R : Bool → CdxAstraV3BDonorFamily Sel}
    (C : ∀ b p s, SmoothCap4D (cdxAstra25_donorBasis (R b) p s))
    (a : (Bool × S2BPuncIdx Sel) × Bool × StandardHandle) : M :=
  (C a.1.1 a.1.2 a.2.1).disc.framing a.2.2

/-- A receiving radius can be chosen arbitrarily close to the original angular rim
on each donor. Widths, orientations, and radii are independently prescribed. -/
def CdxAstra25CappedReceiverFamily (R : Bool → CdxAstraV3BDonorFamily Sel)
    (C : ∀ b p s, SmoothCap4D (cdxAstra25_donorBasis (R b) p s))
    (A : Bool × S2BPuncIdx Sel → Cdx25B2RegularAnnulus M) : Prop :=
  let I := Bool × S2BPuncIdx Sel
  ∃ cutoff : I → ℝ, (∀ i, 0 < cutoff i ∧ cutoff i < 1/4) ∧
    ∀ (c d : I → ℝ) (b : I → Bool), (∀ i, cutoff i ≤ c i ∧ c i < 1/4) →
      (∀ i, 0 < d i ∧ d i ≤ 1) →
      ∃ (L : I → Euc4 → M) (δ : I → ℝ),
        let N (i : I) := cthickening (δ i) (L i '' modelPuncturedTorus4D)
        (∀ i, CdxAstra25SplicedDonor R C i (c i) (d i) (b i) (L i)) ∧
        (∀ i, 0 < δ i ∧ N i ⊆ interior (((R i.1).torus i.2).torusMap '' swarmFullThickTorus4D)) ∧
        LocallyFinite N ∧ Pairwise (Disjoint on N) ∧
        Disjoint (⋃ i, N i) (⋃ i, (A i).F '' cdx25B_annulus) ∧
        InjOn (cdxAstra25_topFrameEval C) ((cdxAstra25_topFrameEval C) ⁻¹' ⋃ i, N i)

theorem cdxAstra25_capped_receiver_family_after_exterior
    (R : Bool → CdxAstraV3BDonorFamily Sel)
    (C : ∀ b p s, SmoothCap4D (cdxAstra25_donorBasis (R b) p s))
    (caps : ∀ b, CdxAstra25DonorCaps (R b) (C b))
    (foreign : CdxAstra25ForeignDonorClear R C)
    (marks : ∀ b p, Disjoint (((R b).torus p).torusMap '' swarmFullThickTorus4D)
      (cdxAstra25_crossingValues Sel))
    (pw : Pairwise (Disjoint on fun i : Bool × S2BPuncIdx Sel =>
      ((R i.1).torus i.2).torusMap '' swarmFullThickTorus4D))
    (torLF : LocallyFinite (fun i : Bool × S2BPuncIdx Sel =>
      ((R i.1).torus i.2).torusMap '' swarmFullThickTorus4D))
    (topLF : LocallyFinite (fun i : Bool × S2BPuncIdx Sel =>
      range (C i.1 i.2 false).disc.framing ∪ range (C i.1 i.2 true).disc.framing))
    {flip : Bool × S2BPuncIdx Sel → Bool} {ρ : Bool × S2BPuncIdx Sel → ℝ}
    {A : Bool × S2BPuncIdx Sel → Cdx25B2RegularAnnulus M}
    (ext : CdxAstra25LocallyFiniteFramedExterior R C flip ρ A) :
    CdxAstra25CappedReceiverFamily R C A := by
  classical
  let I := Bool × S2BPuncIdx Sel
  let full (i : I) := ((R i.1).torus i.2).torusMap '' swarmFullThickTorus4D
  let thin (i : I) := (((R i.1).torus i.2).torusMap ∘ torusNormalScale (1/2)) '' modelPuncturedTorus4D
  let tubes := ⋃ i, (A i).F '' cdx25B_annulus
  have tubeClosed : IsClosed tubes := ext.lf.isClosed_iUnion fun i => (cdx25B_regular_annulus_compact _).isClosed
  have thinClear (i : I) : thin i ⊆ tubesᶜ := by
    intro x hx hbad
    obtain ⟨j,hj⟩ := mem_iUnion.mp hbad
    obtain ⟨_,_,hδ⟩ := ext.clearance j
    exact disjoint_left.mp hδ (self_subset_cthickening _ hj)
      (Or.inr (mem_iUnion₂.mpr ⟨i.1,i.2,hx⟩))
  have topsClosed : IsClosed (⋃ (i : I) (s : Bool), range (C i.1 i.2 s).disc.framing) := by
    have eq : (⋃ (i : I) (s : Bool), range (C i.1 i.2 s).disc.framing) =
        ⋃ b, ⋃ p, ⋃ s, range (C b p s).disc.framing := by
      ext z
      constructor
      · intro hz
        obtain ⟨⟨b,p⟩,s,hs⟩ := mem_iUnion₂.mp hz
        exact mem_iUnion.mpr ⟨b,mem_iUnion₂.mpr ⟨p,s,hs⟩⟩
      · intro hz
        obtain ⟨b,hb⟩ := mem_iUnion.mp hz
        obtain ⟨p,s,hs⟩ := mem_iUnion₂.mp hb
        exact mem_iUnion₂.mpr ⟨(b,p),s,hs⟩
    rw [eq]
    exact closed_top_union R C topLF
  choose t ht ht' hbuild using fun i => cdxAstra25_capped_receiver_in_neighborhood R C caps foreign
    marks topsClosed i tubesᶜ tubeClosed.isOpen_compl (thinClear i)
  refine ⟨t,fun i => ⟨ht i,ht' i⟩,?_⟩
  intro c d b hc hd
  choose L hL hsub using fun i => hbuild i (c i) (hc i).1 (hc i).2 (d i) (hd i).1 (hd i).2 (b i)
  let B (i : I) := L i '' modelPuncturedTorus4D
  have compact (i : I) : IsCompact (B i) := by
    obtain ⟨_,_,hdom,hcd,_⟩ := hL i
    exact s2b_isCompact_modelPuncturedTorus4D.image_of_continuousOn (hcd.continuousOn.mono hdom)
  choose e he cover using fun i =>
    (compact i).exists_cthickening_subset_open (tubeClosed.isOpen_compl.inter isOpen_interior) (hsub i)
  choose f hf hinj using fun i => cdxAstra25_spliced_body_collision_clearance (hL i) topLF
  let δ (i : I) := min (e i) (f i)
  let N (i : I) := cthickening (δ i) (B i)
  have into (i : I) : N i ⊆ tubesᶜ ∩ interior (full i) :=
    (cthickening_mono (min_le_left ..) _).trans (cover i)
  have inFull (i : I) : N i ⊆ full i := (into i).trans (inter_subset_right.trans interior_subset)
  refine ⟨L,δ,hL,fun i => ⟨lt_min (he i) (hf i),(into i).trans inter_subset_right⟩,
    torLF.subset inFull,fun i j h => (pw h).mono (inFull i) (inFull j),
    disjoint_iUnion_left.mpr (fun i => subset_compl_iff_disjoint_right.mp ((into i).trans inter_subset_left)),?_⟩
  intro x hx y _ heq
  obtain ⟨i,hi⟩ := mem_iUnion.mp hx
  have hx' := cthickening_mono (min_le_right (e i) (f i)) (B i) hi
  apply hinj i hx' _ heq
  change cdxAstra25_topFrameEval C y ∈ cthickening (f i) (B i)
  rw [← heq]
  exact hx'

#print axioms cdxAstra25_capped_receiver_family_after_exterior
end Poincare4DModern.Core
