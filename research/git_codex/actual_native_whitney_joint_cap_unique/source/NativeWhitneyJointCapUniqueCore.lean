import NativeWhitneyJointCapUniqueTarget
import MixedGermTransport
import RelativeReplacementComposition
import OriginalMixedPreparationCore
import OriginalMixedCollaredCore

noncomputable section
set_option autoImplicit false
namespace Poincare4D.ActualNativeWhitneyJointGeneralPosition

open Set Function Filter Metric Topology
open scoped Manifold ContDiff
open DifferentialGeometry.Topology (CellBoundary)
open ManifoldRelativeImmersion (IPlane JFour RelativeReplacement relativeReplacement_trans relativeReplacement_mono)
open ActualFixedSheetTransverseStep (NativeMixedSurjectiveOn)
open ActualWholeWhitneyBoundarySection (complexLens)
open ActualOriginalFiniteMixedPlumbing (mixedCell)
open ActualImmersionSelfPairs (doublePointImages selfPairs)
open ActualNativeWhitneyCapSphereTransport (nativeWhitneyCapSphereTransportTarget_holds)
open ActualOriginalFixedSphereMixedTriples (protectedMixedTripleFiniteOpenTarget_holds)
open ActualOriginalMixedTransversality (originalMixedTransportTarget_holds finite_plane_mixed_coincidences)
open ActualOriginalBoundarySelfCleaning (sphere_mixed_of_germs)
open ActualMixedTripleExclusion (mixedTriples)
open ActualCollaredFiniteHits (replacement_eq_outside)
open ActualCollarImmersionBridge (planeCoordinates isCompact_lens)

theorem nativeWhitneyJointCapUniqueTarget_holds : nativeWhitneyJointCapUniqueTarget := by
  intro X ι _ _ _ _ S g R E i j D C hR hS hg hDbl d x s h V P A O β₁ M ρ Q K cap H
    hO hKresO hOI hQ hRead hCells
  let Kres := complexLens \ A
  let Fcap := {z : ℂ | z ∈ interior complexLens ∧ β₁ z ∈ cap}
  let W := (O ∩ (closure A)ᶜ) ∩ β₁ ⁻¹' (range S)ᶜ
  rcases hRead with ⟨hβ₁,hRank₁,hInterior₁,hSelf₁,hTrip₁,hClean₁,hRel₁,hOff₁,hQ₁,hCapLoc₁,
    _hPlane₁,_hCompl₁,hPairs₁,hRim₁,hDbl₁,_hCapUnique₁,hSphere₁,hNativeCap₁,hSphereFinite₁,
    hNoJoint₁⟩
  have hFcapFinite : Fcap.Finite := by
    apply (hPairs₁.image Prod.fst).subset
    rintro z ⟨hz,y,hy,he⟩
    exact ⟨(z,y),⟨hz,hy,he.symm⟩,rfl⟩
  have hSphereClosed : IsClosed (range S) := by
    simpa only [image_univ] using (isCompact_univ.image hS.continuous).isClosed
  have hW : IsOpen W :=
    (hO.inter isClosed_closure.isOpen_compl).inter
      (hSphereClosed.isOpen_compl.preimage hβ₁.continuous)
  have hFcapW : Fcap ⊆ W := by
    rintro z ⟨hz,hy⟩
    have hzLoc := hCapLoc₁ z hz hy
    exact ⟨⟨hKresO ⟨hzLoc.1,fun ha => hzLoc.2 (subset_closure ha)⟩,hzLoc.2⟩,
      fun hs => disjoint_left.mp hNoJoint₁ ⟨z,hz,rfl⟩ ⟨hs,hy⟩⟩
  have hSupport : ∃ O' : Set ℂ, IsOpen O' ∧ Fcap ⊆ O' ∧
      closure O' ⊆ W ∧ IsCompact (closure O') := by
    by_cases hEmpty : Fcap = ∅
    · exact ⟨∅,isOpen_empty,by simp [hEmpty],by simp,by simp⟩
    · exact exists_open_between_and_isCompact_closure hFcapFinite.isCompact hW hFcapW
  obtain ⟨O',hO',hFcapO',hAllowed,hLC⟩ := hSupport
  let L := closure O'
  have hLO : L ⊆ O := fun _ hz => (hAllowed hz).1.1
  have hO'O : O' ⊆ O := subset_closure.trans hLO
  have hLOClosure : L ⊆ closure O := hLO.trans subset_closure
  have hLI : L ⊆ interior complexLens := hLOClosure.trans hOI
  have hLLens : L ⊆ complexLens := hLI.trans interior_subset
  have hLKres : L ⊆ Kres :=
    fun z hz => ⟨hLLens hz,fun ha => (hAllowed hz).1.2 (subset_closure ha)⟩
  have hLens : IsCompact complexLens :=
    planeCoordinates.toHomeomorph.isCompact_preimage.mpr isCompact_lens
  have hFrontier : IsCompact (frontier complexLens) :=
    hLens.of_isClosed_subset isClosed_frontier hLens.isClosed.frontier_subset
  let q := fun p : CellBoundary 3 => R • CompressionSphere.sxy p
  obtain ⟨hqs,hqRange,_hqDeriv,_hqReverse⟩ := nativeWhitneyCapSphereTransportTarget_holds R hR
  have hCover : K ⊆ range q := by
    rw [hqRange]
  have hNativeCapL : NativeMixedSurjectiveOn β₁ (g ∘ q) (L ×ˢ univ) :=
    fun p hp he => hNativeCap₁ p ⟨hLKres hp.1,hp.2⟩ he
  have hMoves : ∀ p ∈ mixedTriples β₁ (g ∘ q) complexLens, p.1 ∈ O' ∧ p.2.1 ∈ O' := by
    intro p hp
    rcases hp with ⟨hz,hz',hne,he,hgq⟩
    have hzi : p.1 ∈ interior complexLens := by
      by_contra hni
      exact hne (hClean₁ _ ⟨subset_closure hz,hni⟩ _ hz' he)
    have hz'i : p.2.1 ∈ interior complexLens := by
      by_contra hni
      exact hne (hClean₁ _ ⟨subset_closure hz',hni⟩ _ hz he.symm).symm
    have hqCap : q p.2.2 ∈ K := by
      change q p.2.2 ∈ closedBall (0 : ℂ) R
      rw [← hqRange]
      exact ⟨p.2.2,rfl⟩
    exact ⟨hFcapO' ⟨hzi,⟨q p.2.2,hqCap,hgq.symm⟩⟩,
      hFcapO' ⟨hz'i,⟨q p.2.2,hqCap,hgq.symm.trans he⟩⟩⟩
  have hRimClosed : IsClosed (g '' sphere (0 : ℂ) R) :=
    ((isCompact_sphere (0 : ℂ) R).image hg.continuous).isClosed
  have hHClosed : IsClosed H := hQ.isClosed.union (hRimClosed.union hDbl.isCompact.isClosed)
  have hOldH : MapsTo β₁ (closure O) Hᶜ := by
    intro z hz ht
    rcases ht with htQ | (htRim | htDbl)
    · exact hQ₁ hz htQ
    · exact disjoint_left.mp hRim₁ ⟨z,hOI hz,rfl⟩ htRim
    · exact disjoint_left.mp hDbl₁ ⟨z,hOI hz,rfl⟩ htDbl
  have hOldControl : MapsTo β₁ L (range S ∪ H)ᶜ := by
    intro z hz ht
    rcases ht with htS | htH
    · exact (hAllowed hz).2 htS
    · exact hOldH (hLOClosure hz) htH
  obtain ⟨β,hβ,hRank,hInterior,hSelf,hTrip,hClean,hSecond,hNative,_hNoMixed,_hSphereCapPairs,
      _hSphereCapCompl,hUnique,hControl⟩ :=
    protectedMixedTripleFiniteOpenTarget_holds X β₁ (g ∘ q) hβ₁ (hg.comp hqs)
      complexLens L (frontier complexLens) O' hLens hLC hFrontier hLLens
      hLens.isClosed.frontier_subset hO' hRank₁ hInterior₁ hSelf₁ hTrip₁ hClean₁ hNativeCapL hMoves
      Unit (fun _ => L) (fun _ => (range S ∪ H)ᶜ) (fun _ => hLC)
      (fun _ => (hSphereClosed.union hHClosed).isOpen_compl) (fun _ => hOldControl)
  have hNewControl : MapsTo β L (range S ∪ H)ᶜ := hControl ()
  have hGerm (z : ℂ) (hz : z ∉ L) : β =ᶠ[𝓝 z] β₁ := by
    rcases hSecond with ⟨_,T,_,hTO',hTgerm,_,_,_⟩
    exact hTgerm z (fun hT => hz (subset_closure (hTO' hT)))
  have hAgree (z : ℂ) (v : X) (hv : v ∈ range S ∪ H) : β z = v ↔ β₁ z = v := by
    by_cases hz : z ∈ L
    · exact iff_of_false (fun he => hNewControl hz (he.symm ▸ hv))
        (fun he => hOldControl hz (he.symm ▸ hv))
    · rw [(hGerm z hz).self_of_nhds]
  have hSpherePreimage : complexLens ∩ β ⁻¹' range S = complexLens ∩ β₁ ⁻¹' range S := by
    ext z
    constructor
    · rintro ⟨hz,hzS⟩
      change β z ∈ range S at hzS
      refine ⟨hz,?_⟩
      change β₁ z ∈ range S
      rw [(hAgree z (β z) (Or.inl hzS)).mp rfl]
      exact hzS
    · rintro ⟨hz,hzS⟩
      change β₁ z ∈ range S at hzS
      refine ⟨hz,?_⟩
      change β z ∈ range S
      rw [(hAgree z (β₁ z) (Or.inl hzS)).mpr rfl]
      exact hzS
  have hSphereGerm (z : ℂ) (hz : z ∈ complexLens ∩ β₁ ⁻¹' range S) :
      β =ᶠ[𝓝 z] β₁ :=
    hGerm z (fun hL => hOldControl hL (Or.inl hz.2))
  have hSphereNative : NativeMixedSurjectiveOn β S (Kres ×ˢ univ) := by
    apply sphere_mixed_of_germs S (Kres ×ˢ univ) hSphere₁
    intro p hp he
    have hOldHit := (hAgree p.1 (S p.2) (Or.inl ⟨p.2,rfl⟩)).mp he
    exact hSphereGerm _ ⟨hp.1.1,⟨p.2,hOldHit.symm⟩⟩
  have hSphereFinite : {z : ℂ | z ∈ interior complexLens ∧ β z ∈ range S}.Finite := by
    apply hSphereFinite₁.subset
    rintro z ⟨hz,hs⟩
    exact ⟨hz,(hSpherePreimage ▸ ⟨interior_subset hz,hs⟩ :
      z ∈ complexLens ∩ β₁ ⁻¹' range S).2⟩
  have hCellProtected (a : ActualIntegerFrequencyTwistPatch.addedSource C.m)
      {v : X} (hv : v ∈ M a) : v ∈ range S ∪ H :=
    Or.inr (Or.inl (mem_iUnion.mpr ⟨a,hv⟩))
  have hNewCells : originalJointCapCellRead β d x M ρ := by
    intro a
    constructor
    · rw [← (hCells a).1]
      ext z
      constructor
      · rintro ⟨hz,hq⟩
        change β z ∈ M a at hq
        refine ⟨hz,?_⟩
        change β₁ z ∈ M a
        rw [(hAgree z (β z) (hCellProtected a hq)).mp rfl]
        exact hq
      · rintro ⟨hz,hq⟩
        change β₁ z ∈ M a at hq
        refine ⟨hz,?_⟩
        change β z ∈ M a
        rw [(hAgree z (β₁ z) (hCellProtected a hq)).mpr rfl]
        exact hq
    · rw [← (hCells a).2]
      ext v
      constructor
      · rintro ⟨⟨z,hz,hzv⟩,hv⟩
        exact ⟨⟨z,hz,(hAgree z v (hCellProtected a hv)).mp hzv⟩,hv⟩
      · rintro ⟨⟨z,hz,hzv⟩,hv⟩
        exact ⟨⟨z,hz,(hAgree z v (hCellProtected a hv)).mpr hzv⟩,hv⟩
  have hFinalH : MapsTo β (closure O) Hᶜ := by
    intro z hz ht
    by_cases hL : z ∈ L
    · exact hNewControl hL (Or.inr ht)
    · exact hOldH hz ((hGerm z hL).self_of_nhds ▸ ht)
  have hFinalQ : MapsTo β (closure O) Qᶜ := fun _ hz hq => hFinalH hz (Or.inl hq)
  have hFinalOff : EqOn β d (closure O)ᶜ := fun z hz =>
    ((hGerm z (fun hL => hz (hLOClosure hL))).self_of_nhds).trans (hOff₁ hz)
  have hFinalRel : RelativeReplacement d β O :=
    relativeReplacement_mono (relativeReplacement_trans C.twist.smooth.continuous hRel₁ hSecond)
      (union_subset subset_rfl hO'O)
  have hCapLoc (z : ℂ) (hz : z ∈ interior complexLens) (hy : β z ∈ cap) : z ∈ O' := by
    by_contra hzO'
    rw [replacement_eq_outside hSecond hzO'] at hy
    exact hzO' (hFcapO' ⟨hz,hy⟩)
  have hFinalCapLoc (z : ℂ) (hz : z ∈ interior complexLens) (hy : β z ∈ cap) :
      z ∈ complexLens \ closure A :=
    ⟨interior_subset hz,(hAllowed (subset_closure (hCapLoc z hz hy))).1.2⟩
  have hNativeCap : NativeMixedSurjectiveOn β (g ∘ q) (Kres ×ˢ univ) := by
    intro p hp he
    have hy : q p.2 ∈ K := by
      change q p.2 ∈ closedBall (0 : ℂ) R
      rw [← hqRange]
      exact ⟨p.2,rfl⟩
    have hzI := hOI (subset_closure (hKresO hp.1))
    exact hNative p ⟨subset_closure (hCapLoc p.1 hzI ⟨q p.2,hy,he.symm⟩),hp.2⟩ he
  obtain ⟨hPlane,hCompl⟩ := originalMixedTransportTarget_holds X β g q hβ hg hqs L K hCover hNative
  have hPairs := finite_plane_mixed_coincidences β g hβ hg L K hLC (isCompact_closedBall _ _) hPlane
  have hAvoidRim : Disjoint (β '' interior complexLens) (g '' sphere (0 : ℂ) R) := by
    refine disjoint_left.mpr ?_
    rintro v ⟨z,hz,hzv⟩ hv
    exact disjoint_left.mp hRim₁ ⟨z,hz,(hAgree z v (Or.inr (Or.inr (Or.inl hv)))).mp hzv⟩ hv
  have hAvoidDbl : Disjoint (β '' interior complexLens) (doublePointImages g K) := by
    refine disjoint_left.mpr ?_
    rintro v ⟨z,hz,hzv⟩ hv
    exact disjoint_left.mp hDbl₁ ⟨z,hz,(hAgree z v (Or.inr (Or.inr (Or.inr hv)))).mp hzv⟩ hv
  have hCapUnique (z : ℂ) (hz : z ∈ interior complexLens)
      (y : ℂ) (hy : y ∈ K) (he : β z = g y) :
      y ∈ ball (0 : ℂ) R ∧ (∀ y' ∈ K, g y' = g y → y' = y) := by
    have hzImage : β z ∈ β '' interior complexLens := ⟨z,hz,rfl⟩
    constructor
    · rw [← closedBall_sdiff_sphere]
      exact ⟨hy,fun hs => disjoint_left.mp hAvoidRim hzImage ⟨y,hs,he.symm⟩⟩
    · intro y' hy' he'
      by_contra hne
      have hp : (y',y) ∈ selfPairs g K := ⟨hy',hy,hne,he'⟩
      have hv : β z ∈ doublePointImages g K :=
        ⟨y',⟨(y',y),hp,rfl⟩,he'.trans he.symm⟩
      exact disjoint_left.mp hAvoidDbl hzImage hv
  have hNoJoint : Disjoint (β '' interior complexLens) (range S ∩ cap) := by
    refine disjoint_left.mpr ?_
    rintro v ⟨z,hz,rfl⟩ ⟨hs,hy⟩
    exact hNewControl (subset_closure (hCapLoc z hz hy)) (Or.inl hs)
  have hFinalLedger : originalJointCapLedgerRead S g d β R A O Q := by
    refine ⟨hβ,hRank,hInterior,hSelf,hTrip,hClean,hFinalRel,hFinalOff,hFinalQ,hFinalCapLoc,
      ?_,?_,?_,hAvoidRim,hAvoidDbl,hCapUnique,hSphereNative,hNativeCap,hSphereFinite,hNoJoint⟩
    · intro p hp he
      exact hPlane p ⟨subset_closure (hCapLoc p.1 hp.1 ⟨p.2,hp.2,he.symm⟩),hp.2⟩ he
    · intro z hz y hy he
      exact hCompl z (subset_closure (hCapLoc z hz ⟨y,hy,he⟩)) y hy he
    · apply hPairs.subset
      rintro p ⟨hz,hy,he⟩
      exact ⟨subset_closure (hCapLoc p.1 hz ⟨p.2,hy,he.symm⟩),hy,he⟩
  refine ⟨O',β,hO',hLC,hAllowed,hSecond,hNewControl,hFinalLedger,hNewCells,hFinalH,hCapLoc,
    hSpherePreimage,hSphereGerm,?_⟩
  intro z hz y hy he z' hz' hEq
  obtain ⟨p,hp⟩ := hCover hy
  exact hUnique z (subset_closure (hCapLoc z hz ⟨y,hy,he.symm⟩))
    p (he.trans (congrArg g hp).symm) z' hz' hEq

end Poincare4D.ActualNativeWhitneyJointGeneralPosition
#print axioms Poincare4D.ActualNativeWhitneyJointGeneralPosition.nativeWhitneyJointCapUniqueTarget_holds
