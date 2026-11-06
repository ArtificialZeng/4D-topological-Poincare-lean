import NativeWhitneyCapUniquePairsLiteral
import NativeWhitneyCleanCapLedgerCore
import NativeWhitneyCapSphereTransportCore
import ControlledMixedTripleCore
import RelativeReplacementComposition
import OriginalMixedPreparationCore
import OriginalMixedCollaredCore

noncomputable section
set_option autoImplicit false
open Set Function Metric Topology
open scoped Manifold ContDiff
open DifferentialGeometry.Topology (CellBoundary)

namespace Poincare4D.ActualNativeWhitneyCapUniquePairs
open ManifoldRelativeImmersion (relativeReplacement_trans)
open ActualWholeWhitneyBoundarySection (complexLens)
open ActualOriginalFiniteMixedPlumbing (mixedCell)
open ActualNativeWhitneyCleanCapLedger (nativeWhitneyCleanCapLedgerTarget_holds)
open ActualNativeWhitneyCapSphereTransport (nativeWhitneyCapSphereTransportTarget_holds)
open ActualOriginalFixedSphereMixedTriples (protectedMixedTripleFiniteOpenTarget_holds)
open ActualOriginalMixedTransversality
  (PlaneMixedSurjectiveOn originalMixedTransportTarget_holds finite_plane_mixed_coincidences)
open ActualMixedTripleExclusion (mixedTriples)
open ActualImmersionSelfPairs (selfPairs doublePointImages)
open ActualCollaredFiniteHits (replacement_eq_outside)
open WholeWhitneyCollar (lens)
open ActualCollarImmersionBridge (planeCoordinates isCompact_lens)

theorem nativeWhitneyCapUniquePairsTarget_holds : nativeWhitneyCapUniquePairsTarget := by
  intro X ι _ _ _ _ S g R E i j D C hR hg hDbl d x s h V P A O cap Q K H
    hA hO hKO hOI hCap hQC hdQ
  obtain ⟨β,hβ,hβRank,hβInterior,hβSelf,hβTrip,hβClean,hβRel,hβOff,hβQ,hβCells,hβHit,
      hβPlane,_hβCompl,_hβPairs,hβRim,hβDbl,_hβUnique⟩ :=
    nativeWhitneyCleanCapLedgerTarget_holds X ι S g R E i j D C hg hDbl s h V P A O
      hA hO hKO hOI hCap hQC hdQ
  have hLens : IsCompact complexLens :=
    planeCoordinates.toHomeomorph.isCompact_preimage.mpr isCompact_lens
  have hFrontier : IsCompact (frontier complexLens) :=
    hLens.of_isClosed_subset isClosed_frontier hLens.isClosed.frontier_subset
  let L := closure O
  have hLLens : L ⊆ complexLens := hOI.trans interior_subset
  have hLC : IsCompact L := hLens.of_isClosed_subset isClosed_closure hLLens
  let q := fun p : CellBoundary 3 => R • CompressionSphere.sxy p
  obtain ⟨hqs,hqRange,_hqDeriv,hqTransport⟩ := nativeWhitneyCapSphereTransportTarget_holds R hR
  have hβPlaneL : PlaneMixedSurjectiveOn β g (L ×ˢ closedBall (0 : ℂ) R) :=
    fun p hp he => hβPlane p ⟨hOI hp.1,hp.2⟩ he
  have hβRimL (z : ℂ) (hz : z ∈ L) : β z ∉ g '' sphere (0 : ℂ) R :=
    fun ht => disjoint_left.mp hβRim ⟨z,hOI hz,rfl⟩ ht
  have hβMixed := hqTransport X β g L hβ hg hβPlaneL hβRimL
  have hCover : closedBall (0 : ℂ) R ⊆ range q := by
    rw [hqRange]
  have hMoves : ∀ p ∈ mixedTriples β (g ∘ q) complexLens, p.1 ∈ O ∧ p.2.1 ∈ O := by
    intro p hp
    rcases hp with ⟨hz,hz',hne,he,hgq⟩
    have hzi : p.1 ∈ interior complexLens := by
      by_contra hni
      exact hne (hβClean _ ⟨subset_closure hz,hni⟩ _ hz' he)
    have hz'i : p.2.1 ∈ interior complexLens := by
      by_contra hni
      exact hne (hβClean _ ⟨subset_closure hz',hni⟩ _ hz he.symm).symm
    have hqCap : q p.2.2 ∈ closedBall (0 : ℂ) R := by
      rw [← hqRange]
      exact ⟨p.2.2,rfl⟩
    exact ⟨hKO (hβHit _ hzi ⟨q p.2.2,hqCap,hgq.symm⟩),
      hKO (hβHit _ hz'i ⟨q p.2.2,hqCap,hgq.symm.trans he⟩)⟩
  have hRimClosed : IsClosed (g '' sphere (0 : ℂ) R) :=
    ((isCompact_sphere (0 : ℂ) R).image hg.continuous).isClosed
  have hH : IsClosed H := hQC.isClosed.union (hRimClosed.union hDbl.isCompact.isClosed)
  have hβH : MapsTo β L Hᶜ := by
    intro z hz ht
    rcases ht with htQ | (htRim | htDbl)
    · exact hβQ hz htQ
    · exact hβRimL z hz htRim
    · exact disjoint_left.mp hβDbl ⟨z,hOI hz,rfl⟩ htDbl
  obtain ⟨γ,hγ,hγRank,hγInterior,hγSelf,hγTrip,hγClean,hγRel,hγMixed,_hNoMixed,_hSpherePairs,
      _hSphereCompl,hγUnique,hγControl⟩ :=
    protectedMixedTripleFiniteOpenTarget_holds X β (g ∘ q) hβ (hg.comp hqs)
      complexLens L (frontier complexLens) O hLens hLC hFrontier hLLens
      hLens.isClosed.frontier_subset hO hβRank hβInterior hβSelf hβTrip hβClean hβMixed hMoves
      Unit (fun _ => L) (fun _ => Hᶜ) (fun _ => hLC) (fun _ => hH.isOpen_compl) (fun _ => hβH)
  have hγH : MapsTo γ L Hᶜ := hγControl ()
  have hγQ : MapsTo γ L Qᶜ := fun _ hz ht => hγH hz (Or.inl ht)
  have hγβOff (z : ℂ) (hz : z ∉ L) : γ z = β z :=
    replacement_eq_outside hγRel (fun h => hz (subset_closure h))
  have hFinalOff : EqOn γ d (closure O)ᶜ := fun z hz => (hγβOff z hz).trans (hβOff hz)
  have hFinalRel : ManifoldRelativeImmersion.RelativeReplacement d γ O := by
    simpa only [union_self] using relativeReplacement_trans C.twist.smooth.continuous hβRel hγRel
  have hAgree (z : ℂ) (y : X) (hy : y ∈ H) : γ z = y ↔ β z = y := by
    by_cases hz : z ∈ L
    · exact iff_of_false (fun he => hγH hz (he.symm ▸ hy))
        (fun he => hβH hz (he.symm ▸ hy))
    · rw [hγβOff z hz]
  have hCellH (a : ActualIntegerFrequencyTwistPatch.addedSource C.m) {y : X}
      (hy : y ∈ mixedCell (P a).plumbing) : y ∈ H :=
    Or.inl (mem_iUnion.mpr ⟨a,hy⟩)
  have hCells (a : ActualIntegerFrequencyTwistPatch.addedSource C.m) :
      complexLens ∩ γ ⁻¹' mixedCell (P a).plumbing =
          closedBall (x a) (P a).plumbing.plumbing.radius ∧
      γ '' complexLens ∩ mixedCell (P a).plumbing =
          d '' complexLens ∩ mixedCell (P a).plumbing := by
    constructor
    · rw [← (hβCells a).1]
      ext z
      constructor
      · rintro ⟨hz,hq⟩
        refine ⟨hz,?_⟩
        change β z ∈ mixedCell (P a).plumbing
        rw [(hAgree z (γ z) (hCellH a hq)).mp rfl]
        exact hq
      · rintro ⟨hz,hq⟩
        refine ⟨hz,?_⟩
        change γ z ∈ mixedCell (P a).plumbing
        rw [(hAgree z (β z) (hCellH a hq)).mpr rfl]
        exact hq
    · rw [← (hβCells a).2]
      ext y
      constructor
      · rintro ⟨⟨z,hz,hzy⟩,hy⟩
        exact ⟨⟨z,hz,(hAgree z y (hCellH a hy)).mp hzy⟩,hy⟩
      · rintro ⟨⟨z,hz,hzy⟩,hy⟩
        exact ⟨⟨z,hz,(hAgree z y (hCellH a hy)).mpr hzy⟩,hy⟩
  have hHit (z : ℂ) (hz : z ∈ interior complexLens) (hcap : γ z ∈ cap) : z ∈ O := by
    by_contra hzO
    rw [replacement_eq_outside hγRel hzO] at hcap
    exact hzO (hKO (hβHit z hz hcap))
  have hAvoidRim : Disjoint (γ '' interior complexLens) (g '' sphere (0 : ℂ) R) := by
    refine disjoint_left.mpr ?_
    rintro y ⟨z,hz,hzy⟩ hy
    exact disjoint_left.mp hβRim ⟨z,hz,(hAgree z y (Or.inr (Or.inl hy))).mp hzy⟩ hy
  have hAvoidDbl : Disjoint (γ '' interior complexLens) (doublePointImages g (closedBall (0 : ℂ) R)) := by
    refine disjoint_left.mpr ?_
    rintro y ⟨z,hz,hzy⟩ hy
    exact disjoint_left.mp hβDbl ⟨z,hz,(hAgree z y (Or.inr (Or.inr hy))).mp hzy⟩ hy
  obtain ⟨hPlane,hCompl⟩ :=
    originalMixedTransportTarget_holds X γ g q hγ hg hqs L (closedBall (0 : ℂ) R) hCover hγMixed
  have hPairs := finite_plane_mixed_coincidences γ g hγ hg L (closedBall (0 : ℂ) R)
    hLC (isCompact_closedBall _ _) hPlane
  have hCapUnique (z : ℂ) (hz : z ∈ interior complexLens)
      (y : ℂ) (hy : y ∈ closedBall (0 : ℂ) R) (he : γ z = g y) :
      y ∈ ball (0 : ℂ) R ∧ (∀ y' ∈ closedBall (0 : ℂ) R, g y' = g y → y' = y) := by
    have hzImage : γ z ∈ γ '' interior complexLens := ⟨z,hz,rfl⟩
    constructor
    · rw [← closedBall_sdiff_sphere]
      exact ⟨hy,fun hs => disjoint_left.mp hAvoidRim hzImage ⟨y,hs,he.symm⟩⟩
    · intro y' hy' he'
      by_contra hne
      have hp : (y',y) ∈ selfPairs g (closedBall (0 : ℂ) R) := ⟨hy',hy,hne,he'⟩
      have hv : γ z ∈ doublePointImages g (closedBall (0 : ℂ) R) :=
        ⟨y',⟨(y',y),hp,rfl⟩,he'.trans he.symm⟩
      exact disjoint_left.mp hAvoidDbl hzImage hv
  refine ⟨γ,hγ,hγRank,hγInterior,hγSelf,hγTrip,hγClean,hFinalRel,hFinalOff,hγQ,hγH,hCells,hHit,
    ?_,?_,?_,hAvoidRim,hAvoidDbl,?_⟩
  · intro p hp he
    exact hPlane p ⟨subset_closure (hHit p.1 hp.1 ⟨p.2,hp.2,he.symm⟩),hp.2⟩ he
  · intro z hz y hy he
    exact hCompl z (subset_closure (hHit z hz ⟨y,hy,he⟩)) y hy he
  · apply hPairs.subset
    rintro p ⟨hz,hy,he⟩
    exact ⟨subset_closure (hHit p.1 hz ⟨p.2,hy,he.symm⟩),hy,he⟩
  · intro z hz y hy he
    obtain ⟨hyBall,hyUnique⟩ := hCapUnique z hz y hy he
    refine ⟨hyBall,hyUnique,?_⟩
    intro w hw v hv hvw w' hw' he'
    obtain ⟨p,hp⟩ := hCover hv
    exact hγUnique w (subset_closure (hHit w hw ⟨v,hv,hvw.symm⟩))
      p (hvw.trans (congrArg g hp).symm) w' hw' he'

end Poincare4D.ActualNativeWhitneyCapUniquePairs
#print axioms Poincare4D.ActualNativeWhitneyCapUniquePairs.nativeWhitneyCapUniquePairsTarget_holds
