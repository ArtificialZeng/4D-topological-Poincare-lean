import NativeWhitneyAddedMixedCellFamilyLiteral
import NativeWhitneyTwistAddedNativePairsCore
import NativeWhitneyAddedClosedMixedCellCore
import FiniteMixedNeighborhoods
import MixedCellGeometry

noncomputable section
set_option autoImplicit false
open Set Function Metric Topology
open scoped Manifold ContDiff

namespace Poincare4D.ActualNativeWhitneyAddedMixedCellFamily
open ActualNativeWhitneyTwistAddedNativePairs (nativeWhitneyTwistAddedNativePairsTarget_holds)
open ActualNativeWhitneyAddedClosedMixedCell (nativeWhitneyAddedClosedMixedCellTarget_holds)
open ActualNativeWhitneyMiddleEdgeRooms (sphereDoubleImages)
open ActualNativeWhitneyLowerTwistFit (lowerTwistFitSource)
open ActualIntegerFrequencyTwistPatch (addedSource)
open ActualWholeWhitneyBoundarySection (complexLens)
open WholeWhitneyCollar (lens)
open ActualCollarImmersionBridge (planeCoordinates isCompact_lens)
open ActualOriginalFiniteMixedPlumbing (mixedCell mixedCell_isCompact finite_injective_open_separation)

theorem nativeWhitneyAddedMixedCellFamilyTarget_holds :
    nativeWhitneyAddedMixedCellFamilyTarget := by
  intro X ι _ _ _ _ S g R E i j D C hS hRank hG hSphereFin hGeom d center protectedSet
  obtain ⟨hFinite,s,_hPairFinite,hCenter,hPairs⟩ :=
    nativeWhitneyTwistAddedNativePairsTarget_holds X ι S g R E i j D C hS hGeom
  choose hEq hProps using fun q => (hPairs q).2.2.2
  let : Finite (addedSource C.m) := hFinite.to_subtype
  obtain ⟨U,hU,hMem,hDisjoint⟩ := finite_injective_open_separation center hCenter
  have hLens : IsCompact complexLens := by
    rw [show complexLens = planeCoordinates.symm '' lens by
      ext z
      constructor
      · intro hz
        exact ⟨planeCoordinates z,hz,planeCoordinates.symm_apply_apply z⟩
      · rintro ⟨y,hy,rfl⟩
        change planeCoordinates (planeCoordinates.symm y) ∈ lens
        rwa [planeCoordinates.apply_symm_apply]]
    exact isCompact_lens.image planeCoordinates.symm.continuous
  have hFrontier : IsCompact (frontier complexLens) :=
    hLens.of_isClosed_subset isClosed_frontier hLens.isClosed.frontier_subset
  have hSphereImages : (sphereDoubleImages S).Finite := (hSphereFin.image Prod.fst).image S
  have hClosed : IsClosed protectedSet :=
    ((hFrontier.image C.twist.smooth.continuous).union
      (((isCompact_closedBall (0 : ℂ) R).image hG).union hSphereImages.isCompact)).isClosed
  have hAvoid (q : addedSource C.m) : center q ∉ protectedSet := by
    intro h
    rcases h with h | h
    · obtain ⟨z,hz,hzEq⟩ := h
      have he := (hProps q).1 z (hLens.isClosed.frontier_subset hz) hzEq
      subst z
      exact hz.2 (hPairs q).1
    · exact (C.twist.homotopy_room 1 _ (hPairs q).2.1).2 h
  let V := fun q => U q ∩ protectedSetᶜ
  have hV (q : addedSource C.m) : IsOpen (V q) := (hU q).inter hClosed.isOpen_compl
  have hCenterV (q : addedSource C.m) : center q ∈ V q := ⟨hMem q,hAvoid q⟩
  have hVProtect (q : addedSource C.m) : Disjoint (V q) protectedSet :=
    disjoint_left.mpr fun _ hz hz' => hz.2 hz'
  have hVDisjoint : Pairwise (fun q q' => Disjoint (V q) (V q')) := by
    intro q q' hne
    exact (hDisjoint hne).mono inter_subset_left inter_subset_left
  let P := fun q : addedSource C.m =>
    Classical.choice (nativeWhitneyAddedClosedMixedCellTarget_holds X ι S g R E i j D C
      q.val (s q) (V q) (hEq q) q.property hS (hRank (s q))
      (hProps q).2.1 (hProps q).1 (hProps q).2.2 (hV q) (hCenterV q))
  refine ⟨s,hEq,V,P,hFinite,hCenter,fun q => ⟨hV q,hCenterV q,hVProtect q⟩,
    hVDisjoint,?_,isCompact_iUnion (fun q => mixedCell_isCompact (P q).plumbing),?_⟩
  · intro q q' hne
    exact (hVDisjoint hne).mono (P q).cell_inside (P q').cell_inside
  · apply disjoint_left.mpr
    intro z hz hz'
    obtain ⟨q,hq⟩ := mem_iUnion.mp hz
    exact disjoint_left.mp (hVProtect q) ((P q).cell_inside hq) hz'

end Poincare4D.ActualNativeWhitneyAddedMixedCellFamily
#print axioms Poincare4D.ActualNativeWhitneyAddedMixedCellFamily.nativeWhitneyAddedMixedCellFamilyTarget_holds
