import SelfPhysicalFamilyTarget

noncomputable section
set_option autoImplicit false
namespace Poincare4D.ActualOriginalFiniteSelfPlumbing
open Set Function Filter Metric Topology
open scoped Manifold ContDiff Classical
open ManifoldRelativeImmersion
open ActualOriginalIsolatedMixedPlumbing ActualOriginalFiniteMixedPlumbing
open ActualOriginalClosedMixedPairs ActualOriginalInteriorSelfPlumbing

/-- Keep the SAME two source branches and normal form. Shrink the actual
plumbing, rebuild recognition and whole-source UNION laws on that smaller cell. -/
theorem selfPlumbingShrinkTarget_holds : selfPlumbingShrinkTarget := by
  intro X _ _ _ _ f hf S x y q P U hU hqU
  obtain ⟨L,hChart,hRadius,hNeighborhood,hSubcell⟩ :=
    mixedPlumbingShrinkTarget_holds X f f hf hf P.leftSource P.rightSource
      x y q P.localData U hU hqU
  obtain ⟨hRec⟩ := closedMixedPairRecognitionTarget_holds X f f P.leftSource P.rightSource
    x y q L
  have hDec : ∀ z∈S, f z∈L.neighborhood → z∈P.leftSource∪P.rightSource :=
    fun z hz hzN => P.whole_source_decomposition z hz (hNeighborhood hzN).1
  obtain ⟨hFoot,hPre,hImage⟩ :=
    self_whole_source_laws P.left_subset P.right_subset P.branches_disjoint L hRec hDec
  let P' : IsolatedSelfPlumbing f S x y q := {
    leftSource := P.leftSource
    rightSource := P.rightSource
    left_subset := P.left_subset
    right_subset := P.right_subset
    branches_disjoint := P.branches_disjoint
    localData := L
    recognition := hRec
    whole_source_decomposition := hDec
    source_footprints_disjoint := hFoot
    whole_source_preimage := hPre
    whole_model_image := hImage }
  exact ⟨P',rfl,rfl,hChart,hRadius,hNeighborhood,hSubcell⟩

end Poincare4D.ActualOriginalFiniteSelfPlumbing
#print axioms Poincare4D.ActualOriginalFiniteSelfPlumbing.selfPlumbingShrinkTarget_holds
