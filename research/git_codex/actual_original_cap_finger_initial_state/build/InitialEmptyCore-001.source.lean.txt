import InitialEmptyTarget

noncomputable section
set_option autoImplicit false
set_option maxRecDepth 4096
open Set Function Filter Metric Topology Manifold
open scoped ContDiff Manifold Topology
namespace Poincare4D.ActualOriginalCapFingerInitialState
open ActualOriginalAccumulatedCapFingerStep
open ActualWholeWhitneyBoundarySection (complexLens)
open ManifoldRelativeImmersion (IPlane JFour)

theorem initialEmptyTarget_holds : initialEmptyTarget := by
  intro X _ _ _ _ Fw g d R S Qt hFg hSmooth hRank hInt
  refine ⟨hFg,isOpen_empty,?_,?_,?_,hSmooth,hRank,hInt,?_,?_,?_,?_,?_,
    isCompact_empty,empty_subset _,?_,empty_subset _,finite_empty,?_,?_,?_,
    finite_empty,finite_empty,?_,?_,disjoint_bot_left,disjoint_bot_left,
    empty_subset _,rfl,fun h => h⟩
  · simpa only [emptyInitialState, closure_empty] using (isCompact_empty : IsCompact (∅ : Set ℂ))
  · simp only [emptyInitialState, closure_empty, empty_subset]
  · exact fun _ _ => rfl
  · exact fun _ _ _ _ => Iff.rfl
  · exact fun _ _ _ => Iff.rfl
  · exact fun _ _ => Filter.EventuallyEq.rfl
  · exact fun _ _ => Filter.EventuallyEq.rfl
  · exact fun _ _ => Filter.EventuallyEq.rfl
  · exact fun _ _ => rfl
  · simp only [emptyInitialState, sdiff_empty]
  · simp only [emptyInitialState, image_empty, empty_union, compl_empty,
      preimage_univ, inter_univ, sdiff_empty]
  · exact fun _ _ _ => Iff.rfl
  · exact (union_empty _).symm
  · exact (union_empty _).symm

end Poincare4D.ActualOriginalCapFingerInitialState
