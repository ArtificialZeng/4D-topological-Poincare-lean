import SameGMarkedOverlapRoomCore

noncomputable section
set_option autoImplicit false
namespace Poincare4D.ActualOriginalMarkedBoundaryNonlinearOverlap
open Set Function Metric Topology Bundle
open scoped Manifold ContDiff
open ManifoldRelativeImmersion ActualImmersionNormalFrame
open ActualGlobalPlumbingCompatibility OriginalRawGenericWhitneyFilling
open ActualOriginalResidualNormalTubes ActualOriginalSameCapBoundaryFrame
open ActualMarkedComparisonPhysicalRoom ActualOriginalMarkedBoundaryIsolation
open ActualOriginalMarkedBoundaryPlacement

/-- Full nonlinear overlap is actual chart inverse composed with the original
physical marked map. No linearization is used in place of full map equality. -/
theorem sameGMarkedOverlapTarget_holds : sameGMarkedOverlapTarget := by
  intro X _ _ _ _ cap g C P G hfree c β a S R U hU hcircle
  obtain ⟨T,e,hs,ht,he⟩ := sameGBoundaryChart cap P G hfree c β a S U hU hcircle
  obtain ⟨W,hBase,hMarked⟩ := sameGMarkedOverlapRoom cap g C P G hfree c β a S R
    U hU hcircle T e hs he
  let Xi := ((markedBoundaryShift β).toPartialDiffeomorph.trans c).trans e.symm
  have hForm : ∀ p, Xi p=e.symm (markedBoundaryPhysical c β p) := by
    intro p
    change e.symm (c (markedBoundaryShift β p))=e.symm (markedBoundaryPhysical c β p)
    rw [markedBoundaryShift_eq]
    rfl
  have hSource : markedBoundaryAnnulus W.placed.child.delta ×ˢ
      ball (0:ℂ) W.placed.child.radius ⊆ Xi.source := by
    intro p hp
    change (p∈(univ:Set (ℂ × ℂ)) ∧ markedBoundaryShift β p∈c.source) ∧
      c (markedBoundaryShift β p)∈e.target
    refine ⟨⟨mem_univ _,?_⟩,?_⟩
    · rw [markedBoundaryShift_eq]
      exact W.placed.child.source_valid hp
    · rw [markedBoundaryShift_eq]
      exact hMarked hp
  refine ⟨{
    tube := T
    chart := e
    chart_source := hs
    chart_target := ht
    chart_map := he
    placed := W
    annulus_in_base := hBase
    marked_in_chart := hMarked
    coordinates := Xi
    coordinates_formula := hForm
    coordinates_source := hSource
    coordinates_in_tube := by
      intro p hp
      rw [←hs,hForm]
      exact e.toOpenPartialHomeomorph.map_target (hMarked hp)
    physical := by
      intro p hp
      rw [hForm,←he]
      exact e.toOpenPartialHomeomorph.right_inv (hMarked hp)
    zero := by
      intro z hz
      have hzs : (z,(0:ℂ))∈e.source := by
        rw [hs]
        exact ⟨hBase hz,mem_ball_self T.radius_pos⟩
      have hez : e (z,0)=cap z := by
        rw [he,←hfree]
        exact T.zero z (hBase hz)
      rw [hForm,W.placed.child.zero z hz,←hez]
      exact e.toOpenPartialHomeomorph.left_inv hzs
  }⟩

end Poincare4D.ActualOriginalMarkedBoundaryNonlinearOverlap
#print axioms Poincare4D.ActualOriginalMarkedBoundaryNonlinearOverlap.sameGMarkedOverlapTarget_holds
