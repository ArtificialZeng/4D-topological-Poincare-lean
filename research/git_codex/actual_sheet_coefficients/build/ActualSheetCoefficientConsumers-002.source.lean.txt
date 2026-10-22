import RawActualSheetCoefficientConsumer
import RawActualCoefficientChangeConsumer
import RawComputedCoefficientBoundaryConsumer

noncomputable section
set_option autoImplicit false
open Set Function Topology
open scoped Manifold ContDiff
namespace Poincare4D.ActualSheetCoefficients
open CleanSphereArcs ActualIntersectionSign SmoothSignedWhitneyBoundaries
local instance : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 3))=2+1) := ⟨by simp⟩

/-- An explicit actual-meeting determinant bridge. The actual difference
derivative has columns [A,-B]; root's two-column law identifies its determinant
with [A,B], rather than silently changing the sign convention. -/
theorem originalMeeting_difference_determinant
    {X : Type} [TopologicalSpace X] [ChartedSpace (EuclideanHalfSpace 4) X]
    [T2Space X] [IsManifold (𝓡∂ 4) ∞ X] (f g : C(SphereTwo,X))
    (hfs : ContMDiff (𝓡 2) (𝓡∂ 4) ∞ f) (hgs : ContMDiff (𝓡 2) (𝓡∂ 4) ∞ g)
    (hfr : ∀ a, Injective (mfderiv (𝓡 2) (𝓡∂ 4) f a))
    (hgr : ∀ b, Injective (mfderiv (𝓡 2) (𝓡∂ 4) g b))
    (htrans : ∀ a b (h : f a=g b), SphereMeetTransverseAt (𝓡∂ 4) f g a b h)
    (a b : SphereTwo) (h : f a=g b) :
    let z := Fin.append (euclideanCoordinates2 (sourceCoordinate a))
      (euclideanCoordinates2 (sourceCoordinate b))
    (derivativeMatrix (fderiv ℝ
      (sheetDifference (coordinateSheet (originalSheetGerm f a))
        (coordinateSheet (originalSheetGerm g b))) z)).det =
      (jointMatrix (sheetDerivativeMatrix (coordinateDerivative (firstSheetDerivative f a)))
        (sheetDerivativeMatrix (coordinateDerivative (secondSheetDerivative f g a b h)))).det := by
  have hp := actual_meeting_coefficient_packet f g hfs hgs hfr hgr htrans a b h
  dsimp only
  rw [hp.2.2.2.1, jointMatrix_neg_second_det]

/-- All three frozen contracts, with expanded raw consumers imported above.
This closes the local coefficient interface, conditional on the explicit raw
labelled vanishing input for the boundary construction. -/
theorem actualSheetCoefficientFinal :
    actualOriginalSheetCoefficientTarget ∧ actualCoordinateChangeTarget ∧
      computedCoefficientBoundaryTarget :=
  ⟨actualOriginalSheetCoefficientTarget_holds, actualCoordinateChangeTarget_holds,
    computedCoefficientBoundaryTarget_holds⟩

end Poincare4D.ActualSheetCoefficients

#print axioms Poincare4D.ActualSheetCoefficients.originalMeeting_difference_determinant
#print axioms Poincare4D.ActualSheetCoefficients.actualSheetCoefficientFinal
